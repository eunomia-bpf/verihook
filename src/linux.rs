//! Linux raw-syscall OS backend.
//!
//! Every kernel call bypasses libc wrappers so host `errno`, heap allocators,
//! and potentially hooked libc functions (`mmap`, `mprotect`, `openat`, `read`)
//! are never disturbed.
use super::{errno, layout, Result, ARM};
use crate::engine::{abi, maps, sync as model};
use core::{arch::asm, ffi::CStr, mem::MaybeUninit};

#[path = "quiesce.rs"]
mod quiesce;
pub use quiesce::{recover_if_pending, with_quiesced_threads};

const NR: [usize; 6] = if ARM { abi::ARM_NR } else { abi::INTEL_NR };
type Args = [usize; 6];
#[repr(usize)]
enum Sys {
    Map = NR[abi::SYS_MMAP],
    Unmap = NR[abi::SYS_MUNMAP],
    Open = NR[abi::SYS_OPENAT],
    Read = NR[abi::SYS_READ],
    Close = NR[abi::SYS_CLOSE],
    Mask = abi::sigprocmask(ARM),
    #[cfg(target_arch = "x86_64")]
    Shadow = abi::ARCH_PRCTL,
    Action = abi::RT_SIGACTION[ARM as usize],
    Pid = abi::GETPID[ARM as usize],
    Tid = abi::GETTID[ARM as usize],
    Tasks = abi::GETDENTS64[ARM as usize],
    Signal = abi::TGKILL[ARM as usize],
    Futex = abi::FUTEX[ARM as usize],
    Clock = abi::CLOCK_GETTIME[ARM as usize],
    Yield = abi::SCHED_YIELD[ARM as usize],
}

enum Call {
    Sys(Sys, Args),
    Protect(abi::VerifiedProtect, bool),
}

// No caller supplies a raw syscall number. Only Protect carries permissions.
#[inline(always)]
unsafe fn syscall(call: Call) -> isize {
    let (nr, args) = match call {
        Call::Sys(sys_nr, args) => (sys_nr as usize, args),
        Call::Protect(prot, guarded) => {
            let flags = abi::linux_flags(prot.flags(), guarded);
            (
                NR[abi::SYS_MPROTECT],
                [prot.addr(), prot.size(), flags, 0, 0, 0],
            )
        }
    };
    let ret: isize;
    unsafe {
        #[cfg(target_arch = "x86_64")]
        asm!("syscall", inlateout("rax") nr => ret,
             in("rdi") args[0], in("rsi") args[1], in("rdx") args[2],
             in("r10") args[3], in("r8") args[4], in("r9") args[5],
             lateout("rcx") _, lateout("r11") _, options(nostack));
        #[cfg(target_arch = "aarch64")]
        asm!("svc 0", in("x8") nr, inlateout("x0") args[0] => ret,
             in("x1") args[1], in("x2") args[2], in("x3") args[3],
             in("x4") args[4], in("x5") args[5], options(nostack));
    }
    ret
}

#[inline(always)]
unsafe fn sys(sys_nr: Sys, args: Args) -> isize {
    unsafe { syscall(Call::Sys(sys_nr, args)) }
}

// Kernel sigaction layout (both LP64 ABIs): handler, flags, restorer, mask.
pub(crate) type SigAction = [usize; 4];

#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
unsafe extern "C" fn restore_rt() -> ! {
    core::arch::naked_asm!("mov eax, 15", "syscall");
}

unsafe extern "C" fn park_trampoline(_: i32, _: *mut u8, context: *mut u8) {
    let Ok(me) = tid() else {
        return;
    };
    let offset = abi::SIGNAL_PC[ARM as usize];
    // SAFETY: Linux passes a valid `ucontext_t` to `SA_SIGINFO` handlers; `SIGNAL_PC` holds
    // the verified byte offset of the saved instruction pointer for the current architecture.
    let pc = unsafe { context.add(offset).cast::<usize>().read() };
    quiesce::on_park(me as usize, pc);
}

pub(crate) fn park_handler_addr() -> usize {
    park_trampoline as *const () as usize
}

pub(crate) fn park_sigaction() -> SigAction {
    #[cfg(target_arch = "x86_64")]
    let (flag, restorer) = (abi::SA_RESTORER, restore_rt as *const () as usize);
    // Without SA_RESTORER Linux arm64 supplies the vDSO sigtramp (syscall 139).
    #[cfg(target_arch = "aarch64")]
    let (flag, restorer) = (0, 0);
    let flags = abi::SA_SIGINFO | abi::SA_RESTART | flag;
    [park_handler_addr(), flags, restorer, usize::MAX]
}

pub(crate) fn sigaction(sig: usize, new_action: Option<&SigAction>) -> Result<SigAction> {
    let mut old_action = [0usize; 4];
    let new_ptr = new_action.map_or(0, |action| action.as_ptr() as usize);
    let args = [
        sig,
        new_ptr,
        old_action.as_mut_ptr() as usize,
        abi::SIGSET_SIZE,
        0,
        0,
    ];
    for _ in 0..3 {
        if unsafe { sys(Sys::Action, args) } == 0 {
            return Ok(old_action);
        }
    }
    Err(abi::EOPNOTSUPP)
}

pub fn tid() -> Result<u32> {
    let raw = unsafe { sys(Sys::Tid, [0; 6]) };
    ensure!(raw > 0 && raw <= i32::MAX as isize, abi::EOPNOTSUPP);
    Ok(raw as u32)
}

pub(crate) fn tgkill(tgid: usize, thread_id: usize, sig: usize) -> isize {
    unsafe { sys(Sys::Signal, [tgid, thread_id, sig, 0, 0, 0]) }
}

pub(crate) fn getdents64(fd: usize, buffer: &mut [u8]) -> isize {
    let args = [fd, buffer.as_mut_ptr() as usize, buffer.len(), 0, 0, 0];
    unsafe { sys(Sys::Tasks, args) }
}

#[cfg(target_arch = "x86_64")]
pub fn check_leave() -> Result<()> {
    let mut status = 0usize;
    let args = [abi::SHSTK_STATUS, &raw mut status as usize, 0, 0, 0, 0];
    abi::check_leave(unsafe { sys(Sys::Shadow, args) }, status)
}

/// Allocate a private anonymous RW mapping; roll back immediately if the kernel
/// ignores `MAP_FIXED_NOREPLACE` and returns an unexpected address.
pub unsafe fn map(hint: usize, size: usize, fixed: bool) -> Result<usize> {
    let args = [hint, size, abi::RW, abi::map_flags(fixed), usize::MAX, 0];
    let ret = unsafe { sys(Sys::Map, args) };
    ensure!(ret >= 0, ret as i32);
    // Older kernels may ignore MAP_FIXED_NOREPLACE and honor only the hint.
    if abi::accepted_address(ret as usize, hint, fixed) {
        return Ok(ret as usize);
    }
    unsafe { unmap(ret as usize, size) };
    Err(abi::ENOMEM)
}

pub unsafe fn unmap(addr: usize, size: usize) {
    unsafe { sys(Sys::Unmap, [addr, size, 0, 0, 0, 0]) };
}

pub struct Vm(pub bool);
pub fn vm() -> Result<Vm> {
    Ok(Vm(false))
}

impl Vm {
    #[inline(always)]
    // The caller owns the mapping transition. Validation alone cannot ensure that.
    pub unsafe fn protect(&self, prot: abi::VerifiedProtect) -> i32 {
        unsafe { syscall(Call::Protect(prot, self.0)) as i32 }
    }

    #[cfg(target_arch = "x86_64")]
    #[inline(always)]
    pub unsafe fn flush(&self, _start: usize, _end: usize) {
        // Serialize the writer. Other CPUs still need a synchronized restart.
        unsafe {
            asm!("mfence", "mov rsi, rbx", "cpuid", "mov rbx, rsi",
                 inout("eax") 0 => _, out("ecx") _, out("edx") _, out("rsi") _, options(nostack));
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[inline(always)]
    pub unsafe fn flush(&self, start: usize, end: usize) {
        let ctr: usize;
        // SAFETY: The caller supplies a mapped interval for cache maintenance.
        unsafe { asm!("mrs {}, ctr_el0", out(reg) ctr, options(nostack)) };
        let (data, inst) = abi::cache_lines(ctr);
        for addr in (start & !(data - 1)..end).step_by(data) {
            unsafe { asm!("dc cvau, {}", in(reg) addr, options(nostack)) };
        }
        unsafe { asm!("dsb ish", options(nostack)) };
        for addr in (start & !(inst - 1)..end).step_by(inst) {
            unsafe { asm!("ic ivau, {}", in(reg) addr, options(nostack)) };
        }
        unsafe { asm!("dsb ish", "isb", options(nostack)) };
    }
}

/// Open a `/proc/*` pseudo-file with `O_CLOEXEC`, refusing stdio descriptors
/// (`fd < 3`) and closing the descriptor unconditionally on every exit path.
pub(crate) fn with_proc<T>(path: &CStr, read: impl FnOnce(usize) -> Result<T>) -> Result<T> {
    let fd = unsafe { sys(Sys::Open, abi::open_args(path.as_ptr() as usize)) };
    ensure!(fd >= 0, fd as i32);
    let res = if fd < abi::STDIO_FD_END {
        Err(abi::EBADF)
    } else {
        read(fd as usize)
    };
    unsafe { sys(Sys::Close, [fd as usize, 0, 0, 0, 0, 0]) };
    res
}

/// Read a task stat record without splitting on embedded newlines in `comm`.
pub(super) fn read_proc_once<T>(path: &CStr, parse: impl FnOnce(&[u8]) -> Option<T>) -> Option<T> {
    with_proc(path, |fd| {
        let mut buf = MaybeUninit::<[u8; 512]>::uninit();
        let ptr = buf.as_mut_ptr().cast::<u8>();
        let mut used = 0;
        for _ in 0..model::MAX_EINTR_RETRIES {
            // SAFETY: used < 512 and read can write only the remaining suffix.
            let rc = unsafe { sys(Sys::Read, [fd, ptr.add(used) as usize, 512 - used, 0, 0, 0]) };
            if rc == abi::EINTR {
                continue;
            }
            ensure!(rc >= 0, rc as i32);
            ensure!(rc as usize <= 512 - used, abi::EBUSY);
            used += rc as usize;
            // A newline inside comm need not terminate the record.
            if rc == 0 || used == 512 {
                ensure!(used > 0, abi::EBUSY);
                // SAFETY: successive reads initialized this contiguous prefix.
                let bytes = unsafe { core::slice::from_raw_parts(ptr, used) };
                return Ok(parse(bytes));
            }
        }
        Err(abi::EBUSY)
    })
    .ok()?
}

/// Stream `/proc/*` lines through bounded 512B+512B stack buffers,
/// retrying `EINTR` up to a bounded cap and skipping overlong path tails.
pub(crate) fn each_line(path: &CStr, visit: impl FnMut(&[u8], bool) -> Result<bool>) -> Result<()> {
    let read = |fd| {
        move |buf: &mut [u8; 512]| unsafe {
            sys(Sys::Read, [fd, buf.as_mut_ptr() as usize, 512, 0, 0, 0])
        }
    };
    with_proc(path, |fd| each_line_read(read(fd), visit))
}

fn each_line_read(
    mut read: impl FnMut(&mut [u8; 512]) -> isize,
    mut visit: impl FnMut(&[u8], bool) -> Result<bool>,
) -> Result<()> {
    let mut chunk = [0u8; 512];
    let mut line = [0u8; 512];
    let mut used = 0usize;
    let mut truncated = false;
    for _ in 0..model::MAX_PROC_READS {
        let count = read(&mut chunk);
        if count == abi::EINTR {
            continue;
        }
        ensure!(count >= 0, count as i32);
        if count == 0 {
            if used != 0 || truncated {
                visit(line.get(..used).ok_or(abi::ENOSPC)?, truncated)?;
            }
            return Ok(());
        }
        let mut rest = chunk.get(..count as usize).ok_or(abi::ENOSPC)?;
        while !rest.is_empty() {
            let nl = rest.iter().position(|&byte| byte == b'\n');
            let at = nl.map_or(rest.len(), |idx| idx + 1);
            let (part, tail) = rest.split_at_checked(at).ok_or(abi::ENOSPC)?;
            rest = tail;
            if maps::push_line(&mut line, &mut used, &mut truncated, part) {
                let done = visit(line.get(..used).ok_or(abi::ENOSPC)?, truncated)?;
                used = 0;
                truncated = false;
                if done {
                    return Ok(());
                }
            }
        }
    }
    Err(abi::EBUSY)
}

// VmFlags belongs to the preceding VMA, including when two adjacent RX
// mappings differ only in BTI. Missing or truncated metadata fails closed.
#[cfg(any(target_arch = "aarch64", test))]
fn guarded(line: &[u8], at: usize, target: &mut bool, trunc: bool) -> Result<Option<bool>> {
    if let Some(flags) = line.strip_prefix(b"VmFlags:") {
        if *target {
            ensure!(!trunc, abi::ENOSPC);
            return Ok(Some(
                flags.split(u8::is_ascii_whitespace).any(maps::bti_token),
            ));
        }
    } else if maps::parse_line(line).is_some() {
        *target = maps::next_vma(*target, maps::lookup(line, at, 1).is_ok())?;
    }
    Ok(None)
}

#[cfg(target_arch = "aarch64")]
pub fn bti(at: usize) -> Result<bool> {
    if aux_value(abi::AT_HWCAP2)? & abi::HWCAP2_BTI == 0 {
        return Ok(false);
    }
    let mut target = false;
    let mut found = None;
    each_line(c"/proc/self/smaps", |line, trunc| {
        found = guarded(line, at, &mut target, trunc)?;
        Ok(found.is_some())
    })?;
    found.ok_or(abi::EOPNOTSUPP)
}

pub fn perms(addr: usize, len: usize) -> Result<usize> {
    let mut found = None;
    each_line(c"/proc/self/maps", |line, _| {
        found = maps::lookup(line, addr, len).ok();
        Ok(found.is_some())
    })?;
    found.ok_or(abi::EOPNOTSUPP)
}

pub fn candidates(target: usize, len: usize, page: usize) -> Result<super::Cands> {
    let mut out = [0usize; 64];
    let mut count = 0usize;
    let mut low = 0usize;
    let mut covered = target;
    let mut rx = (target, target);
    let end = target.checked_add(len).ok_or(abi::EOPNOTSUPP)?;
    each_line(c"/proc/self/maps", |line, _| {
        if let Some((start, stop, prot)) = maps::parse_line(line) {
            covered = maps::cover(covered, end, start, stop, prot, abi::RX);
            if prot == abi::RX && start <= target && target < stop {
                rx = (start, stop);
            }
            count = layout::candidate(&mut out, count, target, page, ARM, low, start);
            low = layout::larger(low, stop);
        }
        Ok(false)
    })?;
    ensure!(target < end && covered == end, abi::EOPNOTSUPP);
    Ok((out, count, rx))
}

fn aux_value(key: usize) -> Result<usize> {
    let mut data = [0usize; 128];
    let bytes = core::mem::size_of_val(&data);
    let read_bytes = with_proc(c"/proc/self/auxv", |fd| {
        for _ in 0..model::MAX_EINTR_RETRIES {
            // SAFETY: The read is bounded by the writable array size in bytes.
            let rc = unsafe { sys(Sys::Read, [fd, data.as_mut_ptr() as usize, bytes, 0, 0, 0]) };
            if rc != abi::EINTR {
                return match abi::read_step(0, bytes, rc, false) {
                    abi::Read::Done(end) => Ok(end),
                    abi::Read::Failed(err) => Err(err),
                    abi::Read::More => Err(abi::ENOSPC),
                };
            }
        }
        Err(abi::EBUSY)
    })?;
    layout::aux(
        data.get(..read_bytes / size_of::<usize>())
            .ok_or(abi::ENOSPC)?,
        key,
    )
    .map_err(errno)
}

pub fn page_size() -> Result<usize> {
    aux_value(abi::AT_PAGESZ)
}

#[cfg(target_arch = "aarch64")]
pub fn pac() -> Result<bool> {
    Ok(aux_value(abi::AT_HWCAP)? & abi::HWCAP_PACA != 0)
}

#[cfg(target_arch = "x86_64")]
pub fn ibt() -> bool {
    each_line(c"/proc/self/status", maps::ibt_line).is_err()
}

pub fn single_threaded() -> bool {
    let mut found = false;
    let mut ok = true;
    let res = each_line(c"/proc/self/status", |line, trunc| {
        if line.starts_with(b"Threads:") {
            ok &= !found && !trunc && maps::single_threaded(line);
            found = true;
        }
        Ok(!ok)
    });
    res.is_ok() && found && ok
}

pub fn mask_signals(old_mask: &mut u64) -> Result<()> {
    let all = &abi::ALL_SIGNALS as *const u64 as usize;
    let args = abi::signal_args(abi::SIG_BLOCK, all, old_mask as *mut u64 as usize);
    // SAFETY: Both masks are live kernel-sized words, with exclusive output.
    super::checked(unsafe { sys(Sys::Mask, args) } as i32)
}

pub fn restore_signals(old_mask: u64) {
    let args = abi::signal_args(abi::SIG_SETMASK, &old_mask as *const u64 as usize, 0);
    // SAFETY: The kernel reads a single live mask and has no output pointer.
    unsafe { sys(Sys::Mask, args) };
}

pub fn now() -> Result<usize> {
    let mut ts = [0usize; 2];
    let args = [1, ts.as_mut_ptr() as usize, 0, 0, 0, 0];
    ensure!(unsafe { sys(Sys::Clock, args) } == 0, abi::EOPNOTSUPP);
    Ok(ts[0].wrapping_mul(1_000_000_000).wrapping_add(ts[1]))
}

pub fn yield_now() {
    unsafe { sys(Sys::Yield, [0; 6]) };
}

pub fn pid() -> Result<u32> {
    let raw_pid = unsafe { sys(Sys::Pid, [0; 6]) };
    ensure!(
        raw_pid > 0 && (raw_pid as usize) <= (model::MAX_PID as usize),
        abi::EOPNOTSUPP
    );
    Ok(raw_pid as u32)
}

/// Wait on a 32-bit futex word with a relative timeout.
/// Returns `true` when the kernel waited or raced (`0`, `-EAGAIN`, `-ETIMEDOUT`),
/// and `false` on immediate failure/interruption (`-ENOSYS`, `-EPERM`, `-EINTR`, etc.).
pub fn futex_wait(word: *const u32, expected: u32, timeout_ns: usize) -> bool {
    const FUTEX_WAIT_PRIVATE: usize = 128;
    const EAGAIN: isize = -11;
    const ETIMEDOUT: isize = -110;
    let ts = [timeout_ns / 1_000_000_000, timeout_ns % 1_000_000_000];
    let args = [
        word as usize,
        FUTEX_WAIT_PRIVATE,
        expected as usize,
        ts.as_ptr() as usize,
        0,
        0,
    ];
    // SAFETY: The timeout lives through the call and the kernel checks the word.
    let rc = unsafe { sys(Sys::Futex, args) };
    rc == 0 || rc == EAGAIN || rc == ETIMEDOUT
}

pub fn futex_wake(word: *const u32, count: u32) {
    let args = [
        word as usize,
        abi::FUTEX_WAKE_PRIVATE,
        count as usize,
        0,
        0,
        0,
    ];
    unsafe { sys(Sys::Futex, args) };
}

#[cfg(test)]
#[path = "../tests/linux/bti.rs"]
mod bti_tests;

#[cfg(test)]
#[path = "../tests/linux/quiesce.rs"]
mod quiesce_tests;
