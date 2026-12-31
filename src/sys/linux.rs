//! Linux raw-syscall OS backend.
//!
//! Every kernel call bypasses libc wrappers so host `errno`, heap allocators,
//! and potentially hooked libc functions (`mmap`, `mprotect`, `openat`, `read`)
//! are never disturbed.
use super::{os_ops::*, ARM};
use crate::abi;
use core::{arch::asm, ffi::CStr};

use super::atomic::{wait_until, AtomicWord, BoundedEvent, QUIESCE_LOCK};
use crate::{lifecycle, maps, quiesce::*, sync};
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
    on_park(&mut Linux, me as usize, pc);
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
    let old = old_action.as_mut_ptr() as usize;
    let args = [sig, new_ptr, old, abi::SIGSET_SIZE, 0, 0];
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
pub fn map(hint: usize, size: usize, fixed: bool) -> Result<usize> {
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

impl Protect for &Vm {
    #[inline(always)]
    fn apply(&mut self, prot: abi::VerifiedProtect, _: bool) -> i32 {
        unsafe { syscall(Call::Protect(prot, self.0)) as i32 }
    }
}

impl Vm {
    // The caller owns the mapping transition.
    #[inline(always)]
    pub unsafe fn protect(&self, request: Request, _restore: usize) -> i32 {
        linux_protect_ops(&mut &*self, request)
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

struct ProcFd(usize);

/// Open a `/proc/*` pseudo-file with `O_CLOEXEC`, refusing stdio descriptors
/// (`fd < 3`) and closing the descriptor unconditionally on every exit path.
fn with_proc<T>(path: &CStr, read: impl FnOnce(ProcFd) -> Result<T>) -> Result<T> {
    let fd = unsafe { sys(Sys::Open, abi::open_args(path.as_ptr() as usize)) };
    ensure!(fd >= 0, fd as i32);
    let res = if fd < abi::STDIO_FD_END {
        Err(abi::EBADF)
    } else {
        read(ProcFd(fd as usize))
    };
    unsafe { sys(Sys::Close, [fd as usize, 0, 0, 0, 0, 0]) };
    res
}

// Only byte buffers and native words accept arbitrary kernel bytes.
trait ProcWord {}
impl ProcWord for u8 {}
impl ProcWord for usize {}
impl<T: ProcWord> LinuxOs<T> for ProcFd {
    fn read(&mut self, buf: &mut [T]) -> isize {
        let len = core::mem::size_of_val(buf);
        unsafe { sys(Sys::Read, [self.0, buf.as_mut_ptr() as usize, len, 0, 0, 0]) }
    }
}

impl<F: FnMut(&[u8], bool) -> Result<bool>> Lines for F {
    fn visit(&mut self, line: &[u8], truncated: bool) -> Result<bool> {
        self(line, truncated)
    }
}

pub fn each_line(path: &CStr, mut visit: impl FnMut(&[u8], bool) -> Result<bool>) -> Result<()> {
    with_proc(path, |mut fd| each_line_read_ops(&mut fd, &mut visit))
}

#[cfg(target_arch = "aarch64")]
pub fn bti(at: usize) -> Result<bool> {
    if aux_value(abi::AT_HWCAP2)? & abi::HWCAP2_BTI == 0 {
        return Ok(false);
    }
    let mut target = false;
    let mut found = None;
    each_line(c"/proc/self/smaps", |line, trunc| {
        found = guarded_ops(line, at, &mut target, trunc)?;
        Ok(found.is_some())
    })?;
    found.ok_or(abi::EOPNOTSUPP)
}

pub fn perms(addr: usize, len: usize) -> Result<usize> {
    let mut found = None;
    each_line(c"/proc/self/maps", |line, _| {
        found = perms_ops(line, addr, len);
        Ok(found.is_some())
    })?;
    found.ok_or(abi::EOPNOTSUPP)
}

pub fn candidates(target: usize, len: usize, page: usize) -> Result<Cands> {
    let end = target.checked_add(len).ok_or(abi::EOPNOTSUPP)?;
    let mut out = ([0; 64], 0, (target, target));
    let mut range = (0, target);
    each_line(c"/proc/self/maps", |line, _| {
        candidates_ops(line, target, end, page, ARM, &mut range, &mut out);
        Ok(false)
    })?;
    ensure!(target < end && range.1 == end, abi::EOPNOTSUPP);
    Ok(out)
}

fn aux_value(key: usize) -> Result<usize> {
    with_proc(c"/proc/self/auxv", |mut fd| aux_value_ops(&mut fd, key))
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
    each_line(c"/proc/self/status", crate::maps::ibt_line).is_err()
}

pub fn single_threaded() -> bool {
    let mut found = false;
    each_line(c"/proc/self/status", |line, trunc| {
        single_threaded_ops(line, trunc, &mut found)
    })
    .is_ok()
        && found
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
    Ok(abi::clock_ns(ts[0], ts[1]))
}

pub fn yield_now() {
    unsafe { sys(Sys::Yield, [0; 6]) };
}

pub fn pid() -> Result<u32> {
    abi::owner_pid(unsafe { sys(Sys::Pid, [0; 6]) })
}

/// Wait on a 32-bit futex word with a relative timeout.
/// Returns `true` when the kernel waited or raced (`0`, `-EAGAIN`, `-ETIMEDOUT`),
/// and `false` on immediate failure/interruption (`-ENOSYS`, `-EPERM`, `-EINTR`, etc.).
pub fn futex_wait(word: *const u32, expected: u32, timeout_ns: usize) -> bool {
    let ts = [timeout_ns / 1_000_000_000, timeout_ns % 1_000_000_000];
    let time = ts.as_ptr() as usize;
    let addr = word as usize;
    let args = [addr, abi::FUTEX_WAIT_PRIVATE, expected as usize, time, 0, 0];
    // SAFETY: The timeout lives through the call and the kernel checks the word.
    let rc = unsafe { sys(Sys::Futex, args) };
    matches!(rc, 0 | -11 | -110) // Success, EAGAIN or ETIMEDOUT.
}

pub fn futex_wake(word: *const u32) {
    let all = i32::MAX as usize;
    let args = [word as usize, abi::FUTEX_WAKE_PRIVATE, all, 0, 0, 0];
    unsafe { sys(Sys::Futex, args) };
}

static WAKE: BoundedEvent = BoundedEvent::new();

static WRITER_PID: AtomicWord = AtomicWord::new(0);
static WRITER_TID: AtomicWord = AtomicWord::new(0);
static PENDING_SIG: AtomicWord = AtomicWord::new(0);
static PENDING_USED: AtomicWord = AtomicWord::new(0);
static PENDING_OLD: [AtomicWord; 4] = [const { AtomicWord::new(0) }; 4];

struct Slot {
    tid_state: AtomicWord,
    saved_pc: AtomicWord,
    start_time: AtomicWord,
}

static SLOTS: [Slot; SLOTS_MAX] = [const {
    Slot {
        tid_state: AtomicWord::new(0),
        saved_pc: AtomicWord::new(0),
        start_time: AtomicWord::new(0),
    }
}; SLOTS_MAX];

fn writer_alive() -> bool {
    let pid = WRITER_PID.load_acquire();
    let tid = WRITER_TID.load_acquire();
    pid != 0 && tid != 0 && tgkill(pid, tid, 0) != abi::ESRCH
}

pub(super) struct Linux;

impl<F: FnOnce() -> Result<i32>> Commit for Option<F> {
    fn commit(&mut self) -> Result<i32> {
        self.take().ok_or(abi::EBUSY)?()
    }
}

impl QuiesceOs for Linux {
    delegate! { self;
        tasks(r: &mut Round) -> Result<usize> { with_proc(c"/proc/self/task", |fd| r.scan(self, fd.0)) }
        now() -> Result<usize> { now() }
        pid() -> Result<u32> { pid() }
        tid() -> Result<u32> { tid() }
        busy() -> bool { sync::GateOs::load(&mut &QUIESCE_LOCK) != 0 }
        acquire(pid:u32) -> Result<(bool,bool)> { sync::gate_acquire_ops(&mut &QUIESCE_LOCK, pid) }
        finish(drain:bool,keep:bool,pid:u32) { sync::gate_finish_ops(&mut &QUIESCE_LOCK, drain, keep, pid) }
        writer_pid(pid:usize) { WRITER_PID.store_release(pid) }
        writer_tid(tid:usize) { WRITER_TID.store_release(tid) }
        pending() -> usize { PENDING_SIG.load_acquire() }
        used() -> usize { PENDING_USED.load_acquire() }
        save_used(n:usize) { PENDING_USED.store_release(n) }
        previous() -> SigAction { PENDING_OLD.each_ref().map(AtomicWord::load_acquire) }
        handler() -> SigAction { park_sigaction() }
        action(sig:usize,new:Option<&SigAction>) -> Result<SigAction> { sigaction(sig,new) }
        state(i:usize) -> usize { SLOTS[i].tid_state.load_acquire() }
        pc(i:usize) -> usize { SLOTS[i].saved_pc.load_acquire() }
        save_pc(i:usize,pc:usize) { SLOTS[i].saved_pc.store_release(pc) }
        publish(i:usize,tid:usize) { SLOTS[i].tid_state.store_release(tid) }
        bind(i:usize,time:usize) { SLOTS[i].start_time.store_release(time) }
        signal(pid:usize,tid:usize,sig:usize) -> isize { tgkill(pid,tid,sig) }
        getdents(fd:usize,buf:&mut [u8]) -> isize { getdents64(fd,buf) }
        reset() { WAKE.reset() }
        wake() { WAKE.signal_all() }
        wait() { WAKE.wait_bounded(sync::PARK_SLICE_NS, sync::PARK_MAX_WAITS, writer_alive) }
    }
    fn save_pending(&mut self, sig: usize, old: SigAction) {
        // A fork during a correction must see flags and restorer before the new handler.
        for i in (0..old.len()).rev() {
            PENDING_OLD[i].store_release(old[i]);
        }
        PENDING_SIG.store_release(sig);
    }

    fn clear_pending(&mut self) {
        PENDING_USED.store_release(0);
        PENDING_SIG.store_release(0);
    }

    fn restore_disposition(&mut self, sig: usize, old: &SigAction) -> bool {
        let park_addr = park_handler_addr();
        sigaction(sig, None)
            .is_ok_and(|current| current[0] != park_addr || sigaction(sig, Some(old)).is_ok())
    }

    fn read_field(&mut self, path: &[u8], key: &[u8], buf: &mut [u8; 64]) -> Result<(usize, bool)> {
        let path = CStr::from_bytes_with_nul(path).map_err(|_| abi::EBUSY)?;

        let mut len = None;
        let mut duplicate = false;
        let scan = |line: &[u8], truncated: bool| {
            if let Some(value) = line.strip_prefix(key).map(<[u8]>::trim_ascii) {
                ensure!(!truncated, abi::EBUSY);
                duplicate = len.replace(value.len()).is_some();
                let dest = buf.get_mut(..value.len()).ok_or(abi::EBUSY)?;
                dest.copy_from_slice(value);
            }
            Ok(duplicate)
        };
        each_line(path, scan).map_err(|_| abi::EBUSY)?;
        Ok((len.ok_or(abi::EBUSY)?, duplicate))
    }

    fn task_starttime(&mut self, tid: usize) -> Option<usize> {
        let (mut path, start) = maps::format_proc_status(tid);
        path[21] = 0; // Shorten /status to /stat.
        let name = CStr::from_bytes_with_nul(path.get(start..22)?).ok()?;
        // Keep comm intact even when it contains newlines or parentheses.
        with_proc(name, |mut fd| Ok(read_proc_once_ops(&mut fd))).ok()?
    }

    fn retire(&mut self, i: usize) {
        self.bind(i, 0);
        self.publish(i, 0);
    }
    fn pause(&mut self, deadline: usize) {
        let _ = wait_until(deadline, 1, || Ok(false));
    }
    fn await_pc(&mut self, i: usize, pid: usize, deadline: usize) -> Result<()> {
        let slot = &SLOTS[i];
        wait_until(deadline, sync::POLL_MAX_ITERS, || {
            if slot.saved_pc.load_acquire() != 0 {
                return Ok(true);
            }
            let tid = slot.tid_state.load_acquire();
            ensure!(tgkill(pid, tid, 0) != abi::ESRCH, abi::EBUSY);
            Ok(false)
        })
    }
    fn await_exit(
        &mut self,
        i: usize,
        pid: usize,
        me: usize,
        sig: usize,
        tid: usize,
        end: usize,
    ) -> Result<()> {
        let slot = &SLOTS[i];
        let expected = slot.start_time.load_acquire();
        wait_until(end, sync::POLL_MAX_ITERS, || {
            let dead = tgkill(pid, tid, 0) == abi::ESRCH
                || (expected != 0 && self.task_starttime(tid).is_some_and(|cur| cur != expected));
            let leaving = slot.tid_state.load_acquire() & LEAVING != 0;
            // park_sigaction masks all signals and park_trampoline returns via
            // rt_sigreturn immediately after LEAVING. Reaching recovery on that
            // thread proves return even though the writer has masked signals again.
            let clear =
                !dead && leaving && (tid == me || matches!(blocked(self, tid, sig), Ok(false)));
            Ok(lifecycle::drained(dead, leaving, clear))
        })
    }
}

#[cfg(test)]
#[path = "../../tests/linux/bti.rs"]
mod bti_tests;

#[cfg(test)]
#[path = "../../tests/linux/quiesce.rs"]
mod quiesce_tests;
