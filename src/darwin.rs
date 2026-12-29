//! macOS (Darwin) Mach VM / libSystem backend.
//!
//! Uses only `libSystem.B.dylib` symbols, validates exact mapping placement,
//! retries `mach_vm_protect` with `VM_PROT_COPY` when required, and rolls back
//! via verified `abi::revert` whenever observed protections do not match.
use super::*;
use crate::engine::sync as model;

unsafe extern "C" {
    static mach_task_self_: u32;
    fn dlsym(handle: isize, name: *const c_char) -> *mut ();
    fn mmap(addr: usize, size: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> usize;
    fn munmap(addr: usize, size: usize) -> i32;
    fn getpagesize() -> i32;
    fn getpid() -> i32;
    fn sched_yield() -> i32;
    fn pthread_self() -> usize;
    fn pthread_mach_thread_np(thread: usize) -> u32;
    fn clock_gettime(clock_id: i32, tp: *mut [usize; 2]) -> i32;
    fn __ulock_wait(op: u32, addr: *const u32, value: u64, timeout: u32) -> i32;
    fn __ulock_wake(op: u32, addr: *const u32, value: u64) -> i32;
}

type Protect = unsafe extern "C" fn(u32, usize, usize, i32, i32) -> i32;
type Region =
    unsafe extern "C" fn(u32, *mut usize, *mut usize, *mut u32, *mut u32, *mut u32) -> i32;
type Invalidate = unsafe extern "C" fn(usize, usize);

pub struct Vm {
    protect_fn: Protect,
    query: Region,
    invalidate: Invalidate,
    page: usize,
}

// Resolve before changing permissions. No dyld lookup or lazy symbol stub
// may be needed between the writable transition and its matching restore.
pub fn vm() -> Result<Vm> {
    const RTLD_DEFAULT: isize = -2;
    let resolve = |name: &CStr| {
        let sym = unsafe { dlsym(RTLD_DEFAULT, name.as_ptr()) };
        (!sym.is_null()).then_some(sym).ok_or(abi::ENOSYS)
    };
    let protect = resolve(c"mach_vm_protect")?;
    let query = resolve(c"mach_vm_region_recurse")?;
    let invalidate = resolve(c"sys_icache_invalidate")?;
    // SAFETY: Each non-null symbol has the corresponding system ABI.
    Ok(Vm {
        protect_fn: unsafe { function_ptr!(protect, Protect) },
        query: unsafe { function_ptr!(query, Region) },
        invalidate: unsafe { function_ptr!(invalidate, Invalidate) },
        page: page_size()?,
    })
}

pub fn page_size() -> Result<usize> {
    // SAFETY: This query takes no arguments and returns an integer.
    Ok(unsafe { getpagesize() } as usize)
}

#[cfg(target_arch = "aarch64")]
pub fn pac() -> Result<bool> {
    Ok(true)
}

pub unsafe fn unmap(addr: usize, size: usize) {
    unsafe { munmap(addr, size) };
}

pub unsafe fn map(hint: usize, size: usize, exact: bool) -> Result<usize> {
    // MAP_PRIVATE | MAP_ANON; never replace a racing allocation.
    let flags = abi::DARWIN_MAP_PRIVATE_ANON;
    let addr = unsafe { mmap(hint, size, abi::RW as i32, flags, -1, 0) };
    ensure!(addr != usize::MAX, abi::ENOMEM);
    if !abi::accepted_address(addr, hint, exact) {
        unsafe { unmap(addr, size) };
        return Err(abi::ENOMEM);
    }
    Ok(addr)
}

impl Vm {
    pub unsafe fn flush(&self, start: usize, end: usize) {
        unsafe { (self.invalidate)(start, end - start) }
    }

    fn region(&self, mut addr: usize) -> Result<(usize, usize, usize)> {
        let mut size = 0usize;
        let mut depth = u32::MAX;
        let mut count = 32u32;
        let mut info = [MaybeUninit::<u32>::uninit(); 32];
        let data = info.as_mut_ptr().cast();
        let task = unsafe { mach_task_self_ };
        let query = self.query;
        let rc = unsafe { query(task, &mut addr, &mut size, &mut depth, data, &mut count) };
        ensure!(rc == 0 && count > 0 && size != 0, abi::EOPNOTSUPP);
        // The first returned natural_t is the current protection mask.
        let flags = unsafe { info[0].assume_init() };
        let end = addr.checked_add(size).ok_or(abi::ERANGE)?;
        Ok((addr, end, flags as usize))
    }

    fn perms(&self, addr: usize, len: usize) -> Result<usize> {
        let end = addr.checked_add(len).ok_or(abi::ERANGE)?;
        let mut at = addr;
        let mut want = None;
        for _ in 0..model::MAX_VMA_STEPS {
            if at >= end {
                break;
            }
            let (lo, hi, flags) = self.region(at)?;
            let next = engine::maps::cover(at, end, lo, hi, flags, *want.get_or_insert(flags));
            ensure!(next > at, abi::EOPNOTSUPP);
            at = next;
        }
        ensure!(at >= end, abi::EOPNOTSUPP);
        want.ok_or(abi::EOPNOTSUPP)
    }

    fn apply(&self, prot: &abi::VerifiedProtect, copy: bool) -> i32 {
        let mask = abi::mach_protection(prot.flags(), copy);
        unsafe { (self.protect_fn)(mach_task_self_, prot.addr(), prot.size(), 0, mask as i32) }
    }

    // A target in the shared cache must also spare the complete VM regions
    // containing the resolved callees, even under symbol interposition.
    fn spares_callees(&self, prot: &abi::VerifiedProtect) -> bool {
        let code = [
            self.protect_fn as *const (),
            self.query as *const (),
            self.invalidate as *const (),
        ];
        code.into_iter().all(|pc| {
            self.region(pc as usize).is_ok_and(|(lo, hi, _)| {
                lo <= pc as usize && abi::page_disjoint(prot.addr(), prot.size(), lo, hi, self.page)
            })
        })
    }

    // The caller owns the mapping transition. Validation alone cannot ensure that.
    pub unsafe fn protect(&self, prot: abi::VerifiedProtect) -> i32 {
        let (addr, size, flags) = (prot.addr(), prot.size(), prot.flags());
        if flags & 4 == 0 && !self.spares_callees(&prot) {
            return abi::EACCES;
        }
        if self.apply(&prot, false) != 0 && (flags & 2 == 0 || self.apply(&prot, true) != 0) {
            return abi::EACCES;
        }
        let observed = self.perms(addr, size).unwrap_or(0);
        if let Some(mask) = abi::revert(flags, observed) {
            if let Ok(back) = protection(addr, size, mask, self.page) {
                self.apply(&back, false);
            }
            return abi::EACCES;
        }
        0
    }
}

pub fn perms(addr: usize, len: usize) -> Result<usize> {
    vm()?.perms(addr, len)
}

pub fn candidates(pc: usize, len: usize, page: usize) -> Result<super::Cands> {
    let vm = vm()?;
    ensure!(vm.perms(pc, len)? == abi::RX, abi::EOPNOTSUPP);
    let rx = vm
        .region(pc)
        .ok()
        .filter(|&(lo, hi, prot)| lo <= pc && pc < hi && prot == abi::RX)
        .map_or((pc, pc), |(lo, hi, _)| (lo, hi));
    let (mut low, end) = layout::search(pc, ARM);
    let mut out = [0usize; 64];
    let mut count = 0usize;
    for _ in 0..model::MAX_VMA_STEPS {
        if low >= end {
            break;
        }
        let (high, next, _) = vm.region(low)?;
        count = layout::candidate(&mut out, count, pc, page, ARM, low, high);
        ensure!(next > low, abi::EOPNOTSUPP);
        low = next;
    }
    Ok((out, count, rx))
}

#[cfg(target_arch = "x86_64")]
pub fn ibt() -> bool {
    false
}

pub fn single_threaded() -> bool {
    false
}

pub fn mask_signals(_: &mut u64) -> Result<()> {
    Err(abi::EOPNOTSUPP)
}

pub fn restore_signals(_: u64) {}

pub fn yield_now() {
    unsafe { sched_yield() };
}

pub fn now() -> Result<usize> {
    const CLOCK_MONOTONIC: i32 = 6;
    let mut ts = [0usize; 2];
    ensure!(
        unsafe { clock_gettime(CLOCK_MONOTONIC, &mut ts) } == 0,
        abi::EOPNOTSUPP
    );
    Ok(ts[0].wrapping_mul(1_000_000_000).wrapping_add(ts[1]))
}

pub fn pid() -> Result<u32> {
    let raw_pid = unsafe { getpid() };
    ensure!(
        raw_pid > 0 && (raw_pid as u32) <= model::MAX_PID,
        abi::EOPNOTSUPP
    );
    Ok(raw_pid as u32)
}

pub fn tid() -> Result<u32> {
    let port = unsafe { pthread_mach_thread_np(pthread_self()) };
    ensure!(port != 0, abi::EOPNOTSUPP);
    Ok(port)
}

/// Wait on a 32-bit word via XNU `__ulock_wait` (`ULF_NO_ERRNO` preserves caller `errno`).
/// Returns `true` when the kernel waited or raced (`>= 0`, `-EAGAIN`, `-ETIMEDOUT`),
/// and `false` on immediate failure/interruption.
pub fn futex_wait(word: *const u32, expected: u32, timeout_ns: usize) -> bool {
    const ULOCK_WAIT_NO_ERRNO: u32 = 0x0100_0001;
    const EAGAIN: i32 = -35;
    const ETIMEDOUT: i32 = -60;
    let timeout_us = model::darwin_wait_micros(timeout_ns);
    let rc = unsafe { __ulock_wait(ULOCK_WAIT_NO_ERRNO, word, expected as u64, timeout_us) };
    rc >= 0 || rc == EAGAIN || rc == ETIMEDOUT
}

pub fn futex_wake(word: *const u32, count: u32) {
    const ULOCK_WAKE_ONE: u32 = 0x0100_0001;
    const ULOCK_WAKE_ALL: u32 = 0x0100_0101;
    let op = if count > 1 {
        ULOCK_WAKE_ALL
    } else {
        ULOCK_WAKE_ONE
    };
    unsafe { __ulock_wake(op, word, 0) };
}
