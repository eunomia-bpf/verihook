//! Unified, strictly bounded synchronization and atomic primitives.
//!
//! This is the sole production module allowed to import `core::sync::atomic` or construct
//! synchronization primitives. Every lock, gate, event wait, and bounded polling loop
//! delegates its state transitions and termination bounds to the verified pure state
//! machines in `crate::sync`.
use super::{abi, checked, os, patch, protection, ptr, sync, Result, Site, ARM};
use core::{
    cell::UnsafeCell,
    sync::atomic::{
        fence, AtomicPtr, AtomicU16, AtomicU32, AtomicU64, AtomicUsize,
        Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst},
    },
};

const _: () = assert!(cfg!(target_endian = "little"));

/// Atomic word cell with explicit Acquire/Release/AcqRel operations.
#[repr(transparent)]
pub struct AtomicWord(AtomicUsize);

impl AtomicWord {
    pub const fn new(value: usize) -> Self {
        Self(AtomicUsize::new(value))
    }

    pub fn load_acquire(&self) -> usize {
        self.0.load(Acquire)
    }

    #[cfg(target_os = "linux")]
    pub fn load_relaxed(&self) -> usize {
        self.0.load(Relaxed)
    }

    pub fn store_release(&self, value: usize) {
        self.0.store(value, Release);
    }

    #[cfg(target_os = "linux")]
    pub fn store_relaxed(&self, value: usize) {
        self.0.store(value, Relaxed);
    }

    pub fn fetch_add_acq_rel(&self, delta: usize) -> usize {
        self.0.fetch_add(delta, AcqRel)
    }

    pub fn fetch_sub_release(&self, delta: usize) -> usize {
        self.0.fetch_sub(delta, Release)
    }

    pub fn enter(&self) -> (usize, ReentrantLease<'_>) {
        let previous = self.0.swap(1, AcqRel);
        (previous, ReentrantLease(self, previous))
    }

    pub fn decrement_bounded(&self) {
        sync::decrement_ops(&mut &self.0, self.load_acquire())
    }

    pub fn exchange(&self, old: usize, new: usize) -> bool {
        self.0.compare_exchange(old, new, SeqCst, Acquire).is_ok()
    }
}

/// x86-64 XSAVE mask, read directly by the dispatcher.
#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_os = "linux", no_mangle)]
pub(super) static IH_XSAVE_MASK: AtomicU32 = AtomicU32::new(0);

#[cfg(target_arch = "x86_64")]
pub fn publish_xsave(mask: u32) {
    IH_XSAVE_MASK.store(mask, Release)
}

/// Atomic pointer cell with Acquire/Release publication.
#[repr(transparent)]
pub struct AtomicRef<T>(AtomicPtr<T>);

impl<T> AtomicRef<T> {
    pub const fn new(ptr: *mut T) -> Self {
        Self(AtomicPtr::new(ptr))
    }

    pub fn load_acquire(&self) -> *mut T {
        self.0.load(Acquire)
    }

    pub fn store_release(&self, ptr: *mut T) {
        self.0.store(ptr, Release);
    }
}

/// Per-thread re-entrancy guard stored in TLS with RAII restoration.
pub struct ReentrantLease<'a>(&'a AtomicWord, usize);

impl Drop for ReentrantLease<'_> {
    fn drop(&mut self) {
        self.0.store_release(self.1)
    }
}

impl sync::DepthOs for &AtomicUsize {
    fn cas_depth(&mut self, old: usize, new: usize) -> core::result::Result<usize, usize> {
        self.compare_exchange(old, new, AcqRel, Acquire)
    }
}

/// The caller supplies an aligned, readable text word.
pub unsafe fn load_u64_seq_cst(addr: usize) -> u64 {
    unsafe { (*(addr as *const AtomicU64)).load(SeqCst) }
}

// Prepare both requests and all dynamic symbols before removing execute.
// Keep the entire writable interval inside the linker-bounded text section.
#[inline(never)]
#[cfg_attr(target_os = "linux", link_section = "vh_patch")]
pub(super) fn commit_text(
    site: &Site,
    patch: &patch::Patch,
    bytes: &[u8],
    word: Option<u64>,
    restore: bool,
) -> Result<i32> {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let vm = os::Vm(site.arm.1);
    #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
    let vm = os::vm()?;
    let flags = abi::text_write(site.plan.live, restore);
    let write = protection(patch.at, patch.len, flags, site.page)?;
    let rx = protection(patch.at, patch.len, abi::RX, site.page)?;
    // SAFETY: The site retains its mapped patch window through flush and RX restore.
    checked(unsafe { vm.protect(write, abi::RX) })?;
    if let Some(word) = word {
        // SAFETY: `patch.at..patch.at+patch.len` lies inside an aligned 8-byte writable text qword.
        unsafe { (*((patch.at & !7) as *const AtomicU64)).store(word, SeqCst) };
    } else if ARM && !restore {
        // SAFETY: AArch64 instructions are 4-byte aligned and writable under `prot`.
        unsafe { (*(patch.at as *const AtomicU32)).store(patch.word, SeqCst) };
    } else {
        // SAFETY: Caller ensured quiescence or single-threaded masked-signal execution.
        for (offset, byte) in bytes.iter().enumerate() {
            unsafe { ptr::write_volatile((patch.at + offset) as *mut u8, *byte) };
        }
        if !restore && site.plan.hotpatch {
            fence(SeqCst);
            // SAFETY: 2-byte short jump publishes the already-written 5-byte prologue entry.
            unsafe { (*(site.target as *const AtomicU16)).store(crate::hotpatch::JUMP, SeqCst) };
        }
    }
    unsafe {
        vm.flush(patch.at, patch.at + patch.len);
        Ok(vm.protect(rx, abi::RX))
    }
}

/// Bounded, non-reentrant, fork-safe, zero-alloc mutex backed by OS futex/ulock.
///
/// A single `AtomicU64` packs `((owner_tid as u64) << 32) | ((owner_pid as u64) << 2) | DIRTY | WAITERS`
/// (`0` = free, `u64::MAX` = poisoned). Packing PID and TID into one atomic word eliminates
/// any signal-reentry stall window on acquire/unlock while keeping the little-endian low 32 bits
/// as the exact OS futex/ulock wait word.
pub struct BoundedMutex<T> {
    state: AtomicU64,
    data: UnsafeCell<T>,
}

// SAFETY: `BoundedMutex` enforces single-thread exclusive access in the owning process
// (requiring `T: Send` to transfer `&T`/`&mut T` across threads) and poisons fail-closed
// if a child forks mid-mutation.
unsafe impl<T: Send> Sync for BoundedMutex<T> {}

struct DirtyGuard<'a> {
    state: &'a AtomicU64,
    clear_on_drop: bool,
}

impl Drop for DirtyGuard<'_> {
    fn drop(&mut self) {
        if self.clear_on_drop {
            self.state.fetch_and(!(sync::DIRTY as u64), Release);
        }
    }
}

pub struct MutexGuard<'a, T> {
    mutex: &'a BoundedMutex<T>,
}

impl<T> MutexGuard<'_, T> {
    /// Read-only access to the protected state (`DIRTY` remains clear).
    pub fn read(&self) -> &T {
        // SAFETY: `MutexGuard` holds exclusive ownership of `self.mutex`.
        unsafe { &*self.mutex.data.get() }
    }

    /// Hold `DIRTY` until this `MutexGuard` drops so a concurrent `fork()` during
    /// multi-step `attach`/`toggle` (`change()`) fails closed instead of stealing
    /// a half-applied patch state.
    pub fn mark_dirty(&mut self) {
        self.mutex.state.fetch_or(sync::DIRTY as u64, AcqRel);
    }

    /// Bracket an in-place mutation with `DIRTY` so a concurrent `fork()` fails closed.
    pub fn mutate<R>(&mut self, operation: impl FnOnce(&mut T) -> R) -> R {
        let prev = self.mutex.state.fetch_or(sync::DIRTY as u64, AcqRel);
        let _dirty = DirtyGuard {
            state: &self.mutex.state,
            clear_on_drop: (prev & (sync::DIRTY as u64)) == 0,
        };
        // SAFETY: `MutexGuard` holds exclusive ownership and marks `DIRTY` across mutation.
        operation(unsafe { &mut *self.mutex.data.get() })
    }
}

impl<T> Drop for MutexGuard<'_, T> {
    fn drop(&mut self) {
        sync::unlock_ops(&mut (&self.mutex.state, None));
    }
}

impl<T> BoundedMutex<T> {
    pub const fn new(value: T) -> Self {
        Self {
            state: AtomicU64::new(0),
            data: UnsafeCell::new(value),
        }
    }

    /// Acquire using the real OS PID and TID (safe: cannot forge foreign-PID fork stealing).
    pub fn lock(&self, timeout_ns: usize) -> Result<MutexGuard<'_, T>> {
        self.lock_inner(os::pid()?, os::tid()?, timeout_ns)
    }

    /// Test-only injection of synthetic IDs must exclude concurrent ownership.
    #[cfg(test)]
    pub unsafe fn lock_with(
        &self,
        pid: u32,
        tid: u32,
        timeout: usize,
    ) -> Result<MutexGuard<'_, T>> {
        self.lock_inner(pid, tid, timeout)
    }

    fn lock_inner(&self, pid: u32, tid: u32, timeout: usize) -> Result<MutexGuard<'_, T>> {
        sync::lock_ops(&mut (&self.state, None), pid, tid, timeout)?;
        Ok(MutexGuard { mutex: self })
    }

    #[cfg(test)]
    pub fn raw_state(&self) -> u64 {
        self.state.load(Acquire)
    }

    #[cfg(test)]
    pub fn raw_set_for_test(&self, state: u64) {
        self.state.store(state, Release);
    }
}

// The timestamp belongs to one acquisition. The low word is at offset zero.
impl sync::MutexOs for (&AtomicU64, Option<usize>) {
    fn load(&mut self) -> u64 {
        self.0.load(Acquire)
    }
    fn elapsed(&mut self) -> Option<usize> {
        let now = os::now().ok()?;
        Some(now.wrapping_sub(*self.1.get_or_insert(now)))
    }
    fn cas_u64(&mut self, old: u64, new: u64, claim: bool) -> bool {
        let order = if claim { Acquire } else { AcqRel };
        self.0.compare_exchange(old, new, order, Relaxed).is_ok()
    }
    fn yield_now(&mut self) {
        os::yield_now()
    }
    fn futex_wait(&mut self, expected: u32, ns: usize) -> bool {
        os::futex_wait(self.0.as_ptr().cast(), expected, ns)
    }
    fn swap(&mut self, word: u64) -> u64 {
        self.0.swap(word, Release)
    }
    fn futex_wake(&mut self) {
        os::futex_wake(self.0.as_ptr().cast())
    }
}

#[cfg(target_os = "linux")]
impl sync::GateOs for &AtomicU32 {
    fn load(&mut self) -> u32 {
        AtomicU32::load(self, Acquire)
    }
    fn cas_u32(&mut self, old: u32, new: u32) -> bool {
        self.compare_exchange(old, new, Acquire, Relaxed).is_ok()
    }
    fn store(&mut self, word: u32) {
        AtomicU32::store(self, word, Release)
    }
}

/// PID-tagged gate with retryable cleanup for process-wide Linux quiescing.
#[cfg(target_os = "linux")]
pub struct ProcessGate(AtomicU32);

#[cfg(target_os = "linux")]
impl ProcessGate {
    pub const fn new() -> Self {
        Self(AtomicU32::new(0))
    }

    pub fn is_busy(&self) -> bool {
        self.0.load(Acquire) != 0
    }

    /// Try to claim the gate for `owner_pid` within a bounded number of CAS attempts.
    /// Returns `Ok((reset_stale, recover_drain))` when a stale parent-PID lock was
    /// recovered after `fork()` or an undrained same-process round must be drained first.
    pub fn acquire(&self, owner_pid: u32) -> Result<(bool, bool)> {
        sync::gate_acquire_ops(&mut &self.0, owner_pid)
    }

    pub fn finish(&self, draining: bool, keep_lock: bool, owner_pid: u32) {
        sync::gate_finish_ops(&mut &self.0, draining, keep_lock, owner_pid);
    }

    #[cfg(test)]
    pub fn raw_load(&self) -> u32 {
        self.0.load(Acquire)
    }

    #[cfg(test)]
    pub fn raw_store(&self, value: u32) {
        self.0.store(value, Release);
    }
}

/// Strictly bounded futex-backed one-shot wake event (used by Linux `park()`/`release()`).
#[cfg(target_os = "linux")]
pub struct BoundedEvent(AtomicU32);

#[cfg(target_os = "linux")]
impl BoundedEvent {
    pub const fn new() -> Self {
        Self(AtomicU32::new(0))
    }

    pub fn reset(&self) {
        self.0.store(0, Release);
    }

    pub fn signal_all(&self) {
        self.0.store(1, Release);
        os::futex_wake(self.0.as_ptr());
    }

    #[cfg(test)]
    pub fn is_signaled(&self) -> bool {
        self.0.load(Acquire) != 0
    }

    /// Wait until signaled, writer death (`!writer_alive()`), or `max_waits` hard outer cap.
    /// Does not rely on wall-clock elapsed time, so whole-process stops (`SIGSTOP`, debugger,
    /// cgroup freezer) cannot prematurely release parked siblings during `commit`.
    pub fn wait_bounded(
        &self,
        slice_ns: usize,
        max_waits: usize,
        writer_alive: impl FnMut() -> bool,
    ) {
        sync::event_wait_ops(&mut (&self.0, writer_alive), slice_ns, max_waits);
    }
}

#[cfg(target_os = "linux")]
impl<F: FnMut() -> bool> sync::EventOs for (&AtomicU32, F) {
    fn signaled(&mut self) -> u32 {
        self.0.load(Acquire)
    }
    fn writer_alive(&mut self) -> bool {
        (self.1)()
    }
    fn wait(&mut self, ns: usize) {
        if !os::futex_wait(self.0.as_ptr(), 0, ns) {
            os::yield_now();
        }
    }
}

#[cfg(target_os = "linux")]
impl<F: FnMut() -> Result<bool>> sync::PollOs for F {
    fn check(&mut self) -> Result<bool> {
        self()
    }
    fn now(&mut self) -> Result<usize> {
        os::now()
    }
    fn yield_now(&mut self) {
        os::yield_now()
    }
}

/// Strictly bounded deadline polling combinator: terminates on `check() == Ok(true)`,
/// error, `now >= deadline`, or `iter >= max_iters`.
#[cfg(target_os = "linux")]
pub fn wait_until(
    deadline_ns: usize,
    max_iters: usize,
    mut check: impl FnMut() -> Result<bool>,
) -> Result<()> {
    sync::wait_until_ops(&mut check, deadline_ns, max_iters)
}
