//! Unified, strictly bounded synchronization and atomic primitives.
//!
//! This is the sole production module allowed to import `core::sync::atomic` or construct
//! synchronization primitives. Every lock, gate, event wait, and bounded polling loop
//! delegates its state transitions and termination bounds to the verified pure state
//! machines in `crate::engine::sync`.
use crate::{
    engine::{abi, sync as model},
    os, Result,
};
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

    #[inline(always)]
    pub fn load_acquire(&self) -> usize {
        self.0.load(Acquire)
    }

    #[cfg(target_os = "linux")]
    #[inline(always)]
    pub fn load_relaxed(&self) -> usize {
        self.0.load(Relaxed)
    }

    #[inline(always)]
    pub fn store_release(&self, value: usize) {
        self.0.store(value, Release);
    }

    #[cfg(target_os = "linux")]
    #[inline(always)]
    pub fn store_relaxed(&self, value: usize) {
        self.0.store(value, Relaxed);
    }

    #[inline(always)]
    pub fn fetch_add_acq_rel(&self, delta: usize) -> usize {
        self.0.fetch_add(delta, AcqRel)
    }

    #[inline(always)]
    pub fn fetch_sub_release(&self, delta: usize) -> usize {
        self.0.fetch_sub(delta, Release)
    }
}

/// Atomic 32-bit cell (used for x86-64 XSAVE feature mask publication).
#[cfg(target_arch = "x86_64")]
#[repr(transparent)]
pub struct AtomicU32Cell(AtomicU32);

#[cfg(target_arch = "x86_64")]
impl AtomicU32Cell {
    pub const fn new(value: u32) -> Self {
        Self(AtomicU32::new(value))
    }

    #[inline(always)]
    pub fn store_release(&self, value: u32) {
        self.0.store(value, Release);
    }
}

/// Atomic pointer cell with Acquire/Release publication.
#[repr(transparent)]
pub struct AtomicRef<T>(AtomicPtr<T>);

impl<T> AtomicRef<T> {
    pub const fn new(ptr: *mut T) -> Self {
        Self(AtomicPtr::new(ptr))
    }

    #[inline(always)]
    pub fn load_acquire(&self) -> *mut T {
        self.0.load(Acquire)
    }

    #[inline(always)]
    pub fn store_release(&self, ptr: *mut T) {
        self.0.store(ptr, Release);
    }
}

/// Per-thread re-entrancy guard stored in TLS (zero locking, RAII restoration).
#[repr(transparent)]
pub struct ReentrantGuard(AtomicUsize);

pub struct ReentrantLease<'a> {
    guard: &'a ReentrantGuard,
    previous: usize,
}

impl Drop for ReentrantLease<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        self.guard.0.store(self.previous, Release);
    }
}

impl ReentrantGuard {
    #[inline(always)]
    pub fn load_acquire(&self) -> usize {
        self.0.load(Acquire)
    }

    /// Atomically publish guard stage `1`, returning the prior stage and an RAII restore lease.
    #[inline(always)]
    pub fn enter(&self) -> (usize, ReentrantLease<'_>) {
        let previous = self.0.swap(1, AcqRel);
        (
            previous,
            ReentrantLease {
                guard: self,
                previous,
            },
        )
    }

    #[inline(always)]
    pub fn set_stage(&self, stage: usize) {
        self.0.store(stage, Release);
    }
}

/// Per-thread return-stack depth with strictly bounded CAS decrement (`DEPTH_MAX_RETRIES`).
#[repr(transparent)]
pub struct BoundedDepth(AtomicUsize);

impl BoundedDepth {
    #[inline(always)]
    pub fn load_acquire(&self) -> usize {
        self.0.load(Acquire)
    }

    #[inline(always)]
    pub fn publish(&self, depth: usize) {
        self.0.store(depth, Release);
    }

    #[inline(always)]
    pub fn decrement_bounded(&self, step: impl Fn(usize) -> Option<usize>) -> bool {
        let mut current = self.0.load(Acquire);
        for _ in 0..model::DEPTH_MAX_RETRIES {
            let Some(next) = step(current) else {
                return false;
            };
            match self.0.compare_exchange(current, next, AcqRel, Acquire) {
                Ok(_) => return true,
                Err(observed) => current = observed,
            }
        }
        false
    }
}

/// SeqCst memory barrier used before publishing hotpatch short jumps.
#[inline(always)]
pub fn seq_cst_fence() {
    fence(SeqCst);
}

/// Aligned atomic code-patch and GOT-slot pointer operations.
pub mod patch_atomics {
    use super::*;

    /// Load an aligned 8-byte text word sequentially consistently.
    #[inline(always)]
    pub unsafe fn load_u64_seq_cst(aligned_addr: usize) -> u64 {
        // SAFETY: Caller guarantees `aligned_addr` is 8-byte aligned and readable.
        unsafe { (*(aligned_addr as *const AtomicU64)).load(SeqCst) }
    }

    /// Store an aligned 8-byte text word sequentially consistently.
    #[inline(always)]
    pub unsafe fn store_u64_seq_cst(aligned_addr: usize, word: u64) {
        // SAFETY: Caller guarantees `aligned_addr` is 8-byte aligned and writable.
        unsafe { (*(aligned_addr as *const AtomicU64)).store(word, SeqCst) };
    }

    /// Store an aligned 4-byte AArch64 instruction word sequentially consistently.
    #[inline(always)]
    pub unsafe fn store_u32_seq_cst(aligned_addr: usize, word: u32) {
        // SAFETY: Caller guarantees `aligned_addr` is 4-byte aligned and writable.
        unsafe { (*(aligned_addr as *const AtomicU32)).store(word, SeqCst) };
    }

    /// Store an aligned 2-byte x86-64 hotpatch jump word sequentially consistently.
    #[inline(always)]
    pub unsafe fn store_u16_seq_cst(aligned_addr: usize, word: u16) {
        // SAFETY: Caller guarantees `aligned_addr` is 2-byte aligned and writable.
        unsafe { (*(aligned_addr as *const AtomicU16)).store(word, SeqCst) };
    }

    /// Load an aligned pointer-sized GOT/data slot with Acquire ordering.
    #[inline(always)]
    pub unsafe fn load_usize_acquire(aligned_addr: usize) -> usize {
        // SAFETY: Caller guarantees `aligned_addr` is word-aligned and readable.
        unsafe { (*(aligned_addr as *const AtomicUsize)).load(Acquire) }
    }

    /// Atomically compare-exchange an aligned pointer-sized GOT/data slot.
    #[inline(always)]
    pub unsafe fn compare_exchange_usize_seq_cst(
        aligned_addr: usize,
        expected: usize,
        desired: usize,
    ) -> bool {
        // SAFETY: Caller guarantees `aligned_addr` is word-aligned and writable.
        unsafe { &*(aligned_addr as *const AtomicUsize) }
            .compare_exchange(expected, desired, SeqCst, Acquire)
            .is_ok()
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
            self.state.fetch_and(!(model::DIRTY as u64), Release);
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
        self.mutex.state.fetch_or(model::DIRTY as u64, AcqRel);
    }

    /// Bracket an in-place mutation with `DIRTY` so a concurrent `fork()` fails closed.
    pub fn mutate<R>(&mut self, operation: impl FnOnce(&mut T) -> R) -> R {
        let prev = self.mutex.state.fetch_or(model::DIRTY as u64, AcqRel);
        let _dirty = DirtyGuard {
            state: &self.mutex.state,
            clear_on_drop: (prev & (model::DIRTY as u64)) == 0,
        };
        // SAFETY: `MutexGuard` holds exclusive ownership and marks `DIRTY` across mutation.
        operation(unsafe { &mut *self.mutex.data.get() })
    }
}

impl<T> Drop for MutexGuard<'_, T> {
    fn drop(&mut self) {
        self.mutex.unlock();
    }
}

impl<T> BoundedMutex<T> {
    pub const fn new(value: T) -> Self {
        Self {
            state: AtomicU64::new(0),
            data: UnsafeCell::new(value),
        }
    }

    #[inline(always)]
    fn futex_word(&self) -> *const u32 {
        // Little-endian: byte offset 0 holds the low 32-bit `(owner_pid << 2) | DIRTY | WAITERS`.
        self.state.as_ptr().cast::<u32>()
    }

    fn unlock(&self) {
        let previous = self.state.swap(0, Release);
        if model::needs_wake(previous as u32) {
            os::futex_wake(self.futex_word(), i32::MAX as u32);
        }
    }

    /// Acquire using the real OS PID and TID (safe: cannot forge foreign-PID fork stealing).
    pub fn lock(&self, timeout_ns: usize) -> Result<MutexGuard<'_, T>> {
        let owner_pid = os::pid()?;
        let owner_tid = os::tid()?;
        self.lock_inner(owner_pid, owner_tid, timeout_ns)
    }

    /// Test-only helper for injecting synthetic PIDs/TIDs to exercise fork recovery and re-entry.
    #[cfg(test)]
    pub unsafe fn lock_with(
        &self,
        owner_pid: u32,
        owner_tid: u32,
        timeout_ns: usize,
    ) -> Result<MutexGuard<'_, T>> {
        self.lock_inner(owner_pid, owner_tid, timeout_ns)
    }

    fn lock_inner(
        &self,
        owner_pid: u32,
        owner_tid: u32,
        timeout_ns: usize,
    ) -> Result<MutexGuard<'_, T>> {
        let mut started = None;
        for attempt in 0..model::MAX_CONTROL_ATTEMPTS {
            let word = self.state.load(Acquire);
            let elapsed_ns = if attempt < model::YIELD_LIMIT {
                None
            } else {
                match os::now() {
                    Ok(current) => {
                        let start = *started.get_or_insert(current);
                        Some(current.wrapping_sub(start))
                    }
                    Err(_) => None,
                }
            };
            match model::mutex_step(word, owner_pid, owner_tid, attempt, elapsed_ns, timeout_ns) {
                model::MutexStep::TryClaim { expected, desired } => {
                    if self
                        .state
                        .compare_exchange(expected, desired, Acquire, Relaxed)
                        .is_ok()
                    {
                        return Ok(MutexGuard { mutex: self });
                    }
                }
                model::MutexStep::TryPoison { expected } => {
                    let _ =
                        self.state
                            .compare_exchange(expected, model::POISONED_U64, AcqRel, Relaxed);
                    return Err(abi::EBUSY);
                }
                model::MutexStep::Yield => os::yield_now(),
                model::MutexStep::MarkWaiters { expected, desired } => {
                    let _ = self
                        .state
                        .compare_exchange(expected, desired, AcqRel, Relaxed);
                }
                model::MutexStep::Sleep {
                    expected_lo,
                    slice_ns,
                } => {
                    if !os::futex_wait(self.futex_word(), expected_lo, slice_ns) {
                        os::yield_now();
                    }
                }
                model::MutexStep::Fail(err_code) => return Err(err_code),
            }
        }
        Err(abi::EBUSY)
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
        for _ in 0..model::GATE_MAX_RETRIES {
            let current = self.0.load(Acquire);
            match model::gate_acquire(current, owner_pid) {
                model::GateAcquire::Busy => return Err(abi::EBUSY),
                model::GateAcquire::TryClaim {
                    expected,
                    desired,
                    reset_stale,
                    recover_drain,
                } => {
                    if self
                        .0
                        .compare_exchange(expected, desired, Acquire, Relaxed)
                        .is_ok()
                    {
                        return Ok((reset_stale, recover_drain));
                    }
                }
            }
        }
        Err(abi::EBUSY)
    }

    /// Release, mark draining, or retain the gate according to `engine::sync::gate_release`.
    pub fn finish(&self, draining: bool, keep_lock: bool, owner_pid: u32) {
        self.0
            .store(model::gate_release(draining, keep_lock, owner_pid), Release);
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
        os::futex_wake(self.0.as_ptr(), i32::MAX as u32);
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
        mut writer_alive: impl FnMut() -> bool,
    ) {
        for waits in 0..max_waits {
            let signaled = self.0.load(Acquire);
            // Avoid competing with the writer's task scan for procfs descriptors on entry.
            if signaled != 0
                || !model::event_should_wait(
                    signaled,
                    waits == 0 || writer_alive(),
                    waits,
                    max_waits,
                )
            {
                break;
            }
            if !os::futex_wait(self.0.as_ptr(), 0, slice_ns) {
                os::yield_now();
            }
        }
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
    for iter in 0..max_iters {
        if check()? {
            return Ok(());
        }
        if !model::poll_should_continue(iter, max_iters, os::now()?, deadline_ns) {
            return Err(abi::EBUSY);
        }
        os::yield_now();
    }
    Err(abi::EBUSY)
}
