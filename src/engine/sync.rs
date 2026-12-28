//! Verified, strictly bounded concurrency state machines.
//!
//! Every lock, gate, event wait, poll loop, and retry budget in `verihook` delegates
//! its state transition and termination bound here so Lean 4 proves that no unbounded
//! lock or wait loop can occur.
use super::abi;

/// Highest OS PID representable in the 30-bit owner field (`0x3FFF_FFFE`);
/// `0x3FFF_FFFF` is reserved so `u32::MAX` uniquely represents `POISONED`.
pub const MAX_PID: u32 = 0x3FFF_FFFE;
/// Low bit of a lock word: one or more threads may be sleeping in futex/ulock wait.
pub const WAITERS: u32 = 1;
/// Second bit of a lock word: protected state is mid-mutation (`reserve`/`take`).
pub const DIRTY: u32 = 2;
/// 32-bit sentinel indicating a poisoned mutex low half.
pub const POISONED: u32 = u32::MAX;
/// 64-bit sentinel indicating a permanently poisoned `BoundedMutex`.
pub const POISONED_U64: u64 = u64::MAX;

/// Fast-path yield iterations before marking contention and sleeping in the kernel.
pub const YIELD_LIMIT: usize = 64;
/// Default bounded wait timeout for `BoundedMutex` acquisition (2 seconds).
pub const CONTROL_TIMEOUT_NS: usize = 2_000_000_000;
/// Maximum sleep slice per kernel futex/ulock wait (100 ms).
pub const CONTROL_SLICE_NS: usize = 100_000_000;
/// Fallback attempt cap when `clock_gettime` is unavailable (`64` yields + `32` x 100 ms = 3.2 s).
pub const FALLBACK_ITERS: usize = 96;
/// Hard outer loop bound for `BoundedMutex` acquisition regardless of clock or futex behavior.
pub const MAX_CONTROL_ATTEMPTS: usize = 1_000_000;

/// Relative futex wait slice inside the Linux RT signal handler `park()` (5 ms).
pub const PARK_SLICE_NS: usize = 5_000_000;
/// Emergency deadman escape inside `park()` (2 s, well beyond normal patch/mprotect latency).
pub const PARK_TIMEOUT_NS: usize = 2_000_000_000;
/// Clock-less fallback slice cap inside `park()` (`400` x 5 ms = 2.0 s).
pub const PARK_FALLBACK_WAITS: usize = 400;
/// Hard outer wait cap inside `park()` even if `futex` returns instant errors under seccomp.
pub const PARK_MAX_WAITS: usize = 65_536;

/// Hard CAS retry bound for `ProcessGate::acquire`.
pub const GATE_MAX_RETRIES: usize = 8;
/// Hard CAS retry bound for `BoundedDepth::decrement_bounded`.
pub const DEPTH_MAX_RETRIES: usize = 32;
/// Hard iteration bound for bounded deadline polling loops (`park_all`, `release`).
pub const POLL_MAX_ITERS: usize = 1_000_000;
/// Hard read-chunk bound for streaming `/proc/*` files.
pub const MAX_PROC_READS: usize = 1_000_000;
/// Hard `EINTR` retry bound for single-shot `/proc/self/auxv` reads.
pub const MAX_EINTR_RETRIES: usize = 64;
/// Hard Mach VM region walk bound on Darwin.
pub const MAX_VMA_STEPS: usize = 65_536;
/// Maximum Linux RT signal fallback attempts (`37..=64`).
pub const MAX_RT_SIGNALS: usize = 28;

#[derive(Clone, Copy)]
pub enum MutexStep {
    TryClaim { expected: u64, desired: u64 },
    TryPoison { expected: u64 },
    Yield,
    MarkWaiters { expected: u64, desired: u64 },
    Sleep { expected_lo: u32, slice_ns: usize },
    Fail(i32),
}

#[derive(Clone, Copy)]
pub enum GateAcquire {
    TryClaim {
        expected: u32,
        desired: u32,
        reset_stale: bool,
        recover_drain: bool,
    },
    Busy,
}

/// Encode a valid OS PID and lock flag bits into a 32-bit futex/ulock word.
/// Returns `None` for invalid PIDs (`0` or `> MAX_PID`).
pub fn encode_owner(pid: u32, waiters: bool, dirty: bool) -> Option<u32> {
    if pid == 0 || pid > MAX_PID {
        return None;
    }
    let flags = (if waiters { WAITERS } else { 0 }) | (if dirty { DIRTY } else { 0 });
    Some((pid << 2) | flags)
}

/// Encode `(owner_tid << 32) | encode_owner(pid, waiters, dirty)` into one atomic 64-bit word.
/// Eliminates any two-word acquire/unlock signal-reentry window while keeping the low 32 bits
/// as the exact little-endian futex/ulock word.
pub fn encode_mutex(pid: u32, tid: u32, waiters: bool, dirty: bool) -> Option<u64> {
    if pid == 0 || pid > MAX_PID || tid == 0 {
        return None;
    }
    let flags = (if waiters { WAITERS } else { 0 }) | (if dirty { DIRTY } else { 0 });
    let low = (pid << 2) | flags;
    Some(((tid as u64) << 32) | (low as u64))
}

/// True when the released mutex low word had sleeping waiters that must be woken.
pub fn needs_wake(previous_lo: u32) -> bool {
    previous_lo != POISONED && (previous_lo & WAITERS) != 0
}

/// Bounded microsecond timeout for Darwin `__ulock_wait` (`1..=100_000` us).
/// Guarantees `0` (which means infinite wait in XNU) is never passed.
pub fn darwin_wait_micros(timeout_ns: usize) -> u32 {
    let clamped = if timeout_ns > CONTROL_SLICE_NS {
        CONTROL_SLICE_NS
    } else {
        timeout_ns
    };
    let micros = clamped / 1_000;
    if micros == 0 {
        1
    } else {
        micros as u32
    }
}

/// Pure single-step state transition for acquiring a single-word 64-bit `BoundedMutex`.
///
/// Enforces:
/// - Fail-closed on invalid PID (`-EOPNOTSUPP`), invalid TID (`-EBUSY`), or `POISONED` (`-EBUSY`);
/// - Fork recovery: a non-zero lock owned by a foreign PID resets cleanly
///   (`dirty == false`) or latches `POISONED_U64` (`dirty == true`, torn state);
/// - Immediate same-thread re-entry rejection (`-EBUSY`) with zero acquire/unlock window;
/// - Bounded cross-thread wait with short yield followed by bounded kernel sleep,
///   and a bounded 3.2 s fallback when `clock_gettime` is unavailable.
pub fn mutex_step(
    word: u64,
    my_pid: u32,
    my_tid: u32,
    attempt: usize,
    elapsed_ns: Option<usize>,
    timeout_ns: usize,
) -> MutexStep {
    if my_pid == 0 || my_pid > MAX_PID {
        return MutexStep::Fail(abi::EOPNOTSUPP);
    }
    let Some(fresh) = encode_mutex(my_pid, my_tid, false, false) else {
        return MutexStep::Fail(abi::EBUSY);
    };
    let lo = word as u32;
    if word == POISONED_U64 || lo == POISONED {
        return MutexStep::Fail(abi::EBUSY);
    }
    if word == 0 {
        return MutexStep::TryClaim {
            expected: 0,
            desired: fresh,
        };
    }
    let held_pid = lo >> 2;
    if held_pid != my_pid {
        if (lo & DIRTY) != 0 {
            return MutexStep::TryPoison { expected: word };
        }
        return MutexStep::TryClaim {
            expected: word,
            desired: fresh,
        };
    }
    let held_tid = (word >> 32) as u32;
    if held_tid == my_tid {
        return MutexStep::Fail(abi::EBUSY);
    }
    if attempt >= MAX_CONTROL_ATTEMPTS {
        return MutexStep::Fail(abi::EBUSY);
    }
    if attempt < YIELD_LIMIT {
        return MutexStep::Yield;
    }
    let remaining = match elapsed_ns {
        Some(elapsed) => {
            if elapsed >= timeout_ns {
                return MutexStep::Fail(abi::EBUSY);
            }
            timeout_ns - elapsed
        }
        None => {
            if attempt >= FALLBACK_ITERS {
                return MutexStep::Fail(abi::EBUSY);
            }
            CONTROL_SLICE_NS
        }
    };
    if (lo & WAITERS) == 0 {
        return MutexStep::MarkWaiters {
            expected: word,
            desired: word | (WAITERS as u64),
        };
    }
    let slice_ns = if remaining < CONTROL_SLICE_NS {
        remaining
    } else {
        CONTROL_SLICE_NS
    };
    MutexStep::Sleep {
        expected_lo: lo,
        slice_ns,
    }
}

/// Pure acquisition decision for `ProcessGate` (PID-tagged with recoverable drain).
pub fn gate_acquire(word: u32, my_pid: u32) -> GateAcquire {
    let Some(fresh) = encode_owner(my_pid, false, false) else {
        return GateAcquire::Busy;
    };
    if word == 0 {
        return GateAcquire::TryClaim {
            expected: 0,
            desired: fresh,
            reset_stale: false,
            recover_drain: false,
        };
    }
    if (word >> 2) == my_pid {
        if (word & DIRTY) != 0 {
            return GateAcquire::TryClaim {
                expected: word,
                desired: fresh,
                reset_stale: false,
                recover_drain: true,
            };
        }
        return GateAcquire::Busy;
    }
    GateAcquire::TryClaim {
        expected: word,
        desired: fresh,
        reset_stale: true,
        recover_drain: false,
    }
}

/// Pure release value for `ProcessGate`.
pub fn gate_release(draining: bool, keep_lock: bool, my_pid: u32) -> u32 {
    if draining || keep_lock {
        encode_owner(my_pid, false, draining).unwrap_or(0)
    } else {
        0
    }
}

/// Strictly bounded wait predicate for `BoundedEvent::wait_bounded`.
///
/// Terminates immediately on `signaled != 0` or the hard outer cap `max_waits`.
/// When the monotonic clock is available (`Some(elapsed)`), honors `timeout_ns`
/// so denied futex calls (`-ENOSYS`/`-EPERM`) cannot bypass the deadline in microseconds.
/// When the clock is unavailable (`None`), terminates at `fallback_waits`.
pub fn event_should_wait(
    signaled: u32,
    waits: usize,
    max_waits: usize,
    fallback_waits: usize,
    elapsed_ns: Option<usize>,
    timeout_ns: usize,
) -> bool {
    if signaled != 0 || waits >= max_waits {
        return false;
    }
    match elapsed_ns {
        Some(elapsed) => elapsed < timeout_ns,
        None => waits < fallback_waits,
    }
}

/// Strictly bounded predicate for deadline-based polling (`wait_until`).
pub fn poll_should_continue(
    iter: usize,
    max_iters: usize,
    now_ns: usize,
    deadline_ns: usize,
) -> bool {
    iter < max_iters && now_ns < deadline_ns
}

/// Strictly bounded retry/scan loop budget check.
pub fn budget_allows(step: usize, limit: usize) -> bool {
    step < limit
}
