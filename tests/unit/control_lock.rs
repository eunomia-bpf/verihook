extern crate std;

use crate::{
    engine::{abi, sync as model},
    os,
    sync::BoundedMutex,
};
use std::{sync::Arc, thread, time::Duration};

#[cfg(target_os = "linux")]
#[test]
fn first_slice_wake_skips_writer_probe() {
    let event = crate::sync::BoundedEvent::new();
    let path = std::format!("/proc/{}/stat", os::tid().unwrap());
    thread::scope(|scope| {
        scope.spawn(|| {
            // Wait for the caller to sleep in the futex before signaling it.
            let deadline = std::time::Instant::now() + Duration::from_secs(1);
            while crate::engine::maps::parse_stat_state(&std::fs::read(&path).unwrap())
                != Some(b'S')
            {
                assert!(std::time::Instant::now() < deadline);
                thread::yield_now();
            }
            event.signal_all();
        });
        event.wait_bounded(2_000_000_000, 2, || panic!("unexpected writer probe"));
        assert!(event.is_signaled());
    });
}

#[test]
fn bounded_mutex_reentry_contention_wake_and_fork_recovery() {
    let lock = BoundedMutex::new(0usize);
    let pid = os::pid().expect("valid os pid");
    let tid = os::tid().expect("valid os tid");
    let other_tid = if tid == u32::MAX { 1 } else { tid + 1 };

    // 1. Acquire succeeds, mutates with DIRTY cleared on return, and same-thread re-entry fails immediately.
    {
        let mut guard = lock
            .lock(model::CONTROL_TIMEOUT_NS)
            .expect("uncontended acquire");
        let expected_word = model::encode_mutex(pid, tid, false, false).unwrap();
        assert_eq!(lock.raw_state(), expected_word);
        assert_eq!(lock.lock(model::CONTROL_TIMEOUT_NS).err(), Some(abi::EBUSY));
        guard.mutate(|value| *value = 42);
        assert_eq!(*guard.read(), 42);
        assert_eq!(lock.raw_state() & (model::DIRTY as u64), 0);
    }
    assert_eq!(lock.raw_state(), 0);

    // 2. Contended by another thread in the same PID: times out with -EBUSY after setting WAITERS.
    let other_word = model::encode_mutex(pid, other_tid, false, false).unwrap();
    lock.raw_set_for_test(other_word);
    let err = unsafe { lock.lock_with(pid, tid, 2_000_000) };
    assert_eq!(err.err(), Some(abi::EBUSY));
    assert_ne!((lock.raw_state() as u32) & model::WAITERS, 0);
    lock.raw_set_for_test(0);

    // 3. Cross-thread futex/ulock wakeup: sleeper wakes promptly when holder releases.
    let shared = Arc::new(BoundedMutex::new(0usize));
    let holder = shared
        .lock(model::CONTROL_TIMEOUT_NS)
        .expect("holder acquire");
    let waiter_lock = Arc::clone(&shared);
    let waiter = thread::spawn(move || {
        let mut guard = waiter_lock
            .lock(model::CONTROL_TIMEOUT_NS)
            .expect("waiter must wake after unlock");
        guard.mutate(|value| *value = 99);
    });
    thread::sleep(Duration::from_millis(5));
    drop(holder);
    waiter.join().expect("waiter join");
    let check = shared.lock(model::CONTROL_TIMEOUT_NS).expect("re-acquire");
    assert_eq!(*check.read(), 99);
    drop(check);

    // 4. Cross-fork recovery: clean foreign PID is recovered cleanly by child PID.
    let parent_pid = if pid == 1 { 2 } else { pid - 1 };
    let child_clean_word = model::encode_mutex(parent_pid, other_tid, false, false).unwrap();
    lock.raw_set_for_test(child_clean_word);
    {
        let guard = unsafe { lock.lock_with(pid, tid, model::CONTROL_TIMEOUT_NS) }
            .expect("clean foreign-PID lock must recover after fork");
        assert_eq!(*guard.read(), 42);
        assert_eq!(
            lock.raw_state(),
            model::encode_mutex(pid, tid, false, false).unwrap()
        );
    }
    assert_eq!(lock.raw_state(), 0);

    // 5. Cross-fork torn state: DIRTY foreign PID latches POISONED_U64 and fails closed forever.
    let child_dirty_word = model::encode_mutex(parent_pid, other_tid, false, true).unwrap();
    lock.raw_set_for_test(child_dirty_word);
    assert_eq!(
        unsafe { lock.lock_with(pid, tid, model::CONTROL_TIMEOUT_NS) }.err(),
        Some(abi::EBUSY)
    );
    assert_eq!(lock.raw_state(), model::POISONED_U64);
    assert_eq!(
        unsafe { lock.lock_with(pid, tid, model::CONTROL_TIMEOUT_NS) }.err(),
        Some(abi::EBUSY)
    );
    lock.raw_set_for_test(0);

    // 6. Clock-less fallback cap is strictly bounded (~3.2 s = 32 x 100 ms), never hours.
    assert!(matches!(
        model::mutex_step(
            other_word,
            pid,
            tid,
            model::FALLBACK_ITERS,
            None,
            model::CONTROL_TIMEOUT_NS
        ),
        model::MutexStep::Fail(abi::EBUSY)
    ));
    assert_eq!(model::FALLBACK_ITERS - model::YIELD_LIMIT, 32);

    // 7. Darwin ulock wait timeout is always bounded in 1..=100_000 us (never 0 = infinite).
    assert_eq!(model::darwin_wait_micros(0), 1);
    assert_eq!(model::darwin_wait_micros(500), 1);
    assert_eq!(model::darwin_wait_micros(1_500_000), 1_500);
    assert_eq!(model::darwin_wait_micros(usize::MAX), 100_000);
}

#[test]
#[allow(unsafe_code)]
fn mark_dirty_persists_across_nested_mutate_until_drop() {
    let lock = BoundedMutex::new(0usize);
    let pid = 4001u32;
    let child_pid = 4002u32;
    let tid = 1u32;

    {
        let mut guard = unsafe { lock.lock_with(pid, tid, model::CONTROL_TIMEOUT_NS) }
            .expect("initial acquire");
        guard.mark_dirty();
        guard.mutate(|v| *v = 7);
        // Inner `mutate` must not clear `DIRTY` while the enclosing transaction is active:
        // a concurrent fork observing a foreign PID must fail closed and poison the mutex.
        assert_eq!(
            unsafe { lock.lock_with(child_pid, tid, model::CONTROL_TIMEOUT_NS) }.err(),
            Some(abi::EBUSY)
        );
        // Poisoning persists on subsequent child attempts.
        assert_eq!(
            unsafe { lock.lock_with(child_pid, tid, model::CONTROL_TIMEOUT_NS) }.err(),
            Some(abi::EBUSY)
        );
    }

    // Dropping the guard resets the mutex in the parent's address space.
    let guard = unsafe { lock.lock_with(pid, tid, model::CONTROL_TIMEOUT_NS) }
        .expect("reacquire after guard drop");
    assert_eq!(*guard.read(), 7);
}
