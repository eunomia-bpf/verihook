extern crate std;

use super::quiesce::*;
use super::{abi, now, pid as current_pid, sigaction, sys, tid as current_tid, Sys::*};
use crate::engine::sync as model;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::*};
use std::{sync::Mutex, thread};

static SIGNAL_TEST: Mutex<()> = Mutex::new(());

#[test]
fn late_delivery_and_masked_exit() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let mut mask = 0;
    unsafe { super::mask_signals(&mut mask).unwrap() };
    let (sig, old) = install(64).unwrap();
    let me = current_tid().expect("tid") as usize;
    let pid = current_pid().unwrap() as usize;
    let mut round = Round {
        pid,
        me,
        sig,
        deadline: 0,
        used: 1,
        masked: false,
        escaped: false,
    };
    let slot = &SLOTS[0];
    slot.tid_state.store_release(me);
    assert_eq!(round.signal(me, sig), 0);
    assert_eq!(round.release(), Err(abi::EBUSY));
    assert_eq!(slot.tid_state.load_acquire(), me);
    unsafe { super::restore_signals(mask) };
    assert_eq!(slot.tid_state.load_acquire(), me | LEAVING);

    // Even a completed acknowledgement cannot retire a masked signal frame.
    unsafe { super::mask_signals(&mut mask).unwrap() };
    assert_eq!(round.release(), Err(abi::EBUSY));
    unsafe { super::restore_signals(mask) };
    round.release().unwrap();
    sigaction(sig, Some(&old)).unwrap();
}

#[test]
fn finish_keeps_host_handler_installed_during_window() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = install(64).unwrap();
    let host = [super::park_handler_addr() + 4, 0, 0, usize::MAX];
    sigaction(sig, Some(&host)).unwrap();
    let mut round = Round {
        pid: 0,
        me: 0,
        sig,
        deadline: 0,
        used: 0,
        masked: false,
        escaped: false,
    };
    assert_eq!(round.finish(old, Ok(0), false), Ok(0));
    assert_eq!(sigaction(sig, None).unwrap()[0], host[0]);
    sigaction(sig, Some(&old)).unwrap();
}

#[test]
fn publish_during_thread_churn() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let old = sigaction(64, None).unwrap();

    let stop = AtomicBool::new(false);
    let ticks = AtomicUsize::new(0);
    let births = AtomicUsize::new(0);
    thread::scope(|scope| {
        scope.spawn(|| {
            while !stop.load(Acquire) {
                ticks.fetch_add(1, SeqCst);
            }
        });
        scope.spawn(|| {
            while !stop.load(Acquire) {
                thread::scope(|inner| {
                    inner.spawn(|| {
                        births.fetch_add(1, SeqCst);
                        thread::sleep(std::time::Duration::from_micros(300));
                    });
                });
                thread::yield_now();
            }
        });
        while ticks.load(SeqCst) == 0 || births.load(SeqCst) < 2 {
            thread::yield_now();
        }
        let mut commits = 0;
        let mut failure = None;
        for _ in 0..128 {
            let mut moved = false;
            let result = unsafe {
                crate::with_signal_guard(true, || {
                    with_quiesced_threads(0, 1, || {
                        let snapshot = || (ticks.load(SeqCst), births.load(SeqCst));
                        let before = snapshot();
                        super::yield_now();
                        moved = snapshot() != before;
                        Ok(0)
                    })
                })
            };
            match result {
                Ok(0) if !moved => commits += 1,
                Err(abi::EBUSY) => (),
                other => {
                    failure = Some(other);
                    break;
                }
            }
        }
        stop.store(true, Release);
        assert_eq!(failure, None);
        assert!(commits > 0);
        assert!(births.load(SeqCst) > 2);
    });
    assert_eq!(sigaction(64, None).unwrap(), old);
}

#[test]
fn failed_restoration_poison_preserves_publication() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let mut round = Round {
        pid: 0,
        me: 0,
        sig: 0,
        deadline: 0,
        used: 0,
        masked: false,
        escaped: false,
    };
    let pid_word = model::encode_owner(current_pid().unwrap(), false, false).unwrap();
    QUIESCE_LOCK.raw_store(pid_word);
    assert_eq!(round.finish([0; 4], Err(abi::EBUSY), false), Err(abi::EIO));
    assert_eq!(round.finish([0; 4], Ok(0), false), Ok(abi::EIO));
    assert_eq!(
        round.finish([0; 4], Ok(abi::EACCES), false),
        Ok(abi::EACCES)
    );
    assert_eq!(with_quiesced_threads(0, 1, || Ok(0)), Err(abi::EBUSY));
    QUIESCE_LOCK.raw_store(0);
}

#[test]
fn masked_signal_falls_back_to_lower_rt_signal() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (ready_tx, ready_rx) = std::sync::mpsc::channel();
    let (stop_tx, stop_rx) = std::sync::mpsc::channel();
    let handle = thread::spawn(move || {
        let bit = 1u64 << (64 - 1);
        let mut old = 0u64;
        let args = abi::signal_args(
            abi::SIG_BLOCK,
            &bit as *const u64 as usize,
            &mut old as *mut u64 as usize,
        );
        assert_eq!(unsafe { sys(Mask, args) }, 0);
        ready_tx.send(()).unwrap();
        let _ = stop_rx.recv();
        unsafe { super::restore_signals(old) };
    });
    ready_rx.recv().unwrap();
    let res = unsafe { crate::with_signal_guard(true, || with_quiesced_threads(0, 1, || Ok(7))) };
    let _ = stop_tx.send(());
    handle.join().unwrap();
    assert_eq!(res, Ok(7));
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
}

#[test]
fn release_is_idempotent_on_retired_slots_and_transient_mask_retries() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let pid = current_pid().unwrap() as usize;
    let me = current_tid().expect("tid") as usize;
    let mut round = Round {
        pid,
        me,
        sig: 64,
        deadline: now().unwrap().saturating_add(90_000_000),
        used: 2,
        masked: false,
        escaped: false,
    };
    SLOTS[0].tid_state.store_relaxed(0);
    SLOTS[1].tid_state.store_relaxed(0);
    let t0 = now().unwrap();
    assert_eq!(round.release(), Ok(()));
    assert!(now().unwrap().saturating_sub(t0) < 50_000_000);
    assert_eq!(round.used, 0);

    let (ready_tx, ready_rx) = std::sync::mpsc::channel();
    let (stop_tx, stop_rx) = std::sync::mpsc::channel();
    let worker = thread::spawn(move || {
        let bit = 1u64 << (37 - 1);
        let mut old = 0u64;
        let args = abi::signal_args(
            abi::SIG_BLOCK,
            &bit as *const u64 as usize,
            &mut old as *mut u64 as usize,
        );
        assert_eq!(unsafe { sys(Mask, args) }, 0);
        WAKE.reset();
        ready_tx.send(()).unwrap();
        let wait_until_ns = now().unwrap().saturating_add(50_000_000);
        while !WAKE.is_signaled() && now().unwrap() < wait_until_ns {
            thread::yield_now();
        }
        unsafe { super::restore_signals(old) };
        let _ = stop_rx.recv();
    });
    ready_rx.recv().unwrap();
    let res = unsafe {
        crate::with_signal_guard(true, || {
            let (sig, old) = install(37)?;
            assert_eq!(sig, 37);
            QUIESCE_LOCK.raw_store(model::encode_owner(pid as u32, false, false).unwrap());
            let mut r = Round {
                pid,
                me,
                sig,
                deadline: now()?.saturating_add(90_000_000),
                used: 0,
                masked: false,
                escaped: false,
            };
            let mut commit = Some(|| Ok(9));
            let out = r.settle(0, 1, &mut commit);
            r.finish(old, out, false)
        })
    };
    let _ = stop_tx.send(());
    worker.join().unwrap();
    assert_eq!(res, Ok(9));
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
}

#[test]
fn quiesce_lock_recovers_stale_parent_pid_after_fork() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let my_pid = current_pid().unwrap();
    let stale_pid = if my_pid == 1 { 2 } else { my_pid - 1 };
    QUIESCE_LOCK.raw_store(model::encode_owner(stale_pid, false, false).unwrap());
    WAKE.reset();
    SLOTS[0].tid_state.store_release(999_999);
    SLOTS[0].saved_pc.store_release(0xdead_beef);

    let result =
        unsafe { crate::with_signal_guard(true, || with_quiesced_threads(0, 1, || Ok(42))) };
    assert_eq!(result, Ok(42));
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
    assert_eq!(SLOTS[0].tid_state.load_acquire(), 0);
}

#[test]
fn park_escapes_bounded_without_wake() {
    let _g = SIGNAL_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let event = crate::sync::BoundedEvent::new();
    // Hard cap bounds wait even if writer stays alive without WAKE.
    let start = now().expect("monotonic clock");
    event.wait_bounded(model::PARK_SLICE_NS, 4, || true);
    let elapsed = now().expect("monotonic clock").wrapping_sub(start);
    assert!(elapsed >= 15_000_000, "elapsed={elapsed}");
    assert!(elapsed < 250_000_000, "elapsed={elapsed}");
    // Dead writer escapes immediately without waiting for max_waits.
    let start_dead = now().expect("monotonic clock");
    event.wait_bounded(model::PARK_SLICE_NS, model::PARK_MAX_WAITS, || false);
    assert!(now().expect("monotonic clock").wrapping_sub(start_dead) < 50_000_000);
    // Verify on_park immediately sets LEAVING when WAKE is signaled and never stalls.
    let me = current_tid().expect("tid") as usize;
    let pid = current_pid().expect("pid") as usize;
    SLOTS[0].tid_state.store_release(me);
    SLOTS[0].saved_pc.store_release(0);
    WAKE.signal_all();
    on_park(me, 0x1234);
    assert_eq!(SLOTS[0].tid_state.load_acquire(), me | LEAVING);
    assert_eq!(SLOTS[0].saved_pc.load_acquire(), 0x1234);
    // Verify invite() rejects a slot that already escaped with LEAVING.
    let mut round = Round {
        pid,
        me: me + 1,
        sig: 64,
        deadline: now().expect("clock").saturating_add(100_000_000),
        used: 1,
        masked: false,
        escaped: false,
    };
    assert_eq!(round.invite(me), Err(abi::EBUSY));
    SLOTS[0].tid_state.store_release(0);
    SLOTS[0].saved_pc.store_release(0);
}

#[test]
#[allow(unsafe_code)]
fn sigstop_during_commit_keeps_sibling_parked() {
    extern "C" {
        fn write(fd: i32, buf: *const u8, len: usize) -> isize;
    }
    use std::os::fd::AsRawFd;
    use std::process::{Command, Stdio};

    let _g = SIGNAL_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let stop = AtomicBool::new(false);
    let ticks = AtomicUsize::new(0);
    let pid = current_pid().expect("pid") as usize;
    let me = current_tid().expect("tid") as usize;
    // Pre-spawn the SIGCONT helper so commit() performs zero allocations or forks
    // while sibling threads are parked inside the RT signal handler.
    let mut helper = Command::new("/bin/sh")
        .arg("-c")
        .arg(std::format!("read _ && sleep 3 && kill -CONT {pid}"))
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn SIGCONT helper");
    let stdin = helper.stdin.take().expect("helper stdin");
    let trigger_fd = stdin.as_raw_fd();
    let mut moved = false;
    let mut entered = false;
    thread::scope(|scope| {
        scope.spawn(|| {
            while !stop.load(Acquire) {
                ticks.fetch_add(1, SeqCst);
            }
        });
        while ticks.load(SeqCst) == 0 {
            thread::yield_now();
        }
        let mut result = Err(abi::EBUSY);
        for _ in 0..32 {
            result = unsafe {
                crate::with_signal_guard(true, || {
                    with_quiesced_threads(0, 1, || {
                        entered = true;
                        let nl = b"\n";
                        assert_eq!(write(trigger_fd, nl.as_ptr(), 1), 1);
                        // Stop the entire process for 3 s (> old 2 s PARK_TIMEOUT_NS).
                        assert_eq!(super::tgkill(pid, me, 19), 0);
                        let before = ticks.load(SeqCst);
                        thread::sleep(std::time::Duration::from_millis(20));
                        let after = ticks.load(SeqCst);
                        moved = before != after;
                        Ok(0)
                    })
                })
            };
            if entered || result != Err(abi::EBUSY) {
                break;
            }
            thread::sleep(std::time::Duration::from_millis(10));
        }
        stop.store(true, Release);
        drop(stdin);
        let _ = helper.wait();
        assert!(entered, "commit() never ran: result={result:?}");
        assert_eq!(result, Ok(0));
        assert!(
            !moved,
            "sibling escaped park() during SIGSTOP inside commit()"
        );
    });
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
}
