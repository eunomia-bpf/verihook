extern crate std;

use super::quiesce::*;
use super::{abi, now, pid as current_pid, sigaction, sys, tid as current_tid, Sys::*};
use crate::engine::{lifecycle, sync as model};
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
        used: 2,
        masked: false,
        escaped: false,
    };
    let slot = &SLOTS[0];
    slot.tid_state.store_release(me);
    // A dead task behind a stalled send can still be retired at the deadline.
    SLOTS[1].tid_state.store_release(LEAVING - 1);
    assert_eq!(round.signal(me, sig), 0);
    assert_eq!(round.release(), Err(abi::EBUSY));
    assert_eq!(slot.tid_state.load_acquire(), me);
    assert_eq!(SLOTS[1].tid_state.load_acquire(), 0);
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
fn failed_restoration_preserves_publication() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = install(64).unwrap();
    let mut round = Round {
        pid: current_pid().unwrap() as usize,
        me: 0,
        // Force the immediate sigaction to fail, leaving the borrowed signal pending.
        sig: 65,
        deadline: 0,
        used: 0,
        masked: false,
        escaped: false,
    };
    let pid_word = model::encode_owner(current_pid().unwrap(), false, false).unwrap();
    QUIESCE_LOCK.raw_store(pid_word);
    let draining = model::encode_owner(round.pid as u32, false, true).unwrap();
    for escaped in [false, true] {
        round.escaped = escaped;
        assert_eq!(round.finish(old, Err(abi::EBUSY), false), Err(abi::EIO));
        assert_eq!(round.finish(old, Ok(0), false), Ok(abi::EIO));
        assert_eq!(round.finish(old, Ok(abi::EACCES), false), Ok(abi::EACCES));
        assert_eq!(QUIESCE_LOCK.raw_load(), draining);
    }
    assert_eq!(sigaction(sig, None).unwrap()[0], super::park_handler_addr());
    assert_eq!(quiesce(2), Ok(2));
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
    assert_eq!(sigaction(sig, None).unwrap(), old);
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
    WRITER_PID.store_release(stale_pid as usize);
    WRITER_TID.store_release(999_999);
    WAKE.reset();
    SLOTS[0].tid_state.store_release(999_999);
    SLOTS[0].saved_pc.store_release(0xdead_beef);

    recover_if_pending().unwrap();
    assert_eq!(WRITER_TID.load_acquire(), 0);
    assert_eq!(WRITER_PID.load_acquire(), 0);
    let result = quiesce(42);
    assert_eq!(result, Ok(42));
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
    assert_eq!(SLOTS[0].tid_state.load_acquire(), 0);
}

#[test]
fn first_slice_wake_skips_writer_probe() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let event = crate::sync::BoundedEvent::new();
    let path = std::format!("/proc/{}/stat", current_tid().unwrap());
    thread::scope(|scope| {
        scope.spawn(|| {
            // Wait for the caller to sleep in the futex before signaling it.
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(1);
            while crate::engine::maps::parse_stat_state(&std::fs::read(&path).unwrap())
                != Some(b'S')
            {
                assert!(std::time::Instant::now() < deadline);
                thread::yield_now();
            }
            event.signal_all();
        });
        event.wait_bounded(2_000_000_000, 2, |_| panic!("unexpected writer probe"));
        assert!(event.is_signaled());
    });
}

#[test]
fn park_escapes_bounded_without_wake() {
    let _g = SIGNAL_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let event = crate::sync::BoundedEvent::new();
    // Hard cap bounds wait even if writer stays alive without WAKE.
    let start = now().expect("monotonic clock");
    event.wait_bounded(model::PARK_SLICE_NS, 4, |_| true);
    let elapsed = now().expect("monotonic clock").wrapping_sub(start);
    assert!(elapsed >= 15_000_000, "elapsed={elapsed}");
    assert!(elapsed < 250_000_000, "elapsed={elapsed}");
    event.signal_all();
    let mut checks = 0;
    event.wait_bounded(model::PARK_SLICE_NS, 4, |_| {
        checks += 1;
        true
    });
    assert_eq!(checks, 0);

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
fn writer_liveness_tracks_thread_exit() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let pid = current_pid().unwrap() as usize;
    WRITER_PID.store_release(0);
    WRITER_TID.store_release(0);
    assert!(!writer_alive_at(1));
    WRITER_PID.store_release(pid);
    assert!(!writer_alive_at(1));
    WRITER_TID.store_release(current_tid().unwrap() as usize);
    assert!(writer_alive_at(1));

    let exited = thread::spawn(|| current_tid().unwrap() as usize)
        .join()
        .unwrap();
    WRITER_TID.store_release(exited);
    // join can return just before the kernel removes the task.
    let deadline = now().unwrap() + 1_000_000_000;
    while super::tgkill(pid, exited, 0) != abi::ESRCH {
        assert!(now().unwrap() < deadline);
        thread::yield_now();
    }
    assert!(!writer_alive_at(1));
    let mut checks = 0;
    crate::sync::BoundedEvent::new().wait_bounded(model::PARK_SLICE_NS, 4, |waits| {
        checks += 1;
        writer_alive_at(waits)
    });
    assert_eq!(checks, 1);
    WRITER_TID.store_release(0);
    WRITER_PID.store_release(0);
}

fn spawn_isolated(test: &str, key: &str, value: &str) -> std::process::Child {
    // Command::spawn uses posix_spawn/vfork (shared VM + masked signals until execve);
    // serialize it against in-process quiesce tests.
    let _guard = SIGNAL_TEST.lock().unwrap();
    std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", test, "--nocapture", "--test-threads=1"])
        .env(key, value)
        .spawn()
        .unwrap()
}

// A single park_all snapshot needs a stable task list, and SYS_exit must
// never terminate the parent test runner's leader.
fn run_isolated(test: &str) -> bool {
    const CHILD: &str = "VERIHOOK_QUIESCE_CHILD";
    if std::env::var(CHILD).as_deref() == Ok(test) {
        return false;
    }
    let mut child = spawn_isolated(test, CHILD, test);
    let deadline = now().unwrap() + 5_000_000_000;
    while now().unwrap() < deadline {
        if let Some(status) = child.try_wait().unwrap() {
            assert!(status.success(), "{test}: {status}");
            return true;
        }
        thread::sleep(std::time::Duration::from_millis(5));
    }
    let _ = child.kill();
    child.wait().unwrap();
    panic!("{test} timed out");
}

#[test]
fn zombie_leader_releases_sibling() {
    if run_isolated("os::quiesce_tests::zombie_leader_releases_sibling") {
        return;
    }

    extern "C" fn exit_leader(_: i32, _: *mut u8, _: *mut u8) {
        let pid = current_pid().unwrap() as usize;
        WRITER_PID.store_release(pid);
        WRITER_TID.store_release(pid);
        // SYS_exit terminates only this thread, unlike exit_group.
        unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("syscall", in("rax") 60usize, in("rdi") 0usize, options(noreturn));
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("svc 0", in("x8") 93usize, in("x0") 0usize, options(noreturn));
        }
    }

    let pid = current_pid().unwrap() as usize;
    let sibling = move || {
        // A panic on the last thread must also fail the subprocess.
        let result = std::panic::catch_unwind(|| {
            let path = std::format!("/proc/{pid}/stat");
            let deadline = now().unwrap() + 1_000_000_000;
            let zombie = || {
                let stat = std::fs::read_to_string(&path).unwrap();
                stat.rsplit_once(')').unwrap().1.starts_with(" Z ")
            };
            while !zombie() {
                assert!(now().unwrap() < deadline);
                thread::yield_now();
            }
            assert_eq!(WRITER_PID.load_acquire(), pid);
            assert_eq!(WRITER_TID.load_acquire(), pid);
            assert_eq!(super::tgkill(pid, pid, 0), 0);
            assert!(writer_alive_at(1));
            assert!(!writer_alive_at(model::LEADER_PROBE_STRIDE));
            let mut probed = 0;
            crate::sync::BoundedEvent::new().wait_bounded(
                model::PARK_SLICE_NS,
                model::PARK_MAX_WAITS,
                |waits| {
                    probed = waits;
                    writer_alive_at(waits)
                },
            );
            assert_eq!(probed, model::LEADER_PROBE_STRIDE);
        });
        std::process::exit(i32::from(result.is_err()));
    };
    if current_tid().unwrap() as usize == pid {
        thread::spawn(sibling);
        exit_leader(0, core::ptr::null_mut(), core::ptr::null_mut());
    } else {
        // With a libtest worker, run SYS_exit on the waiting leader.
        const SIGUSR1: usize = 10;
        let [_, flags, restorer, mask] = super::park_sigaction();
        let action = [exit_leader as *const () as usize, flags, restorer, mask];
        sigaction(SIGUSR1, Some(&action)).unwrap();
        assert_eq!(super::tgkill(pid, pid, SIGUSR1), 0);
        sibling();
    }
}

#[test]
fn leaving_before_and_during_commit() {
    if run_isolated("os::quiesce_tests::leaving_before_and_during_commit") {
        return;
    }
    let pid = current_pid().unwrap();
    let me = current_tid().unwrap() as usize;
    thread::scope(|scope| {
        let (ready, tid) = std::sync::mpsc::channel();
        let (stop, wait) = std::sync::mpsc::channel::<()>();
        scope.spawn(move || {
            ready.send(current_tid().unwrap() as usize).unwrap();
            let _ = wait.recv();
        });
        let sibling = tid.recv().unwrap();
        let wake_sibling = || {
            WAKE.signal_all();
            crate::sync::wait_until(now()? + 100_000_000, model::POLL_MAX_ITERS, || {
                Ok(SLOTS
                    .iter()
                    .any(|slot| slot.tid_state.load_acquire() == sibling | LEAVING))
            })
        };
        let begin = || {
            QUIESCE_LOCK.acquire(pid).unwrap();
            let (sig, old) = install(64).unwrap();
            let round = Round {
                pid: pid as usize,
                me,
                sig,
                deadline: now().unwrap() + 90_000_000,
                used: 0,
                masked: false,
                escaped: false,
            };
            (round, old)
        };
        let (mut round, old) = begin();
        let mut commit = Some(|| Ok(0));
        let result = unsafe {
            crate::with_signal_guard(true, || {
                WRITER_PID.store_release(round.pid);
                WRITER_TID.store_release(me);
                WAKE.reset();
                assert_eq!(round.park_all(0, 1), Ok(true));
                wake_sibling().unwrap();
                round.commit_if_parked(&mut commit)
            })
        };
        assert_eq!(result, Err(abi::EBUSY));
        assert!(commit.is_some());
        assert_eq!(round.finish(old, result, false), Err(abi::EBUSY));

        for (outcome, expected) in [
            (Ok(0), Ok(abi::EIO)),
            (Ok(abi::EACCES), Ok(abi::EACCES)),
            (Err(abi::EACCES), Err(abi::EIO)),
        ] {
            let (mut round, old) = begin();
            let mut commit = Some(|| {
                wake_sibling()?;
                outcome
            });
            let (result, used, status) = unsafe {
                crate::with_signal_guard(true, || {
                    let result = round.settle(0, 1, &mut commit);
                    Ok((result, round.used, round.finish(old, result, false)))
                })
            }
            .unwrap();
            assert!(used >= 1);
            assert_eq!(result, outcome);
            assert!(round.escaped);
            assert_eq!(status, expected);
            assert_eq!(
                lifecycle::published(status.is_ok(), matches!(status, Ok(0))),
                outcome.is_ok().then_some(lifecycle::State::Disabled)
            );
            assert_eq!(QUIESCE_LOCK.raw_load(), 0);
            assert_eq!(PENDING_SIG.load_acquire(), 0);
            assert_eq!(PENDING_USED.load_acquire(), 0);
            assert_eq!(WRITER_PID.load_acquire(), 0);
            assert_eq!(WRITER_TID.load_acquire(), 0);
            assert_eq!(sigaction(round.sig, None), Ok(old));
        }
        drop(stop);
    });
}

#[test]
fn sigstop_during_commit_keeps_sibling_parked() {
    use std::time::{Duration, Instant};

    const CHILD: &str = "VERIHOOK_SIGSTOP_CHILD";
    if std::env::var(CHILD).as_deref() != Ok("1") {
        let mut child = spawn_isolated(
            "os::quiesce_tests::sigstop_during_commit_keeps_sibling_parked",
            CHILD,
            "1",
        );
        let path = std::format!("/proc/{}/status", child.id());
        let deadline = Instant::now() + Duration::from_secs(15);
        while Instant::now() < deadline {
            if let Some(status) = child.try_wait().unwrap() {
                panic!("child exited before SIGSTOP: {status}");
            }
            if std::fs::read_to_string(&path)
                .is_ok_and(|s| s.lines().any(|line| line.starts_with("State:\tT")))
            {
                thread::sleep(Duration::from_secs(3));
                assert_eq!(
                    super::tgkill(child.id() as usize, child.id() as usize, 18),
                    0
                );
                let deadline = Instant::now() + Duration::from_secs(10);
                while Instant::now() < deadline {
                    if let Some(status) = child.try_wait().unwrap() {
                        assert!(status.success(), "child failed after SIGCONT: {status}");
                        return;
                    }
                    thread::sleep(Duration::from_millis(10));
                }
                let _ = child.kill();
                let _ = child.wait();
                panic!("child never exited after SIGCONT");
            }
            thread::sleep(Duration::from_millis(10));
        }
        let _ = child.kill();
        child.wait().unwrap();
        panic!("child never stopped");
    }

    const SIGUSR1: usize = 10;
    static STOP: AtomicBool = AtomicBool::new(false);
    static TICKS: AtomicUsize = AtomicUsize::new(0);
    extern "C" fn tick(_: i32, _: *mut u8, _: *mut u8) {
        while !STOP.load(Acquire) {
            TICKS.fetch_add(1, SeqCst);
        }
    }
    let pid = current_pid().unwrap() as usize;
    let me = current_tid().unwrap() as usize;
    let (mut entered, mut moved) = (false, false);
    let (mut t0, mut t1) = (0, 0);
    let result = thread::scope(|scope| {
        let old = if me == pid {
            scope.spawn(|| tick(0, core::ptr::null_mut(), core::ptr::null_mut()));
            None
        } else {
            // libtest can keep its main thread waiting even with one worker.
            // Run the ticker there with RT signals unmasked to avoid a third thread.
            let [_, flags, restorer, _] = super::park_sigaction();
            let action = [tick as *const () as usize, flags, restorer, 0];
            let old = sigaction(SIGUSR1, Some(&action)).unwrap();
            assert_eq!(super::tgkill(pid, pid, SIGUSR1), 0);
            Some(old)
        };
        let result = unsafe {
            crate::with_signal_guard(true, || {
                crate::sync::wait_until(now()? + 1_000_000_000, model::POLL_MAX_ITERS, || {
                    Ok(TICKS.load(SeqCst) != 0)
                })?;
                for _ in 0..32 {
                    let result = with_quiesced_threads(0, 1, || {
                        entered = true;
                        t0 = now()?;
                        if super::tgkill(pid, me, 19) != 0 {
                            return Err(abi::EIO);
                        }
                        t1 = now()?;
                        let before = TICKS.load(SeqCst);
                        thread::sleep(Duration::from_millis(20));
                        moved = TICKS.load(SeqCst) != before;
                        Ok(0)
                    });
                    if entered || result != Err(abi::EBUSY) {
                        return result;
                    }
                }
                Err(abi::EBUSY)
            })
        };
        STOP.store(true, Release);
        if let Some(old) = old {
            sigaction(SIGUSR1, Some(&old)).unwrap();
        }
        result
    });
    assert!(entered, "commit never ran: {result:?}");
    assert_eq!(result, Ok(0));
    assert!(!moved);
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
    let elapsed = t1.wrapping_sub(t0);
    assert!(elapsed >= 2_500_000_000, "stopped for {elapsed} ns");
}

fn quiesce(value: i32) -> super::Result<i32> {
    unsafe { crate::with_signal_guard(true, || with_quiesced_threads(0, 1, || Ok(value))) }
}

#[test]
fn transient_vfork_stall_recovers_after_clearing() {
    vfork_stall(false);
}

#[test]
fn previously_parked_sibling_recovers_under_signal_guard() {
    vfork_stall(true);
}

fn vfork_stall(recover_on_sibling: bool) {
    use std::io::{Read, Write};
    use std::os::{fd::AsRawFd, unix::net::UnixStream};
    use std::time::Duration;

    extern "C" {
        fn clone(
            entry: extern "C" fn(*mut u8) -> i32,
            stack: *mut u8,
            flags: i32,
            arg: *mut u8,
            ...
        ) -> i32;
        fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
        fn read(fd: i32, buf: *mut u8, len: usize) -> isize;
        fn write(fd: i32, buf: *const u8, len: usize) -> isize;
    }
    extern "C" fn stall(arg: *mut u8) -> i32 {
        let fd = arg.addr() as i32;
        let mut byte = 1;
        unsafe { i32::from(write(fd, &byte, 1) != 1 || read(fd, &mut byte, 1) != 1) }
    }

    let _guard = SIGNAL_TEST.lock().unwrap();
    let pid = current_pid().unwrap();
    let draining = model::encode_owner(pid, false, true).unwrap();
    let (mut control, mut child) = UnixStream::pair().unwrap();
    // A transiently exiting test thread can mask 64 and make quiesce(1) fall back
    // to a lower free RT signal, so record every candidate baseline and verify the
    // signal that quiesce(1) actually left pending.
    let olds: [super::SigAction; 28] = core::array::from_fn(|i| sigaction(37 + i, None).unwrap());
    let recover = move || {
        let sig = PENDING_SIG.load_acquire();
        assert!((37..=64).contains(&sig));
        assert_eq!(quiesce(2), Ok(2));
        assert_eq!(QUIESCE_LOCK.raw_load(), 0);
        assert_eq!(PENDING_SIG.load_acquire(), 0);
        assert_eq!(sigaction(sig, None).unwrap(), olds[sig - 37]);
    };
    for stream in [&control, &child] {
        stream
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
    }
    let sibling = thread::spawn(move || {
        // CLONE_VFORK suspends this sibling until the child exits. Give the
        // child a separate stack and use a handshake instead of timed sleeps.
        const CLONE_VFORK: i32 = 0x4000;
        const SIGCHLD: i32 = 17;
        let mut stack = [0u128; 4096];
        let top = stack.as_mut_ptr_range().end.cast();
        let pid = unsafe {
            clone(
                stall,
                top,
                CLONE_VFORK | SIGCHLD,
                core::ptr::without_provenance_mut(child.as_raw_fd() as usize),
            )
        };
        assert!(pid > 0);
        let mut status = 0;
        assert_eq!(unsafe { waitpid(pid, &mut status, 0) }, pid);
        assert_eq!(status, 0);
        let me = current_tid().unwrap() as usize;
        assert!(SLOTS
            .iter()
            .any(|s| s.tid_state.load_acquire() == me | LEAVING));
        if recover_on_sibling {
            recover();
        } else {
            child.write_all(&[1]).unwrap();
            child.read_exact(&mut [0]).unwrap();
        }
    });
    control.read_exact(&mut [0]).unwrap();
    assert_eq!(quiesce(1), Err(abi::EIO));
    assert_eq!(QUIESCE_LOCK.raw_load(), draining);
    assert_eq!(quiesce(9), Err(abi::EBUSY));
    assert_eq!(QUIESCE_LOCK.raw_load(), draining);
    let sig = PENDING_SIG.load_acquire();
    assert!((37..=64).contains(&sig));
    assert_eq!(sigaction(sig, None).unwrap()[0], super::park_handler_addr());
    control.write_all(&[1]).unwrap();
    if !recover_on_sibling {
        control.read_exact(&mut [0]).unwrap();
        recover();
        control.write_all(&[1]).unwrap();
    }
    sibling.join().unwrap();
}

fn pending_live_slot() -> (usize, super::SigAction) {
    let pid = current_pid().unwrap();
    let (sig, old) = install(64).unwrap();
    let me = current_tid().unwrap() as usize;
    // An unacknowledged live TID would block same-process recovery.
    SLOTS[0].tid_state.store_release(me);
    let mut round = Round {
        pid: pid as usize,
        me,
        sig,
        deadline: 0,
        used: 1,
        masked: false,
        escaped: false,
    };
    assert_eq!(round.finish(old, Err(abi::EBUSY), false), Err(abi::EIO));
    assert_eq!(sigaction(sig, None).unwrap()[0], super::park_handler_addr());
    assert_eq!(
        QUIESCE_LOCK.raw_load(),
        crate::engine::sync::encode_owner(pid, false, true).unwrap()
    );
    (sig, old)
}

#[test]
fn reused_tid_retires_pending_slot() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = pending_live_slot();
    assert_eq!(quiesce(2), Err(abi::EBUSY));
    // Same live TID, different incarnation, no LEAVING acknowledgement.
    SLOTS[0].start_time.store_release(usize::MAX);
    assert_eq!(quiesce(2), Ok(2));
    assert_eq!(QUIESCE_LOCK.raw_load(), 0);
    assert_eq!(SLOTS[0].tid_state.load_acquire(), 0);
    assert_eq!(SLOTS[0].start_time.load_acquire(), 0);
    assert_eq!(sigaction(sig, None).unwrap(), old);
}

#[test]
fn fork_recovers_draining_quiesce_lock() {
    unsafe extern "C" {
        fn fork() -> i32;
        fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
        fn _exit(status: i32) -> !;
    }
    // Force the guarded live path with a non-atomic prologue.
    #[unsafe(naked)]
    unsafe extern "C" fn target() {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!("nop", "nop", "nop", "nop", "nop", "ret");
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!("add x0, x0, #1", "ret");
    }

    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = pending_live_slot();
    SLOTS[1023].saved_pc.store_release(42);
    SLOTS[1023].start_time.store_release(17);
    let child = unsafe { fork() };
    if child == 0 {
        let opts = crate::Options {
            entry: None,
            leave: None,
            replace: None,
            user: core::ptr::null_mut(),
            flags: crate::IH_LIVE,
        };
        let mut site = core::ptr::null_mut();
        let rc = unsafe { crate::ih_attach(target as *mut _, &opts, &mut site) };
        let clean = rc == 0
            && !site.is_null()
            && QUIESCE_LOCK.raw_load() == 0
            && SLOTS[0].tid_state.load_acquire() == 0
            && SLOTS[1023].saved_pc.load_acquire() == 0
            && SLOTS[1023].start_time.load_acquire() == 0
            && sigaction(sig, None) == Ok(old);
        unsafe { _exit(i32::from(!clean)) }
    }
    SLOTS[1023].saved_pc.store_release(0);
    SLOTS[1023].start_time.store_release(0);
    SLOTS[0]
        .tid_state
        .store_release(current_tid().unwrap() as usize | LEAVING);
    recover_if_pending().unwrap();
    assert!(child > 0);
    let mut status = 0;
    assert_eq!(unsafe { waitpid(child, &mut status, 0) }, child);
    assert_eq!(status, 0);
}
