extern crate std;

use super::*;
use super::{abi, now, pid as current_pid, sigaction, sys, tid as current_tid, Sys::*};
use crate::quiesce;
use crate::{lifecycle, sync};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::*};
use std::{sync::Mutex, thread};

fn with_signal_guard<T>(body: impl FnOnce() -> Result<T>) -> Result<T> {
    let old = super::mask_signals()?;
    let result = body();
    super::restore_signals(old)?;
    result
}

fn wait_until(end: usize, cap: usize, check: impl Fn() -> Result<bool>) -> Result<()> {
    for iter in 0..cap {
        if check()? {
            return Ok(());
        }
        ensure!(
            sync::poll_should_continue(iter, cap, now()?, end),
            abi::EBUSY
        );
        super::yield_now();
    }
    Err(abi::EBUSY)
}

static SIGNAL_TEST: Mutex<()> = Mutex::new(());

#[test]
fn wait_until_accepts_closures() {
    assert_eq!(
        crate::sync::wait_until_ops(&mut || Ok::<bool, i32>(true), usize::MAX, 1),
        Ok(())
    );
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn late_delivery_and_masked_exit() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let mask = super::mask_signals().unwrap();
    let (sig, old) = install(&mut Linux, 64).unwrap();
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
    slot[Field::TidState as usize].store_release(me);
    // A dead task behind a stalled send can still be retired at the deadline.
    SLOTS[1][Field::TidState as usize].store_release(LEAVING - 1);
    assert_eq!(tgkill(pid, me, sig), 0);
    assert_eq!(round.release(&mut Linux), Err(abi::EBUSY));
    assert_eq!(slot[Field::TidState as usize].load_acquire(), me);
    assert_eq!(SLOTS[1][Field::TidState as usize].load_acquire(), 0);
    super::restore_signals(mask).unwrap();
    assert_eq!(slot[Field::TidState as usize].load_acquire(), me | LEAVING);

    // Even a completed acknowledgement cannot retire a masked signal frame.
    let mask = super::mask_signals().unwrap();
    assert_eq!(round.release(&mut Linux), Err(abi::EBUSY));
    super::restore_signals(mask).unwrap();
    round.release(&mut Linux).unwrap();
    sigaction(sig, Some(&old)).unwrap();
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn finish_keeps_host_handler_installed_during_window() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = install(&mut Linux, 64).unwrap();
    let host = [super::park_sigaction()[0] + 4, 0, 0, usize::MAX];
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
    assert_eq!(round.finish(&mut Linux, old, Ok(0), false), Ok(0));
    assert_eq!(sigaction(sig, None).unwrap()[0], host[0]);
    sigaction(sig, Some(&old)).unwrap();
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn publish_during_thread_churn() {
    use std::time::{Duration, Instant};
    let _guard = SIGNAL_TEST.lock().unwrap();
    let old = sigaction(64, None).unwrap();

    let stop = AtomicBool::new(false);
    let ticks = AtomicUsize::new(0);
    let births = AtomicUsize::new(0);
    thread::scope(|scope| {
        scope.spawn(|| {
            let deadline = Instant::now() + Duration::from_secs(30);
            while !stop.load(Acquire) {
                assert!(Instant::now() < deadline, "worker timed out");
                ticks.fetch_add(1, SeqCst);
            }
        });
        scope.spawn(|| {
            let deadline = Instant::now() + Duration::from_secs(30);
            while !stop.load(Acquire) {
                assert!(Instant::now() < deadline, "worker timed out");
                thread::scope(|inner| {
                    inner.spawn(|| {
                        births.fetch_add(1, SeqCst);
                        thread::sleep(std::time::Duration::from_micros(300));
                    });
                });
                thread::yield_now();
            }
        });
        let deadline = Instant::now() + Duration::from_secs(10);
        while ticks.load(SeqCst) == 0 || births.load(SeqCst) < 2 {
            assert!(Instant::now() < deadline, "thread startup timed out");
            thread::yield_now();
        }
        let mut commits = 0;
        let mut failure = None;
        for _ in 0..128 {
            let mut moved = false;
            let result = with_signal_guard(|| {
                with_quiesced_threads(0, 1, || {
                    let snapshot = || (ticks.load(SeqCst), births.load(SeqCst));
                    let before = snapshot();
                    super::yield_now();
                    moved = snapshot() != before;
                    Ok(0)
                })
            });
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
fn mask_restore_error_preserves_publication_and_prior_errors() {
    use crate::{ops::*, patch::Patch};

    // Inject distinct commit and restoration errors to check their priority.
    struct Writer(Result<i32>);

    impl TextOs for Writer {
        fn load_word(&mut self) -> u64 {
            0
        }

        fn mask(&mut self) -> Result<u64> {
            Ok(42)
        }

        fn restore_mask(&mut self, old: u64) -> Result<()> {
            assert_eq!(old, 42);
            Err(abi::EACCES)
        }

        fn commit_text(&mut self, _: &[u8], _: Option<u64>, masked: bool) -> Result<i32> {
            assert!(masked);
            self.0
        }
    }

    for at in [0x2000, 0x2004] {
        let mut plan = lifecycle::plan(at, crate::IH_LIVE, false, false).unwrap();
        plan.quiescent_live = true;
        let site = prepare_ops(
            (at, 0x3000, 4096),
            (0, false),
            (0, 0),
            0,
            plan,
            ((), ()),
            ((), ()),
        );
        let patch = Patch {
            at,
            len: 5,
            saved: [0; 32],
            word: 0,
            pac: false,
        };
        for (rc, expected) in [
            (Ok(0), Ok(abi::EACCES)),
            (Ok(abi::EIO), Ok(abi::EIO)),
            (Err(abi::EBUSY), Err(abi::EBUSY)),
        ] {
            let result = patch_text_ops(
                &mut Writer(rc),
                (0x4000, 0x5000),
                &patch,
                &site,
                false,
                false,
            );
            assert_eq!(result, expected);
        }
    }
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn failed_restoration_preserves_publication() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = install(&mut Linux, 64).unwrap();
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
    let pid_word = sync::encode_owner(current_pid().unwrap(), false, false).unwrap();
    sync::GateOs::store(&mut &QUIESCE_LOCK, pid_word);
    let draining = sync::encode_owner(round.pid as u32, false, true).unwrap();
    for escaped in [false, true] {
        round.escaped = escaped;
        assert_eq!(
            round.finish(&mut Linux, old, Err(abi::EBUSY), false),
            Err(abi::EIO)
        );
        assert_eq!(round.finish(&mut Linux, old, Ok(0), false), Ok(abi::EIO));
        assert_eq!(
            round.finish(&mut Linux, old, Ok(abi::EACCES), false),
            Ok(abi::EACCES)
        );
        assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), draining);
    }
    assert_eq!(sigaction(sig, None).unwrap()[0], super::park_sigaction()[0]);
    assert_eq!(quiesce(2), Ok(2));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
    assert_eq!(sigaction(sig, None).unwrap(), old);
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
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
        super::restore_signals(old).unwrap();
    });
    ready_rx.recv().unwrap();
    let res = with_signal_guard(|| with_quiesced_threads(0, 1, || Ok(7)));
    let _ = stop_tx.send(());
    handle.join().unwrap();
    assert_eq!(res, Ok(7));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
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
    SLOTS[0][Field::TidState as usize].store_release(0);
    SLOTS[1][Field::TidState as usize].store_release(0);
    let t0 = now().unwrap();
    assert_eq!(round.release(&mut Linux), Ok(()));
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
        super::restore_signals(old).unwrap();
        let _ = stop_rx.recv();
    });
    ready_rx.recv().unwrap();
    let res = with_signal_guard(|| {
        let (sig, old) = install(&mut Linux, 37)?;
        assert_eq!(sig, 37);
        sync::GateOs::store(
            &mut &QUIESCE_LOCK,
            sync::encode_owner(pid as u32, false, false).unwrap(),
        );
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
        let out = r.settle(&mut Linux, 0, 1, &mut commit);
        r.finish(&mut Linux, old, out, false)
    });
    let _ = stop_tx.send(());
    worker.join().unwrap();
    assert_eq!(res, Ok(9));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn quiesce_lock_recovers_stale_parent_pid_after_fork() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let my_pid = current_pid().unwrap();
    let stale_pid = if my_pid == 1 { 2 } else { my_pid - 1 };
    sync::GateOs::store(
        &mut &QUIESCE_LOCK,
        sync::encode_owner(stale_pid, false, false).unwrap(),
    );
    WRITER_PID.store_release(stale_pid as usize);
    WRITER_TID.store_release(999_999);
    WAKE.reset();
    SLOTS[0][Field::TidState as usize].store_release(999_999);
    SLOTS[0][Field::SavedPc as usize].store_release(0xdead_beef);

    recover_if_pending(&mut Linux).unwrap();
    assert_eq!(WRITER_TID.load_acquire(), 0);
    assert_eq!(WRITER_PID.load_acquire(), 0);
    let result = quiesce(42);
    assert_eq!(result, Ok(42));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
    assert_eq!(SLOTS[0][Field::TidState as usize].load_acquire(), 0);
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn first_slice_wake_skips_writer_probe() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let event = crate::sys::atomic::BoundedEvent::new();
    let path = std::format!("/proc/{}/stat", current_tid().unwrap());
    thread::scope(|scope| {
        scope.spawn(|| {
            // Wait for the caller to sleep in the futex before signaling it.
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(1);
            while !std::fs::read_to_string(&path)
                .unwrap()
                .rsplit_once(')')
                .is_some_and(|(_, rest)| rest.starts_with(" S "))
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

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn park_escapes_bounded_without_wake() {
    let _g = SIGNAL_TEST.lock().unwrap_or_else(|e| e.into_inner());
    let event = crate::sys::atomic::BoundedEvent::new();
    // Hard cap bounds wait even if writer stays alive without WAKE.
    let start = now().expect("monotonic clock");
    event.wait_bounded(sync::PARK_SLICE_NS, 4, || true);
    let elapsed = now().expect("monotonic clock").wrapping_sub(start);
    assert!(elapsed >= 15_000_000, "elapsed={elapsed}");
    assert!(elapsed < 250_000_000, "elapsed={elapsed}");
    event.signal_all();
    let mut checks = 0;
    event.wait_bounded(sync::PARK_SLICE_NS, 4, || {
        checks += 1;
        true
    });
    assert_eq!(checks, 0);

    // Verify on_park immediately sets LEAVING when WAKE is signaled and never stalls.
    let me = current_tid().expect("tid") as usize;
    let pid = current_pid().expect("pid") as usize;
    SLOTS[0][Field::TidState as usize].store_release(me);
    SLOTS[0][Field::SavedPc as usize].store_release(0);
    WAKE.signal_all();
    on_park(&mut Linux, me, 0x1234);
    assert_eq!(
        SLOTS[0][Field::TidState as usize].load_acquire(),
        me | LEAVING
    );
    assert_eq!(SLOTS[0][Field::SavedPc as usize].load_acquire(), 0x1234);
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
    assert_eq!(round.invite(&mut Linux, me), Err(abi::EBUSY));
    SLOTS[0][Field::TidState as usize].store_release(0);
    SLOTS[0][Field::SavedPc as usize].store_release(0);
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn writer_liveness_tracks_thread_exit() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let pid = current_pid().unwrap() as usize;
    WRITER_PID.store_release(0);
    WRITER_TID.store_release(0);
    assert!(!writer_alive());
    WRITER_PID.store_release(pid);
    assert!(!writer_alive());
    WRITER_TID.store_release(current_tid().unwrap() as usize);
    assert!(writer_alive());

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
    assert!(!writer_alive());
    let mut checks = 0;
    crate::sys::atomic::BoundedEvent::new().wait_bounded(sync::PARK_SLICE_NS, 4, || {
        checks += 1;
        writer_alive()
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

// A single park_all snapshot needs a stable task list.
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

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn leaving_before_and_during_commit() {
    if run_isolated("sys::os::quiesce_tests::leaving_before_and_during_commit") {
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
            wait_until(now()? + 100_000_000, sync::POLL_MAX_ITERS, || {
                Ok(SLOTS
                    .iter()
                    .any(|slot| slot[Field::TidState as usize].load_acquire() == sibling | LEAVING))
            })
        };
        let begin = || {
            Linux.acquire(pid).unwrap();
            let (sig, old) = install(&mut Linux, 64).unwrap();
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
        let result = with_signal_guard(|| {
            WRITER_PID.store_release(round.pid);
            WRITER_TID.store_release(me);
            WAKE.reset();
            assert_eq!(round.park_all(&mut Linux, 0, 1), Ok(true));
            // All slots are still parked, but a stalled writer has run out of time.
            let deadline = round.deadline;
            round.deadline = now()?;
            assert_eq!(
                round.commit_if_parked(&mut Linux, &mut commit),
                Err(abi::EBUSY)
            );
            assert!(commit.is_some());
            round.deadline = deadline;
            wake_sibling().unwrap();
            round.commit_if_parked(&mut Linux, &mut commit)
        });
        assert_eq!(result, Err(abi::EBUSY));
        assert!(commit.is_some());
        assert_eq!(
            round.finish(&mut Linux, old, result, false),
            Err(abi::EBUSY)
        );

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
            let (result, used, status) = with_signal_guard(|| {
                let result = round.settle(&mut Linux, 0, 1, &mut commit);
                Ok((
                    result,
                    round.used,
                    round.finish(&mut Linux, old, result, false),
                ))
            })
            .unwrap();
            assert!(used >= 1);
            assert_eq!(result, outcome);
            assert!(round.escaped);
            assert_eq!(status, expected);
            assert_eq!(
                lifecycle::published(status.is_ok(), matches!(status, Ok(0))),
                outcome.is_ok().then_some(lifecycle::State::Disabled)
            );
            assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
            assert_eq!(PENDING_SIG.load_acquire(), 0);
            assert_eq!(PENDING_USED.load_acquire(), 0);
            assert_eq!(WRITER_PID.load_acquire(), 0);
            assert_eq!(WRITER_TID.load_acquire(), 0);
            assert_eq!(sigaction(round.sig, None), Ok(old));
        }
        drop(stop);
    });
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn sigstop_during_commit_keeps_sibling_parked() {
    use std::time::{Duration, Instant};

    const CHILD: &str = "VERIHOOK_SIGSTOP_CHILD";
    if std::env::var(CHILD).as_deref() != Ok("1") {
        let mut child = spawn_isolated(
            "sys::os::quiesce_tests::sigstop_during_commit_keeps_sibling_parked",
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
        let deadline = Instant::now() + Duration::from_secs(30);
        while !STOP.load(Acquire) {
            if Instant::now() >= deadline {
                std::process::abort();
            }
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
        let result = with_signal_guard(|| {
            wait_until(now()? + 1_000_000_000, sync::POLL_MAX_ITERS, || {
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
        });
        STOP.store(true, Release);
        if let Some(old) = old {
            sigaction(SIGUSR1, Some(&old)).unwrap();
        }
        result
    });
    assert!(entered, "commit never ran: {result:?}");
    assert_eq!(result, Ok(0));
    assert!(!moved);
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
    let elapsed = t1.wrapping_sub(t0);
    assert!(elapsed >= 2_500_000_000, "stopped for {elapsed} ns");
}

fn quiesce(value: i32) -> super::Result<i32> {
    with_signal_guard(|| with_quiesced_threads(0, 1, || Ok(value)))
}

#[cfg(not(miri))]
#[test]
fn transient_vfork_stall_recovers_after_clearing() {
    vfork_stall(false);
}

#[cfg(not(miri))]
#[test]
fn previously_parked_sibling_recovers_under_signal_guard() {
    vfork_stall(true);
}

#[cfg(not(miri))]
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
    let draining = sync::encode_owner(pid, false, true).unwrap();
    let (mut control, mut child) = UnixStream::pair().unwrap();
    // A transiently exiting test thread can mask 64 and make quiesce(1) fall back
    // to a lower free RT signal, so record every candidate baseline and verify the
    // signal that quiesce(1) actually left pending.
    let olds: [super::SigAction; 28] = core::array::from_fn(|i| sigaction(37 + i, None).unwrap());
    let recover = move || {
        let sig = PENDING_SIG.load_acquire();
        assert!((37..=64).contains(&sig));
        assert_eq!(quiesce(2), Ok(2));
        assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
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
            .any(|s| s[Field::TidState as usize].load_acquire() == me | LEAVING));
        if recover_on_sibling {
            recover();
        } else {
            child.write_all(&[1]).unwrap();
            child.read_exact(&mut [0]).unwrap();
        }
    });
    control.read_exact(&mut [0]).unwrap();
    assert_eq!(quiesce(1), Err(abi::EIO));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), draining);
    assert_eq!(quiesce(9), Err(abi::EBUSY));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), draining);
    let sig = PENDING_SIG.load_acquire();
    assert!((37..=64).contains(&sig));
    assert_eq!(sigaction(sig, None).unwrap()[0], super::park_sigaction()[0]);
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
    let (sig, old) = install(&mut Linux, 64).unwrap();
    let me = current_tid().unwrap() as usize;
    // An unacknowledged live TID would block same-process recovery.
    SLOTS[0][Field::TidState as usize].store_release(me);
    let mut round = Round {
        pid: pid as usize,
        me,
        sig,
        deadline: 0,
        used: 1,
        masked: false,
        escaped: false,
    };
    assert_eq!(
        round.finish(&mut Linux, old, Err(abi::EBUSY), false),
        Err(abi::EIO)
    );
    assert_eq!(sigaction(sig, None).unwrap()[0], super::park_sigaction()[0]);
    assert_eq!(
        sync::GateOs::load(&mut &QUIESCE_LOCK),
        crate::sync::encode_owner(pid, false, true).unwrap()
    );
    (sig, old)
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn futex_refusal_recovers_draining_disposition() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    // Confine the permanent seccomp filter to this writer thread.
    thread::spawn(|| {
        #[repr(C)]
        struct Filter(u16, u8, u8, u32);
        #[repr(C)]
        struct Program(u16, *const Filter);
        unsafe extern "C" {
            fn prctl(option: i32, ...) -> i32;
        }
        // Match seccomp_data.nr and args[1], leaving wake and all other calls intact.
        let rules = [
            Filter(0x20, 0, 0, 0),
            Filter(0x15, 0, 3, Futex as u32),
            Filter(0x20, 0, 0, 24),
            Filter(0x15, 0, 1, abi::FUTEX_WAIT_PRIVATE as u32),
            Filter(0x06, 0, 0, 0x0005_0001), // ERRNO | EPERM
            Filter(0x06, 0, 0, 0x7fff_0000), // ALLOW
        ];
        let program = Program(rules.len() as u16, rules.as_ptr());
        let (sig, old) = pending_live_slot();
        // PR_SET_NO_NEW_PRIVS followed by PR_SET_SECCOMP in filter mode.
        assert_eq!(unsafe { prctl(38, 1usize, 0usize, 0usize, 0usize) }, 0);
        assert_eq!(unsafe { prctl(22, 2usize, &program) }, 0);
        assert!(!Linux.futex_ready());
        assert_eq!(quiesce(1), Err(abi::EBUSY));
        SLOTS[0][Field::TidState as usize].store_release(current_tid().unwrap() as usize | LEAVING);
        assert_eq!(quiesce(1), Err(abi::EOPNOTSUPP));
        assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
        assert_eq!(PENDING_SIG.load_acquire(), 0);
        assert_eq!(PENDING_USED.load_acquire(), 0);
        assert_eq!(sigaction(sig, None), Ok(old));
    })
    .join()
    .unwrap();
}

#[cfg_attr(miri, ignore = "requires Linux system calls and signals")]
#[test]
fn reused_tid_retires_pending_slot() {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = pending_live_slot();
    assert_eq!(quiesce(2), Err(abi::EBUSY));
    // Same live TID, different incarnation, no LEAVING acknowledgement.
    SLOTS[0][Field::StartTime as usize].store_release(usize::MAX);
    assert_eq!(quiesce(2), Ok(2));
    assert_eq!(sync::GateOs::load(&mut &QUIESCE_LOCK), 0);
    assert_eq!(SLOTS[0][Field::TidState as usize].load_acquire(), 0);
    assert_eq!(SLOTS[0][Field::StartTime as usize].load_acquire(), 0);
    assert_eq!(sigaction(sig, None).unwrap(), old);
}

#[cfg(not(miri))]
#[test]
fn fork_recovers_draining_quiesce_lock() {
    fork_pending(false);
    fork_pending(true);
}

#[cfg(not(miri))]
unsafe extern "C" {
    fn fork() -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn _exit(status: i32) -> !;
}

#[cfg(not(miri))]
#[test]
fn fork_dirty_control_refuses_attach() {
    use crate::sys::CONTROL;

    if run_isolated("sys::os::quiesce_tests::fork_dirty_control_refuses_attach") {
        return;
    }
    let mut guard = CONTROL.lock(sync::CONTROL_TIMEOUT_NS).unwrap();
    guard.mark_dirty();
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
        let refused =
            rc == abi::EBUSY && site.is_null() && CONTROL.raw_state() == sync::POISONED_U64;
        unsafe { _exit(i32::from(!refused)) }
    }
    drop(guard);
    assert!(child > 0);
    let mut status = 0;
    assert_eq!(unsafe { waitpid(child, &mut status, 0) }, child);
    assert_eq!(status, 0);
    assert_eq!(CONTROL.raw_state(), 0);
    drop(CONTROL.lock(sync::CONTROL_TIMEOUT_NS).unwrap());
}

// Force the guarded live path with a non-atomic prologue.
#[cfg(not(miri))]
#[unsafe(naked)]
unsafe extern "C" fn target() {
    #[cfg(target_arch = "x86_64")]
    core::arch::naked_asm!("nop", "nop", "nop", "nop", "nop", "ret");
    #[cfg(target_arch = "aarch64")]
    core::arch::naked_asm!("add x0, x0, #1", "ret");
}

#[cfg(not(miri))]
fn fork_pending(recovering: bool) {
    let _guard = SIGNAL_TEST.lock().unwrap();
    let (sig, old) = pending_live_slot();
    SLOTS[1023][Field::SavedPc as usize].store_release(42);
    SLOTS[1023][Field::StartTime as usize].store_release(17);
    // Snapshot both sides of the recovery CAS before any slot is retired.
    let pid = current_pid().unwrap();
    if recovering {
        assert_eq!(
            sync::gate_acquire_ops(&mut &QUIESCE_LOCK, pid),
            Ok((false, true))
        );
    }
    let lock = crate::sys::atomic::BoundedMutex::new(0usize);
    let mut guard = lock.lock(sync::CONTROL_TIMEOUT_NS).unwrap();
    guard.mark_dirty();
    guard.mutate(|v| *v = 7);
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
        let clean = lock.lock(sync::CONTROL_TIMEOUT_NS).err() == Some(abi::EBUSY)
            && lock.raw_state() == sync::POISONED_U64
            && rc == 0
            && !site.is_null()
            && sync::GateOs::load(&mut &QUIESCE_LOCK) == 0
            && SLOTS[0][Field::TidState as usize].load_acquire() == 0
            && SLOTS[1023][Field::SavedPc as usize].load_acquire() == 0
            && SLOTS[1023][Field::StartTime as usize].load_acquire() == 0
            && sigaction(sig, None) == Ok(old);
        unsafe { _exit(i32::from(!clean)) }
    }
    drop(guard);
    assert_eq!(*lock.lock(sync::CONTROL_TIMEOUT_NS).unwrap().read(), 7);
    if recovering {
        assert_eq!(
            sync::gate_acquire_ops(&mut &QUIESCE_LOCK, pid),
            Err(abi::EBUSY)
        );
        sync::gate_finish_ops(&mut &QUIESCE_LOCK, true, false, pid);
    }
    SLOTS[1023][Field::SavedPc as usize].store_release(0);
    SLOTS[1023][Field::StartTime as usize].store_release(0);
    SLOTS[0][Field::TidState as usize].store_release(current_tid().unwrap() as usize | LEAVING);
    recover_if_pending(&mut Linux).unwrap();
    assert!(child > 0);
    let mut status = 0;
    assert_eq!(unsafe { waitpid(child, &mut status, 0) }, child);
    assert_eq!(status, 0);
}

fn with_quiesced_threads(lo: usize, hi: usize, f: impl FnOnce() -> Result<i32>) -> Result<i32> {
    quiesce::with_quiesced_threads(&mut Linux, lo, hi, &mut Some(f))
}
