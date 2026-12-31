#![allow(unsafe_code)]
//! Process-isolated integration tests for bounded CONTROL lock, signal re-entry, and fork reset.
#![cfg(not(miri))]

use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering::*};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};
use verihook::{Handler, Hook, HookConfig};

#[cfg(target_os = "macos")]
const ATTACH_FLAGS: u64 = verihook::IH_QUIESCENT;
#[cfg(not(target_os = "macos"))]
const ATTACH_FLAGS: u64 = verihook::IH_LIVE;

struct UnitHandler;
impl Handler<()> for UnitHandler {}

#[cfg(not(target_os = "macos"))]
macro_rules! define_target {
    ($name:ident, $k:expr) => {
        #[inline(never)]
        #[no_mangle]
        extern "C" fn $name(a: u64, b: u64) -> u64 {
            let x = core::hint::black_box(a).wrapping_add(core::hint::black_box(b));
            let y = x.wrapping_mul(3).wrapping_add($k);
            let z = y ^ (a.rotate_left(7));
            core::hint::black_box(z.wrapping_add(b))
        }
    };
}

#[cfg(not(target_os = "macos"))]
define_target!(target_sig, 50);
#[cfg(not(target_os = "macos"))]
define_target!(target_sig2, 55);
#[cfg(not(target_os = "macos"))]
define_target!(target_fork, 60);

// On macOS static test binaries, isolate each target on its own page in a dedicated
// executable section so IH_QUIESCENT never drops X on verihook's own code or sibling tests.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
core::arch::global_asm!(
    ".section __TEXT,__ihprobe,regular,pure_instructions",
    ".macro VH_TARGET name, k",
    ".p2align 14",
    ".globl _\\name",
    "_\\name:",
    "add x8, x0, x1",
    "add x9, x8, x8",
    "add x8, x9, x8",
    "add x8, x8, #\\k",
    "ror x9, x0, #57",
    "eor x8, x8, x9",
    "add x0, x8, x1",
    "ret",
    ".endm",
    "VH_TARGET target_sig, 50",
    "VH_TARGET target_sig2, 55",
    "VH_TARGET target_fork, 60",
    ".space 16384",
    ".text",
);

#[cfg(all(target_os = "macos", target_arch = "x86_64"))]
core::arch::global_asm!(
    ".section __TEXT,__ihprobe,regular,pure_instructions",
    ".macro VH_TARGET name, k",
    ".p2align 12",
    ".globl _\\name",
    "_\\name:",
    "lea rax, [rdi + rsi]",
    "lea rax, [rax + rax * 2 + \\k]",
    "mov rcx, rdi",
    "rol rcx, 7",
    "xor rax, rcx",
    "add rax, rsi",
    "ret",
    ".endm",
    "VH_TARGET target_sig, 50",
    "VH_TARGET target_sig2, 55",
    "VH_TARGET target_fork, 60",
    ".space 16384",
    ".text",
);

#[cfg(target_os = "macos")]
unsafe extern "C" {
    safe fn target_sig(a: u64, b: u64) -> u64;
    safe fn target_sig2(a: u64, b: u64) -> u64;
    safe fn target_fork(a: u64, b: u64) -> u64;
}

#[test]
fn safe_signal_reentry_and_fork_do_not_deadlock() {
    // libc sigset_t on the supported 64-bit Linux and Darwin targets.
    #[cfg(target_os = "macos")]
    type SigSet = [u32; 1];
    #[cfg(not(target_os = "macos"))]
    type SigSet = [u64; 16];
    unsafe extern "C" {
        fn pthread_sigmask(how: i32, set: *const SigSet, old: *mut SigSet) -> i32;
        fn pthread_self() -> usize;
        fn pthread_kill(thread: usize, sig: i32) -> i32;
        fn signal(sig: i32, handler: usize) -> usize;
        fn fork() -> i32;
        fn kill(pid: i32, sig: i32) -> i32;
        fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
        fn _exit(status: i32) -> !;
    }

    const SIGUSR2: i32 = if cfg!(target_os = "macos") { 31 } else { 12 };
    const SIG_UNBLOCK: i32 = if cfg!(target_os = "macos") { 2 } else { 1 };
    const SIG_SETMASK: i32 = if cfg!(target_os = "macos") { 3 } else { 2 };
    const SIG_IGN: usize = 1;
    const SIGKILL: i32 = 9;
    const WNOHANG: i32 = 1;
    const EBUSY: i32 = -16;

    static SIG_HOOK: AtomicPtr<Hook<UnitHandler>> = AtomicPtr::new(ptr::null_mut());
    static REENTRY_EBUSY: AtomicUsize = AtomicUsize::new(0);
    static REENTRY_HITS: AtomicUsize = AtomicUsize::new(0);

    extern "C" fn reentry_handler(_sig: i32) {
        let hook = SIG_HOOK.load(Acquire);
        if hook.is_null() {
            return;
        }
        REENTRY_HITS.fetch_add(1, Relaxed);
        // SAFETY: `hook` stays valid and immovable until `SIG_HOOK` is cleared below.
        if unsafe { &*hook }.detach() == Err(EBUSY) {
            REENTRY_EBUSY.fetch_add(1, Relaxed);
        }
    }

    let cfg = HookConfig {
        entry: true,
        flags: ATTACH_FLAGS,
        ..HookConfig::default()
    };
    // SAFETY: `target_sig` is a dedicated test function exclusively owned by this process.
    let sig_hook = Box::new(
        unsafe { Hook::<UnitHandler>::attach(target_sig as *const () as usize, &(), cfg) }
            .unwrap_or_else(|(_, e)| panic!("sig_hook attach failed: {e}")),
    );
    SIG_HOOK.store(ptr::from_ref(&*sig_hook).cast_mut(), Release);
    REENTRY_EBUSY.store(0, Release);
    REENTRY_HITS.store(0, Release);

    struct SignalGuard {
        mask: SigSet,
        previous: usize,
        stop: Arc<AtomicBool>,
        sender: Option<thread::JoinHandle<()>>,
    }

    impl Drop for SignalGuard {
        fn drop(&mut self) {
            self.stop.store(true, Release);
            let joined = self.sender.take().map(thread::JoinHandle::join);
            SIG_HOOK.store(ptr::null_mut(), Release);
            // Discard pending signals and keep ignoring them until the old mask is back.
            let rc = unsafe {
                signal(SIGUSR2, SIG_IGN);
                let rc = pthread_sigmask(SIG_SETMASK, &self.mask, ptr::null_mut());
                signal(SIGUSR2, self.previous);
                rc
            };
            if !thread::panicking() {
                assert_eq!(rc, 0);
                joined.unwrap().unwrap();
            }
        }
    }

    let mut usr2 = SigSet::default();
    usr2[0] = 1 << (SIGUSR2 - 1);
    let mut mask = SigSet::default();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_w = Arc::clone(&stop);
    // Unblocking can immediately deliver an inherited pending SIGUSR2.
    let previous = unsafe { signal(SIGUSR2, reentry_handler as *const () as usize) };
    assert_ne!(previous, usize::MAX, "signal failed");
    assert_eq!(unsafe { pthread_sigmask(SIG_UNBLOCK, &usr2, &mut mask) }, 0);
    let mut guard = SignalGuard {
        mask,
        previous,
        stop,
        sender: None,
    };
    let main_tid = unsafe { pthread_self() };
    guard.sender = Some(thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(30);
        while !stop_w.load(Acquire) {
            assert!(Instant::now() < deadline, "worker timed out");
            unsafe {
                pthread_kill(main_tid, SIGUSR2);
            }
            thread::sleep(Duration::from_micros(10));
        }
    }));

    for _ in 0..500 {
        // SAFETY: `target_sig2` is exclusively owned by this test; quiescence holds before reclaim.
        let hook =
            unsafe { Hook::<UnitHandler>::attach(target_sig2 as *const () as usize, &(), cfg) }
                .unwrap_or_else(|(_, e)| panic!("target_sig2 attach failed: {e}"));
        hook.detach().unwrap();
        if let Err((_, rc)) = unsafe { hook.reclaim_quiescent() } {
            panic!("target_sig2 reclaim failed: {rc}");
        }
        if REENTRY_EBUSY.load(Acquire) > 0 {
            break;
        }
    }

    drop(guard);
    assert!(REENTRY_HITS.load(Acquire) > 0, "signal handler never fired");
    assert!(
        REENTRY_EBUSY.load(Acquire) > 0,
        "expected at least one -EBUSY on signal re-entry during attach/reclaim"
    );

    sig_hook.detach().unwrap();
    if let Err((_, rc)) = unsafe { sig_hook.reclaim_quiescent() } {
        panic!("sig_hook reclaim failed: {rc}");
    }

    // Verify fork() during concurrent control-plane enable/detach traffic does not hang the child.
    // SAFETY: `target_fork` is exclusively owned by this test process.
    let hook = Arc::new(
        unsafe { Hook::<UnitHandler>::attach(target_fork as *const () as usize, &(), cfg) }
            .unwrap_or_else(|(_, e)| panic!("fork attach failed: {e}")),
    );
    let fork_stop = Arc::new(AtomicBool::new(false));
    let fork_stop_w = Arc::clone(&fork_stop);
    let churn_threads: Vec<_> = (0..2)
        .map(|_| {
            let stop_c = Arc::clone(&fork_stop_w);
            let hook_c = Arc::clone(&hook);
            thread::spawn(move || {
                let deadline = Instant::now() + Duration::from_secs(30);
                while !stop_c.load(Acquire) {
                    assert!(Instant::now() < deadline, "worker timed out");
                    let _ = hook_c.detach();
                    let _ = hook_c.enable();
                    thread::yield_now();
                }
            })
        })
        .collect();
    thread::sleep(Duration::from_millis(5));

    for _ in 0..6 {
        let pid = unsafe { fork() };
        assert!(pid >= 0, "fork failed");
        if pid == 0 {
            // In the forked child, PID-tagged BoundedMutex and ProcessGate recover without pthread_atfork.
            let _ = hook.detach();
            if hook.enable().is_err() {
                unsafe { _exit(21) };
            }
            if hook.detach().is_err() {
                unsafe { _exit(22) };
            }
            let child_hook = match unsafe {
                Hook::<UnitHandler>::attach(target_sig2 as *const () as usize, &(), cfg)
            } {
                Ok(h) => h,
                Err(_) => unsafe { _exit(23) },
            };
            if child_hook.detach().is_err() {
                unsafe { _exit(24) };
            }
            if unsafe { child_hook.reclaim_quiescent() }.is_err() {
                unsafe { _exit(25) };
            }
            unsafe { _exit(0) };
        }
        let mut status = 0;
        let mut wait_until = |deadline| {
            while Instant::now() < deadline {
                let rc = unsafe { waitpid(pid, &mut status, WNOHANG) };
                if rc == pid {
                    return true;
                }
                if rc < 0 {
                    let err = std::io::Error::last_os_error();
                    assert_eq!(
                        err.kind(),
                        std::io::ErrorKind::Interrupted,
                        "waitpid: {err}"
                    );
                }
                thread::sleep(Duration::from_millis(1));
            }
            false
        };
        if !wait_until(Instant::now() + Duration::from_secs(15)) {
            assert_eq!(unsafe { kill(pid, SIGKILL) }, 0);
            let reaped = wait_until(Instant::now() + Duration::from_secs(5));
            panic!("child {pid} timed out after 15s, sent SIGKILL, reaped={reaped}");
        }
        assert_eq!(status, 0, "forked child failed with status={status:#x}");
    }
    fork_stop.store(true, Release);
    for t in churn_threads {
        t.join().unwrap();
    }

    let hook = Arc::try_unwrap(hook).ok().expect("unique owner");
    let _ = hook.detach();
    if let Err((_, rc)) = unsafe { hook.reclaim_quiescent() } {
        panic!("fork reclaim failed: {rc}");
    }
}
