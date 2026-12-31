#![allow(unsafe_code)]
#![cfg(target_os = "linux")]

use core::{
    arch::global_asm,
    ffi::c_void,
    ptr,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::*},
};
use std::{
    sync::Arc,
    thread,
    time::{Duration, Instant},
};
use verihook::*;

#[cfg(target_arch = "x86_64")]
global_asm!(
    r#"
    .text
    .p2align 4
    .global vh_sled
vh_sled:
    .rept 5
    nop
    .endr
    lea rax, [rdi + 1]
    ret
    .p2align 4
    .global vh_frame
vh_frame:
    endbr64
    push rbp
    mov rbp, rsp
    lea rax, [rdi + 1]
    pop rbp
    ret
    .p2align 4
    .global vh_short
vh_short:
    endbr64
    push r12
    mov r12, rdi
    lea rax, [r12 + 1]
    pop r12
    ret
    "#
);

#[cfg(target_arch = "aarch64")]
global_asm!(
    r#"
    .text
    .global vh_sled
vh_sled:
    stp x29, x30, [sp, #-16]!
    add x0, x0, #1
    ldp x29, x30, [sp], #16
    ret
    .global vh_frame
vh_frame:
    hint #34
    hint #25
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    add x0, x0, #1
    ldp x29, x30, [sp], #16
    hint #29
    ret
    .global vh_short
vh_short:
    sub sp, sp, #32
    add x0, x0, #1
    add sp, sp, #32
    ret
    "#
);

unsafe extern "C" {
    fn vh_sled(x: u64) -> u64;
    fn vh_frame(x: u64) -> u64;
    fn vh_short(x: u64) -> u64;
}

static ENTRIES: AtomicUsize = AtomicUsize::new(0);
static LEAVES: AtomicUsize = AtomicUsize::new(0);
static CONTROL_RETURNS: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C" fn entry(_: *mut Context, _: *mut c_void) {
    ENTRIES.fetch_add(1, Relaxed);
}
unsafe extern "C" fn leave(ctx: *mut Context, _: *mut c_void) {
    if unsafe { (*ctx).retval } == 101 {
        CONTROL_RETURNS.fetch_add(1, Relaxed);
    }
    LEAVES.fetch_add(1, Relaxed);
}
unsafe extern "C" fn replace(ctx: *mut Context, _: *mut c_void) {
    unsafe {
        if (*ctx).args[0] == 200 {
            (*ctx).override_value = 999;
            (*ctx).overridden = 1;
        }
    }
}

fn wait_until(done: impl Fn() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < Duration::from_secs(5));
        thread::yield_now();
    }
}

struct StopOnDrop<'a>(&'a AtomicBool);
impl Drop for StopOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Release);
    }
}

#[cfg_attr(miri, ignore = "requires native code and loader access")]
#[test]
fn live_probes_under_load() {
    #[cfg(target_arch = "x86_64")]
    short_targets();
    for (name, call) in [
        ("vh_sled", vh_sled as unsafe extern "C" fn(u64) -> u64),
        ("vh_frame", vh_frame),
        ("vh_short", vh_short),
    ] {
        let opts = Options {
            flags: IH_LIVE,
            entry: Some(entry),
            leave: Some(leave),
            replace: Some(replace),
            user: ptr::null_mut(),
        };
        let mut site = ptr::null_mut();
        let stop = Arc::new(AtomicBool::new(false));
        let ready = Arc::new(AtomicUsize::new(0));
        let before = unsafe { (call as *const [u8; 12]).read() };
        // Join every worker before reclaim so no call can enter the site or
        // return through its trampoline while the original bytes are restored.
        let mut workers = Vec::with_capacity(4);
        for i in 0..4u64 {
            let ready = Arc::clone(&ready);
            let stop = Arc::clone(&stop);
            workers.push(thread::spawn(move || {
                assert_eq!(unsafe { call(i) }, i + 1);
                ready.fetch_add(1, Release);
                let deadline = Instant::now() + Duration::from_secs(30);
                while !stop.load(Acquire) {
                    assert!(Instant::now() < deadline, "worker timed out");
                    assert_eq!(unsafe { call(i) }, i + 1);
                }
            }));
        }
        {
            let _stop = StopOnDrop(&stop);
            wait_until(|| ready.load(Acquire) == 4);
            let entries = ENTRIES.load(Relaxed);
            let leaves = LEAVES.load(Relaxed);
            let rc = unsafe { ih_attach(call as *mut c_void, &opts, &raw mut site) };
            assert_eq!(rc, 0, "ih_attach({name}) failed");
            wait_until(|| ENTRIES.load(Relaxed) > entries && LEAVES.load(Relaxed) > leaves);
            unsafe {
                let returns = CONTROL_RETURNS.load(Relaxed);
                assert_eq!(call(200), 999);
                assert_eq!(ih_set_leave(site, None), 0);
                assert_eq!(call(100), 101);
                assert_eq!(CONTROL_RETURNS.load(Relaxed), returns);
                assert_eq!(ih_detach(site), 0);
                assert_eq!(call(200), 201);
                assert_eq!(ih_set_leave(site, Some(leave)), 0);
                assert_eq!(ih_enable(site), 0);
                assert_eq!(call(200), 999);
                assert_eq!(call(100), 101);
                assert_eq!(CONTROL_RETURNS.load(Relaxed), returns + 1);
                assert_eq!(ih_detach(site), 0);
            }
        }
        for w in workers {
            w.join().unwrap();
        }
        unsafe {
            assert_eq!(ih_reclaim_quiescent(site), 0);
            assert_eq!((call as *const [u8; 12]).read(), before);
            assert_eq!(call(200), 201);
        }
    }
}

#[cfg(target_arch = "x86_64")]
global_asm!(
    r#"
    .text
    .macro short_target name, code:vararg
    .p2align 5
    .global \name
\name:
    .byte \code
    ret
    int3
    .endm
    short_target uprobe_target_with_nop,    0xf3,0x0f,0x1e,0xfa,0x90,0x90,0x90,0x90,0x90,0x90
    short_target uprobe_target_without_nop, 0xf3,0x0f,0x1e,0xfa,0x90,0x90,0x90,0x90,0x90
    short_target vh_nopl, 0xf3,0x0f,0x1e,0xfa,0x0f,0x1f,0x44,0x00,0x00
    short_target vh_nop4, 0xf3,0x0f,0x1e,0xfa,0x90,0x90,0x90,0x90
    short_target vh_nop3, 0xf3,0x0f,0x1e,0xfa,0x90,0x90,0x90
    short_target vh_nop2, 0xf3,0x0f,0x1e,0xfa,0x90,0x90
    short_target vh_nop1, 0xf3,0x0f,0x1e,0xfa,0x90
    short_target vh_ret,  0xf3,0x0f,0x1e,0xfa
    short_target vh_zero, 0xf3,0x0f,0x1e,0xfa,0x31,0xc0
    short_target vh_bare_zero, 0x31,0xc0
    .p2align 5
    .global vh_bare_ret
vh_bare_ret:
    ret
    int3
    .p2align 5
    "#
);

// Run in sequence with the other live fixtures so only one round owns signals.
#[cfg(target_arch = "x86_64")]
fn short_targets() {
    unsafe extern "C" {
        fn uprobe_target_with_nop();
        fn uprobe_target_without_nop();
        fn vh_nopl();
        fn vh_nop4();
        fn vh_nop3();
        fn vh_nop2();
        fn vh_nop1();
        fn vh_ret();
        fn vh_zero();
        fn vh_bare_zero();
        fn vh_bare_ret();
    }
    type Target = unsafe extern "C" fn();
    let mut opts = Options {
        flags: IH_QUIESCENT,
        entry: Some(entry),
        leave: None,
        replace: None,
        user: ptr::null_mut(),
    };
    for call in [vh_bare_ret as Target, vh_bare_zero] {
        for flags in [IH_QUIESCENT, IH_LIVE] {
            opts.flags = flags;
            let mut site = ptr::null_mut();
            unsafe {
                let original = (call as *const [u8; 12]).read();
                assert_eq!(ih_attach(call as *mut _, &opts, &mut site), -95);
                assert!(site.is_null());
                assert_eq!((call as *const [u8; 12]).read(), original);
            }
        }
    }
    for (call, len) in [
        (uprobe_target_with_nop as Target, 11),
        (uprobe_target_without_nop, 10),
        (vh_nopl, 10),
        (vh_nop4, 9),
        (vh_nop3, 8),
        (vh_nop2, 7),
        (vh_nop1, 6),
        (vh_ret, 5),
        (vh_zero, 7),
    ] {
        let bytes = || unsafe { (call as *const [u8; 12]).read() };
        let original = bytes();
        assert_eq!(&original[len - 1..=len], &[0xc3, 0xcc]);
        for (flags, returns) in [(IH_LIVE, false), (IH_LIVE, true), (IH_QUIESCENT, false)] {
            if flags == IH_QUIESCENT && len > 6 {
                continue;
            }
            opts.flags = flags;
            opts.leave = returns.then_some(leave);
            let mut site = ptr::null_mut();
            let stop = AtomicBool::new(false);
            let ready = AtomicBool::new(false);
            let counts = || (ENTRIES.load(Relaxed), LEAVES.load(Relaxed));
            thread::scope(|scope| unsafe {
                let _stop = StopOnDrop(&stop);
                if flags == IH_LIVE {
                    scope.spawn(|| {
                        call();
                        ready.store(true, Release);
                        let deadline = Instant::now() + Duration::from_secs(30);
                        while !stop.load(Acquire) {
                            assert!(Instant::now() < deadline, "worker timed out");
                            call();
                        }
                    });
                    wait_until(|| ready.load(Acquire));
                }
                let check = || {
                    let (entries, leaves) = counts();
                    if flags == IH_QUIESCENT {
                        call();
                    }
                    // In live mode only the worker can advance these counters.
                    wait_until(|| counts().0 > entries && (!returns || counts().1 > leaves));
                    if !returns {
                        assert_eq!(counts().1, leaves);
                    }
                    let patched = bytes();
                    let skip = if len >= 9 { 4 } else { 0 };
                    assert_eq!(&patched[..skip], &original[..skip]);
                    assert_eq!(patched[skip], 0xe9);
                    assert_eq!(&patched[len..], &original[len..]);
                };
                assert_eq!(
                    ih_attach(call as *mut _, &opts, &mut site),
                    0,
                    "{original:x?}"
                );
                check();
                assert_eq!(ih_detach(site), 0);
                call();
                assert_eq!(ih_enable(site), 0);
                check();
                assert_eq!(ih_detach(site), 0);
            });
            unsafe {
                let disabled = counts();
                call();
                assert_eq!(counts(), disabled);
                assert_eq!(ih_reclaim_quiescent(site), 0);
                assert_eq!(bytes(), original);
                call();
            }
        }
    }
}
