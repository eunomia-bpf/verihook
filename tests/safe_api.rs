#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

use std::hint::black_box;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::*};
use std::sync::Arc;
use std::thread;
use verihook::{Context, Handler, Hook, HookConfig, IH_LIVE, IH_QUIESCENT};

// Apple Silicon W^X denies transient RWX (`IH_LIVE`) on non-JIT text pages.
const ATTACH_FLAGS: u64 = if cfg!(target_os = "macos") {
    IH_QUIESCENT
} else {
    IH_LIVE
};

#[forbid(unsafe_code)]
mod safe_ops {
    use verihook::{strip_pac, Context, Handler, Hook};

    pub fn set_override(ctx: &mut Context, value: u64) {
        ctx.set_override(value);
    }
    pub fn strip(pc: u64) -> u64 {
        strip_pac(pc)
    }
    pub fn detach<H: Handler<T>, T: Sync + 'static>(hook: &Hook<H, T>) -> Result<(), i32> {
        hook.detach()
    }
    pub fn enable<H: Handler<T>, T: Sync + 'static>(hook: &Hook<H, T>) -> Result<(), i32> {
        hook.enable()
    }
}

struct ProbeState {
    entries: AtomicUsize,
    leaves: AtomicUsize,
    replaces: AtomicUsize,
    last_arg0: AtomicU64,
    last_retval: AtomicU64,
    override_trigger: AtomicU64,
}

impl ProbeState {
    const fn new(trigger: u64) -> Self {
        Self {
            entries: AtomicUsize::new(0),
            leaves: AtomicUsize::new(0),
            replaces: AtomicUsize::new(0),
            last_arg0: AtomicU64::new(0),
            last_retval: AtomicU64::new(0),
            override_trigger: AtomicU64::new(trigger),
        }
    }
}

struct FullHandler;
impl Handler<ProbeState> for FullHandler {
    fn on_entry(ctx: &mut Context, state: &'static ProbeState) {
        state.entries.fetch_add(1, Relaxed);
        state.last_arg0.store(ctx.args[0], Relaxed);
    }
    fn on_leave(ctx: &mut Context, state: &'static ProbeState) {
        state.leaves.fetch_add(1, Relaxed);
        state.last_retval.store(ctx.retval, Relaxed);
    }
    fn on_replace(ctx: &mut Context, state: &'static ProbeState) {
        state.replaces.fetch_add(1, Relaxed);
        if ctx.args[0] == state.override_trigger.load(Relaxed) {
            safe_ops::set_override(ctx, 777);
        }
    }
}

static UNIT_HITS: AtomicUsize = AtomicUsize::new(0);
struct UnitHandler;
impl Handler for UnitHandler {
    fn on_entry(_ctx: &mut Context, _state: &'static ()) {
        UNIT_HITS.fetch_add(1, Relaxed);
    }
}

#[cfg(not(target_os = "macos"))]
macro_rules! define_target {
    ($name:ident, $bias:expr) => {
        #[inline(never)]
        extern "C" fn $name(a: u64, b: u64) -> u64 {
            let mut acc = a.wrapping_mul(3).wrapping_add(b).wrapping_add($bias);
            for i in 0..4u64 {
                acc = black_box(acc.wrapping_add(i));
            }
            acc
        }
    };
}

#[cfg(not(target_os = "macos"))]
define_target!(target_lifecycle, 1);
#[cfg(not(target_os = "macos"))]
define_target!(target_unit, 2);
#[cfg(not(target_os = "macos"))]
define_target!(target_shared, 3);
#[cfg(not(target_os = "macos"))]
define_target!(target_c0, 10);
#[cfg(not(target_os = "macos"))]
define_target!(target_c1, 20);
#[cfg(not(target_os = "macos"))]
define_target!(target_c2, 30);
#[cfg(not(target_os = "macos"))]
define_target!(target_c3, 40);

// On macOS static test binaries, isolate each target on its own page in a
// dedicated executable section so it never shares a page with verihook's
// `__TEXT,__text` (which `darwin::protect` refuses to drop execute on under
// `IH_QUIESCENT`).
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
core::arch::global_asm!(
    ".section __TEXT,__ihprobe,regular,pure_instructions",
    ".macro VH_TARGET name, bias",
    ".p2align 14",
    ".globl _\\name",
    "_\\name:",
    "nop",
    "add x0, x0, x0, lsl #1",
    "add x0, x0, x1",
    "add x0, x0, #(\\bias + 6)",
    "ret",
    ".endm",
    "VH_TARGET target_lifecycle, 1",
    "VH_TARGET target_unit, 2",
    "VH_TARGET target_shared, 3",
    "VH_TARGET target_c0, 10",
    "VH_TARGET target_c1, 20",
    "VH_TARGET target_c2, 30",
    "VH_TARGET target_c3, 40",
    ".p2align 14",
    ".globl _stack_args_target",
    "_stack_args_target:",
    "nop",
    "add x0, x0, x1",
    "add x0, x0, x2",
    "add x0, x0, x3",
    "add x0, x0, x4",
    "add x0, x0, x5",
    "mov x9, #10",
    "madd x0, x6, x9, x0",
    "mov x9, #100",
    "madd x0, x7, x9, x0",
    "ldr x10, [sp, #0]",
    "mov x9, #1000",
    "madd x0, x10, x9, x0",
    "ldr x10, [sp, #8]",
    "mov x9, #10000",
    "madd x0, x10, x9, x0",
    "ret",
    ".space 16384",
    ".text",
);

#[cfg(all(target_os = "macos", target_arch = "x86_64"))]
core::arch::global_asm!(
    ".section __TEXT,__ihprobe,regular,pure_instructions",
    ".macro VH_TARGET name, bias",
    ".p2align 12",
    ".globl _\\name",
    "_\\name:",
    ".byte 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00",
    "lea rax, [rdi + rdi*2]",
    "add rax, rsi",
    "add rax, \\bias + 6",
    "ret",
    ".endm",
    "VH_TARGET target_lifecycle, 1",
    "VH_TARGET target_unit, 2",
    "VH_TARGET target_shared, 3",
    "VH_TARGET target_c0, 10",
    "VH_TARGET target_c1, 20",
    "VH_TARGET target_c2, 30",
    "VH_TARGET target_c3, 40",
    ".p2align 12",
    ".globl _stack_args_target",
    "_stack_args_target:",
    ".byte 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00",
    "mov rax, rdi",
    "add rax, rsi",
    "add rax, rdx",
    "add rax, rcx",
    "add rax, r8",
    "add rax, r9",
    "imul r10, qword ptr [rsp + 8], 10",
    "add rax, r10",
    "imul r10, qword ptr [rsp + 16], 100",
    "add rax, r10",
    "imul r10, qword ptr [rsp + 24], 1000",
    "add rax, r10",
    "imul r10, qword ptr [rsp + 32], 10000",
    "add rax, r10",
    "ret",
    ".space 16384",
    ".text",
);

#[cfg(target_os = "macos")]
unsafe extern "C" {
    safe fn target_lifecycle(a: u64, b: u64) -> u64;
    safe fn target_unit(a: u64, b: u64) -> u64;
    safe fn target_shared(a: u64, b: u64) -> u64;
    safe fn target_c0(a: u64, b: u64) -> u64;
    safe fn target_c1(a: u64, b: u64) -> u64;
    safe fn target_c2(a: u64, b: u64) -> u64;
    safe fn target_c3(a: u64, b: u64) -> u64;
    #[allow(clippy::too_many_arguments)]
    safe fn stack_args_target(
        a: u64,
        b: u64,
        c: u64,
        d: u64,
        e: u64,
        f: u64,
        g: u64,
        h: u64,
        i: u64,
        j: u64,
    ) -> u64;
}

fn call(f: extern "C" fn(u64, u64) -> u64, a: u64, b: u64) -> u64 {
    black_box(f)(black_box(a), black_box(b))
}

#[cfg_attr(miri, ignore = "requires native code and loader access")]
#[test]
fn safe_hook_lifecycle_and_override() {
    static STATE: ProbeState = ProbeState::new(42);
    let baseline = call(target_lifecycle, 10, 5);
    assert_eq!(baseline, 10 * 3 + 5 + 1 + 6);

    let cfg = HookConfig {
        entry: true,
        leave: true,
        replace: true,
        flags: ATTACH_FLAGS,
    };
    // SAFETY: `target_lifecycle` is a valid dedicated test function entry.
    let hook = unsafe {
        Hook::<FullHandler, ProbeState>::attach(target_lifecycle as *const () as usize, &STATE, cfg)
    }
    .unwrap_or_else(|(_, e)| panic!("attach failed: {e}"));

    assert_eq!(call(target_lifecycle, 10, 5), baseline);
    assert_eq!(STATE.entries.load(Relaxed), 1);
    assert_eq!(STATE.leaves.load(Relaxed), 1);
    assert_eq!(STATE.replaces.load(Relaxed), 1);
    assert_eq!(STATE.last_arg0.load(Relaxed), 10);
    assert_eq!(STATE.last_retval.load(Relaxed), baseline);

    // Override skips original execution and leave callback.
    assert_eq!(call(target_lifecycle, 42, 5), 777);
    assert_eq!(STATE.entries.load(Relaxed), 2);
    assert_eq!(STATE.replaces.load(Relaxed), 2);
    assert_eq!(STATE.leaves.load(Relaxed), 1);

    // Dynamic leave toggle (safe).
    unsafe { hook.set_leave(false) }.unwrap();
    assert_eq!(call(target_lifecycle, 10, 5), baseline);
    assert_eq!(STATE.entries.load(Relaxed), 3);
    assert_eq!(STATE.leaves.load(Relaxed), 1);

    unsafe { hook.set_leave(true) }.unwrap();
    assert_eq!(call(target_lifecycle, 10, 5), baseline);
    assert_eq!(STATE.leaves.load(Relaxed), 2);

    // Reclaiming an active hook must fail and return ownership of the Hook.
    // SAFETY: Single-threaded test; no concurrent calls to `target_lifecycle`.
    let Err((hook, rc)) = (unsafe { hook.reclaim_quiescent() }) else {
        panic!("reclaim of active hook unexpectedly succeeded");
    };
    assert!(rc < 0);

    // Detach disables callbacks and override; enable turns them back on (safe).
    safe_ops::detach(&hook).unwrap();
    assert_eq!(call(target_lifecycle, 42, 5), 42 * 3 + 5 + 1 + 6);
    assert_eq!(STATE.entries.load(Relaxed), 4);

    safe_ops::enable(&hook).unwrap();
    assert_eq!(call(target_lifecycle, 42, 5), 777);
    assert_eq!(STATE.entries.load(Relaxed), 5);

    safe_ops::detach(&hook).unwrap();
    // SAFETY: Single-threaded test; no concurrent calls or pending returns remain.
    if let Err((_, rc)) = unsafe { hook.reclaim_quiescent() } {
        panic!("reclaim failed: {rc}");
    }
    assert_eq!(call(target_lifecycle, 42, 5), 42 * 3 + 5 + 1 + 6);
}

#[cfg_attr(miri, ignore = "requires native code and loader access")]
#[test]
fn safe_hook_default_unit_state() {
    let cfg = HookConfig {
        entry: true,
        flags: ATTACH_FLAGS,
        ..HookConfig::default()
    };
    let before = UNIT_HITS.load(Relaxed);
    // SAFETY: `target_unit` is a valid dedicated test function entry.
    let hook = unsafe { Hook::<UnitHandler>::attach(target_unit as *const () as usize, &(), cfg) }
        .unwrap_or_else(|(_, e)| panic!("unit attach failed: {e}"));
    let _ = call(target_unit, 3, 4);
    assert!(UNIT_HITS.load(Relaxed) > before);
    safe_ops::detach(&hook).unwrap();
    // SAFETY: Single-threaded test; no concurrent calls or pending returns remain.
    if let Err((_, rc)) = unsafe { hook.reclaim_quiescent() } {
        panic!("unit reclaim failed: {rc}");
    }
}

#[test]
fn safe_context_override_and_strip_pac() {
    let mut ctx = Context {
        args: [0; 8],
        retval: 0,
        sp: 0,
        ip: 0,
        flags: 0,
        override_value: 0,
        overridden: 0,
        gpr: [0; 32],
    };
    safe_ops::set_override(&mut ctx, 0xdead_beef);
    assert_eq!(ctx.overridden, 1);
    assert_eq!(ctx.override_value, 0xdead_beef);

    assert_eq!(safe_ops::strip(0), 0);
    let sample = 0x0000_1234_5678_9abc;
    assert_eq!(safe_ops::strip(sample) & 0x0000_ffff_ffff_ffff, sample);
}

#[cfg_attr(miri, ignore = "requires native code and loader access")]
#[test]
fn safe_error_handling_and_got_find() {
    let cfg = HookConfig {
        entry: true,
        flags: ATTACH_FLAGS,
        ..HookConfig::default()
    };
    // SAFETY: Null target is explicitly rejected with -EINVAL before touching memory.
    let Err((h, rc)) = (unsafe { Hook::<UnitHandler>::attach(0, &(), cfg) }) else {
        panic!("null target attach unexpectedly succeeded");
    };
    assert!(h.is_none());
    assert_eq!(rc, -22);

    // SAFETY: Single-threaded test with no concurrent dlopen/dlclose.
    assert!(unsafe { verihook::got_find(c"/nonexistent-verihook-module.so", c"abs") }.is_err());
    assert!(unsafe { verihook::got_find(c"", c"verihook_nonexistent_got_symbol") }.is_err());

    // If a GOT slot is resolvable in the test binary, verify attach_got rejects
    // invalid flags before mutating the slot.
    let slot = unsafe {
        verihook::got_find(c"", c"__cxa_atexit").or_else(|_| verihook::got_find(c"", c"malloc"))
    };
    if let Ok(slot) = slot {
        let bad = HookConfig {
            entry: true,
            flags: u64::MAX,
            ..HookConfig::default()
        };
        // SAFETY: `bad.flags` is rejected by `lifecycle::plan` before touching the slot.
        let Err((h, rc)) = (unsafe { Hook::<UnitHandler>::attach_got(slot, &(), bad) }) else {
            panic!("invalid-flag attach_got unexpectedly succeeded");
        };
        assert!(h.is_none());
        assert_eq!(rc, -22);
    }
}

#[cfg_attr(miri, ignore = "requires native code and loader access")]
#[test]
fn safe_concurrent_control_plane() {
    static SHARED_STATE: ProbeState = ProbeState::new(u64::MAX);
    let cfg = HookConfig {
        entry: true,
        leave: true,
        replace: false,
        flags: ATTACH_FLAGS,
    };

    // Exercise Send + Sync on Hook across threads toggling detach/enable/set_leave.
    // SAFETY: `target_shared` is a valid dedicated test function entry.
    let shared = Arc::new(
        unsafe {
            Hook::<FullHandler, ProbeState>::attach(
                target_shared as *const () as usize,
                &SHARED_STATE,
                cfg,
            )
        }
        .unwrap_or_else(|(_, e)| panic!("shared attach failed: {e}")),
    );
    let mut handles = Vec::new();
    for tid in 0..4usize {
        let h = Arc::clone(&shared);
        handles.push(thread::spawn(move || {
            for iter in 0..10usize {
                let _ = unsafe { h.set_leave((tid + iter) % 2 == 0) };
                let _ = safe_ops::detach(&h);
                let _ = safe_ops::enable(&h);
                assert_eq!(
                    call(target_shared, iter as u64, tid as u64),
                    (iter as u64) * 3 + (tid as u64) + 3 + 6
                );
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let shared = Arc::try_unwrap(shared).ok().expect("unique owner");
    let _ = safe_ops::detach(&shared);
    // SAFETY: All worker threads joined; no thread executes `target_shared`.
    if let Err((_, rc)) = unsafe { shared.reclaim_quiescent() } {
        panic!("shared reclaim failed: {rc}");
    }

    // Exercise concurrent attach/detach/reclaim across distinct targets through the CONTROL lock.
    let targets: [extern "C" fn(u64, u64) -> u64; 4] = [target_c0, target_c1, target_c2, target_c3];
    let mut workers = Vec::new();
    for (i, f) in targets.into_iter().enumerate() {
        workers.push(thread::spawn(move || {
            for _ in 0..8 {
                // SAFETY: Each worker exclusively owns its distinct target function `f`.
                let hook =
                    unsafe { Hook::<UnitHandler>::attach(f as *const () as usize, &(), cfg) }
                        .unwrap_or_else(|(_, e)| panic!("concurrent attach {i} failed: {e}"));
                let _ = call(f, i as u64, 1);
                unsafe { hook.set_leave(false) }.unwrap();
                safe_ops::detach(&hook).unwrap();
                safe_ops::enable(&hook).unwrap();
                safe_ops::detach(&hook).unwrap();
                // SAFETY: No other thread calls `f`; all calls on this thread returned.
                if let Err((_, rc)) = unsafe { hook.reclaim_quiescent() } {
                    panic!("concurrent reclaim {i} failed: {rc}");
                }
            }
        }));
    }
    for w in workers {
        w.join().unwrap();
    }
}

#[cfg(not(target_os = "macos"))]
#[inline(never)]
extern "C" fn stack_args_target(
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    e: u64,
    f: u64,
    g: u64,
    h: u64,
    i: u64,
    j: u64,
) -> u64 {
    std::hint::black_box(
        a.wrapping_add(b)
            .wrapping_add(c)
            .wrapping_add(d)
            .wrapping_add(e)
            .wrapping_add(f)
            .wrapping_add(g.wrapping_mul(10))
            .wrapping_add(h.wrapping_mul(100))
            .wrapping_add(i.wrapping_mul(1000))
            .wrapping_add(j.wrapping_mul(10000)),
    )
}

#[test]
fn stack_args_adversarial_soundness() {
    use verihook::stack_args::register_only;

    // --- x86-64 positive cases ---
    // push rbp; mov rbp, rsp; mov rax, rdi; add rax, rsi; pop rbp; ret
    assert!(register_only(
        &[0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0x5d, 0xc3],
        0,
        false,
    ));
    // endbr64; push rbp; mov rbp, rsp; sub rsp, 16; mov [rbp-8], rdi; mov rax, [rbp-8]; leave; ret
    assert!(register_only(
        &[
            0xf3, 0x0f, 0x1e, 0xfa, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89,
            0x7d, 0xf8, 0x48, 0x8b, 0x45, 0xf8, 0xc9, 0xc3,
        ],
        0,
        false,
    ));
    // glibc malloc non-stack rbp pattern:
    // push r12; push rbp; push rbx; sub rsp, 16; xor ebp, ebp; lea rbp, [rax-0x11];
    // shr rbp, 4; movzx ecx, word ptr [rdx+rbp*2]; lea rdi, [rbp+0x10];
    // lock cmpxchg [rbp], edx; add rsp, 16; pop rbx; pop rbp; pop r12; ret
    assert!(register_only(
        &[
            0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xec, 0x10, 0x31, 0xed, 0x48, 0x8d, 0x68, 0xef,
            0x48, 0xc1, 0xed, 0x04, 0x0f, 0xb7, 0x0c, 0x6a, 0x48, 0x8d, 0x7d, 0x10, 0xf0, 0x0f,
            0xb1, 0x55, 0x00, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0x5d, 0x41, 0x5c, 0xc3,
        ],
        0,
        false,
    ));
    // A direct call can read the caller's stack arguments from inside the callee: fail closed.
    // push rbp; sub rsp, 16; test rdi, rdi; je +5; call +0; add rsp, 16; pop rbp; ret
    assert!(!register_only(
        &[
            0x55, 0x48, 0x83, 0xec, 0x10, 0x48, 0x85, 0xff, 0x74, 0x05, 0xe8, 0x00, 0x00, 0x00,
            0x00, 0x48, 0x83, 0xc4, 0x10, 0x5d, 0xc3,
        ],
        0,
        false,
    ));

    // --- x86-64 adversarial negative cases (ALL must return false) ---
    let x86_bad: &[&[u8]] = &[
        // call +1; ret; mov rax, [rsp+0x10]; ret (callee reads the target's stack argument)
        &[
            0xe8, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x48, 0x8b, 0x44, 0x24, 0x10, 0xc3,
        ],
        // call +2; ud2; mov rax, [rsp+0x10]; ret (call target is never visited)
        &[
            0xe8, 0x02, 0x00, 0x00, 0x00, 0x0f, 0x0b, 0x48, 0x8b, 0x44, 0x24, 0x10, 0xc3,
        ],
        // Direct stack arg read: mov rax, [rsp+8]; ret
        &[0x48, 0x8b, 0x44, 0x24, 0x08, 0xc3],
        // Frame-pointer stack arg read: push rbp; mov rbp, rsp; mov rax, [rbp+16]; pop rbp; ret
        &[0x55, 0x48, 0x89, 0xe5, 0x48, 0x8b, 0x45, 0x10, 0x5d, 0xc3],
        // SP address escape via lea: lea rdi, [rsp-8]; mov rax, [rdi+16]; ret
        &[0x48, 0x8d, 0x7c, 0x24, 0xf8, 0x48, 0x8b, 0x47, 0x10, 0xc3],
        // FP address escape via lea: push rbp; mov rbp, rsp; lea rdi, [rbp-8]; pop rbp; ret
        &[0x55, 0x48, 0x89, 0xe5, 0x48, 0x8d, 0x7d, 0xf8, 0x5d, 0xc3],
        // FP register escape via mov: push rbp; mov rbp, rsp; mov rdi, rbp; pop rbp; ret
        &[0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0xef, 0x5d, 0xc3],
        // Synthetic caller FP escape via mov: mov rax, rbp; ret
        &[0x48, 0x89, 0xe8, 0xc3],
        // Stack reload false FP_NON_STACK: push rbp; mov rbp, [rsp]; mov rax, [rbp+16]; pop rbp; ret
        &[
            0x55, 0x48, 0x8b, 0x2c, 0x24, 0x48, 0x8b, 0x45, 0x10, 0x5d, 0xc3,
        ],
        // Saved synthetic FP read into non-FP register: push rbp; mov rax, [rsp]; pop rbp; ret
        &[0x55, 0x48, 0x8b, 0x04, 0x24, 0x5d, 0xc3],
        // Saved synthetic FP popped into rax: push rbp; pop rax; push rax; pop rbp; ret
        &[0x55, 0x58, 0x50, 0x5d, 0xc3],
        // SIB index register rbp when stack-tracked: push rbp; mov rbp, rsp; mov rax, [rcx+rbp*1+16]; pop rbp; ret
        &[
            0x55, 0x48, 0x89, 0xe5, 0x48, 0x8b, 0x44, 0x29, 0x10, 0x5d, 0xc3,
        ],
        // 16-byte SSE load crossing entry_sp: movups xmm0, [rsp-8]; ret
        &[0x0f, 0x10, 0x44, 0x24, 0xf8, 0xc3],
        // 0x8f /0 pop r/m: push rax; pop qword ptr [rdi]; ret
        &[0x50, 0x8f, 0x07, 0xc3],
        // 0x0f 0xae fxsave (512B) on stack: sub rsp, 32; fxsave [rsp]; add rsp, 32; ret
        &[
            0x48, 0x83, 0xec, 0x20, 0x0f, 0xae, 0x04, 0x24, 0x48, 0x83, 0xc4, 0x20, 0xc3,
        ],
        // 0x0f 0xa0 push fs (untracked SP): push fs; pop rax; ret
        &[0x0f, 0xa0, 0x58, 0xc3],
        // 0x0f 0xcc bswap rsp: bswap rsp; ret
        &[0x48, 0x0f, 0xcc, 0xc3],
        // test synthetic rbp: test rbp, rbp; ret
        &[0x48, 0x85, 0xed, 0xc3],
        // cmp rsp, 0: cmp rsp, 0; ret
        &[0x48, 0x83, 0xfc, 0x00, 0xc3],
        // Partial 8-bit write to bpl leaves upper 56 bits of synthetic rbp: mov bpl, 0; mov rax, [rbp]; ret
        &[0x40, 0xb5, 0x00, 0x48, 0x8b, 0x45, 0x00, 0xc3],
        // Red-zone read after call: push rbp; call +0; mov rax, [rsp-16]; pop rbp; ret
        &[
            0x55, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x44, 0x24, 0xf0, 0x5d, 0xc3,
        ],
        // Segment override on SP: mov rax, fs:[rsp-8]; ret
        &[0x64, 0x48, 0x8b, 0x44, 0x24, 0xf8, 0xc3],
        // X86-1: EVEX compressed disp8*N: sub rsp, 128; vmovdqu64 zmm0, [rsp+128]; add rsp, 128; ret
        &[
            0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x44, 0x24,
            0x02, 0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0xc3,
        ],
        // X86-2: BT memory bit-offset crosses entry_sp: bt qword ptr [rsp-8], rdi; setc al; ret
        &[0x48, 0x0f, 0xa3, 0x7c, 0x24, 0xf8, 0x0f, 0x92, 0xc0, 0xc3],
        // X86-2: BTS/BTR/BTC memory bit-offset
        &[0x48, 0x0f, 0xab, 0x7c, 0x24, 0xf8, 0xc3],
        &[0x48, 0x0f, 0xb3, 0x7c, 0x24, 0xf8, 0xc3],
        &[0x48, 0x0f, 0xbb, 0x7c, 0x24, 0xf8, 0xc3],
        // X86-3: REX.R + 0F C7 /4 (XSAVEC [rsp]) writes >=576B over entry_sp
        &[
            0x48, 0x83, 0xec, 0x40, 0x44, 0x0f, 0xc7, 0x24, 0x24, 0x48, 0x83, 0xc4, 0x40, 0xc3,
        ],
        // Extra-X86: IMUL rbp, [rsp-16], 1 must not promote stack load to fp=2
        &[
            0x48, 0x6b, 0x6c, 0x24, 0xf0, 0x01, 0x48, 0x8b, 0x45, 0x00, 0xc3,
        ],
    ];
    for (idx, code) in x86_bad.iter().enumerate() {
        assert!(
            !register_only(code, 0, false),
            "x86 adversarial case {idx} falsely accepted"
        );
    }

    // --- AArch64 positive cases ---
    let arm_bytes =
        |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() };
    // add x0, x0, x1; ret
    assert!(register_only(
        &arm_bytes(&[0x8b010000, 0xd65f03c0]),
        0,
        true
    ));
    // stp x29, x30, [sp, #-32]!; mov x29, sp; str x0, [sp, #16]; bl +4; ldr x0, [sp, #16]; ldp x29, x30, [sp], #32; ret
    // A direct `bl` callee may read the caller's stack, so fail closed.
    assert!(!register_only(
        &arm_bytes(&[
            0xa9be7bfd, 0x910003fd, 0xf9000be0, 0x94000001, 0xf9400be0, 0xa8c27bfd, 0xd65f03c0,
        ]),
        0,
        true,
    ));
    // Non-stack x29 + load: stp x29, x30, [sp, #-16]!; mov x29, x0; ldr x0, [x29, #16]; ldp x29, x30, [sp], #16; ret
    assert!(register_only(
        &arm_bytes(&[0xa9bf7bfd, 0xaa0003fd, 0xf9400ba0, 0xa8c17bfd, 0xd65f03c0]),
        0,
        true,
    ));
    // csinc + udiv + rbit + ldaddal (valid register/LSE ops)
    assert!(register_only(
        &arm_bytes(&[0x9a820420, 0x9ac20820, 0xdac00020, 0xf8e10000, 0xd65f03c0]),
        0,
        true,
    ));

    // --- AArch64 adversarial negative cases (ALL must return false) ---
    let arm_bad: &[&[u32]] = &[
        // str x30, [sp, #-16]!; bl OUT; ldr x30, [sp], #16; ret; OUT: ldr x0, [sp, #16]; ret
        &[
            0xf81f0ffe, 0x94000003, 0xf84107fe, 0xd65f03c0, 0xf9400be0, 0xd65f03c0,
        ],
        // Direct stack arg read: ldr x0, [sp, #0]; ret
        &[0xf94003e0, 0xd65f03c0],
        // Frame-pointer stack arg read: stp x29, x30, [sp, #-16]!; mov x29, sp; ldr x0, [x29, #16]; ldp x29, x30, [sp], #16; ret
        &[0xa9bf7bfd, 0x910003fd, 0xf9400ba0, 0xa8c17bfd, 0xd65f03c0],
        // SP escape via sub x0, sp, #16: sub x0, sp, #16; ldr x0, [x0, #16]; ret
        &[0xd10043e0, 0xf9400800, 0xd65f03c0],
        // Synthetic x29 escape via mov x0, x29 (orr x0, xzr, x29); ret
        &[0xaa1d03e0, 0xd65f03c0],
        // FP escape via sub x0, x29, #16
        &[0xa9bf7bfd, 0x910003fd, 0xd10043a0, 0xa8c17bfd, 0xd65f03c0],
        // Stack reload false FP_NON_STACK: stp x29, x30, [sp, #-16]!; ldr x29, [sp]; ldr x0, [x29, #16]; ldp x29, x30, [sp], #16; ret
        &[0xa9bf7bfd, 0xf94003fd, 0xf9400ba0, 0xa8c17bfd, 0xd65f03c0],
        // 16-byte LDP X0, X1, [SP, #-8] crossing entry_sp
        &[0xa97f87e0, 0xd65f03c0],
        // 32-byte SIMD LDP Q0, Q1, [SP, #-16] crossing entry_sp
        &[0xad7f87e0, 0xd65f03c0],
        // 16-byte SIMD LDUR Q0, [SP, #-8] crossing entry_sp
        &[0x3cf803e0, 0xd65f03c0],
        // FADD D29, D0, D1 must not promote GPR x29 to FP_NON_STACK
        &[0x1e61281d, 0xf94003a0, 0xd65f03c0],
        // CMP SP, #0 (SUBS XZR, SP, #0) observes SP
        &[0xf10003ff, 0xd65f03c0],
        // CBZ X29, +4 branches on synthetic x29
        &[0xb400003d, 0xd65f03c0],
        // Saved synthetic x29 loaded into x0: stp x29, x30, [sp, #-16]!; ldr x0, [sp]; ldp x29, x30, [sp], #16; ret
        &[0xa9bf7bfd, 0xf94003e0, 0xa8c17bfd, 0xd65f03c0],
        // ARM-1: PRFM [sp] must not clear saved caller x29 slot
        &[
            0xa9bf7bfd, 0xf98003e0, 0xf94003e0, 0xf9400800, 0xa8c17bfd, 0xd65f03c0,
        ],
        // ARM-1: PRFUM [sp] must not clear saved caller x29 slot
        &[
            0xa9bf7bfd, 0xf88003e0, 0xf94003e0, 0xf9400800, 0xa8c17bfd, 0xd65f03c0,
        ],
        // ARM-2: Register-offset store STR X29, [X0, X1] escapes synthetic x29
        &[0xf821681d, 0xf8616800, 0xf9400800, 0xd65f03c0],
        // ARM-3: PRFM (literal) #29 must not promote live stack x29 to fp=2
        &[
            0xa9bf7bfd, 0x910003fd, 0xd800001d, 0xf94013a0, 0xa8c17bfd, 0xd65f03c0,
        ],
        // ARM-4: XPACI X29 must not promote live stack x29 to fp=2
        &[
            0xa9bf7bfd, 0x910003fd, 0xdac143fd, 0xf94013a0, 0xa8c17bfd, 0xd65f03c0,
        ],
        // ARM-4: MTE SUBP X0, SP, X1 escapes SP
        &[0x9ac103e0, 0xd65f03c0],
        // ARM-4: MTE IRG X0, SP, XZR escapes SP
        &[0x9adf13e0, 0xd65f03c0],
        // ARM-5: LSE CASP X0, X1, X28, X29, [X2] escapes implicit X29 via Rt=28
        &[0x48207c5c, 0xf9400440, 0xf9400800, 0xd65f03c0],
        // ARM-5: FEAT_LS64 ST64B X22, [X0] escapes implicit X29 via Rt=22
        &[0xf8209016, 0xd65f03c0],
    ];
    for (idx, words) in arm_bad.iter().enumerate() {
        assert!(
            !register_only(&arm_bytes(words), 0, true),
            "arm64 adversarial case {idx} falsely accepted"
        );
    }
}

#[cfg_attr(miri, ignore = "requires native code and loader access")]
#[test]
fn stack_args_live_fallback() {
    // Live 10-argument target reads 4 stack arguments; auto mode must fall back cleanly.
    static STACK_STATE: ProbeState = ProbeState::new(u64::MAX);
    let cfg = HookConfig {
        entry: true,
        leave: true,
        replace: false,
        flags: ATTACH_FLAGS,
    };
    // SAFETY: `stack_args_target` is a valid dedicated test function entry.
    let hook = unsafe {
        Hook::<FullHandler, ProbeState>::attach(
            stack_args_target as *const () as usize,
            &STACK_STATE,
            cfg,
        )
    }
    .unwrap_or_else(|(_, e)| panic!("stack_args attach failed: {e}"));
    let expected = 1 + 2 + 3 + 4 + 5 + 6 + 70 + 800 + 9000 + 100000;
    let out = std::hint::black_box(stack_args_target(1, 2, 3, 4, 5, 6, 7, 8, 9, 10));
    assert_eq!(out, expected);
    assert_eq!(STACK_STATE.entries.load(Relaxed), 1);
    assert_eq!(STACK_STATE.leaves.load(Relaxed), 1);
    assert_eq!(STACK_STATE.last_retval.load(Relaxed), expected);
    safe_ops::detach(&hook).unwrap();
    // SAFETY: Single-threaded test; all calls returned.
    if let Err((_, rc)) = unsafe { hook.reclaim_quiescent() } {
        panic!("stack_args reclaim failed: {rc}");
    }
}
