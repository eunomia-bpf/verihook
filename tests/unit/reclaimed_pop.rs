use super::*;

fn blank_tls() -> Tls {
    // SAFETY: `Tls` consists of atomics and `Frames` (plain integer arrays), valid when zeroed.
    unsafe { MaybeUninit::zeroed().assume_init() }
}

fn blank_context(sp: usize) -> Context {
    let mut c: Context = unsafe { MaybeUninit::zeroed().assume_init() };
    c.sp = sp as u64;
    c
}

#[test]
fn pop_reclaimed_tls_carrier_resumes_saved_pc_and_restores_carrier() {
    let tls = blank_tls();
    let idx = (registry::CAPACITY - 1) as u16;
    assert!(RETURN_SITES[idx as usize].load(Acquire).is_null());

    let sp = 0x7fff_0000usize;
    let caller_pc = 0x4012_3456usize;
    let prev_carrier = 0xdead_beefusize;
    let b = return_offset(false).1;

    let frames = unsafe { &mut *tls.frames.get() };
    assert!(frames.save(0, idx, sp, caller_pc, prev_carrier, b));
    tls.depth.store(1, Release);

    let mut ctx = blank_context(sp);
    let mut carrier = frames.returns.as_ptr() as u64;
    let mut depth = 1usize;

    let dest = unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, Some(false)) };
    assert_eq!(dest, Some(caller_pc));
    assert_eq!(ctx.sp, sp as u64);
    assert_eq!(carrier, prev_carrier as u64);
    assert_eq!(tls.depth.load(Acquire), 0);
}

#[test]
fn pop_reclaimed_stack_frame_resumes_saved_pc_without_clobbering_carrier() {
    let tls = blank_tls();
    let idx = (registry::CAPACITY - 1) as u16;
    assert!(RETURN_SITES[idx as usize].load(Acquire).is_null());

    let sp = 0x7fff_1000usize;
    let caller_pc = 0x4023_4567usize;
    let unrelated_carrier = 0x1122_3344_5566_7788u64;

    let frames = unsafe { &mut *tls.frames.get() };
    assert!(frames.save(0, idx, sp, caller_pc, 0, 0));
    tls.depth.store(1, Release);

    let mut ctx = blank_context(sp);
    let mut carrier = unrelated_carrier;
    let mut depth = 1usize;

    let dest = unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, Some(true)) };
    assert_eq!(dest, Some(caller_pc));
    assert_eq!(ctx.sp, sp as u64);
    assert_eq!(carrier, unrelated_carrier);
    assert_eq!(tls.depth.load(Acquire), 0);
}

#[test]
fn pop_reclaimed_oob_site_index_is_safe_and_resumes() {
    for idx in [registry::CAPACITY as u16, u16::MAX] {
        let tls = blank_tls();
        let sp = 0x7fff_1400usize;
        let caller_pc = 0x4033_1100usize;
        let frames = unsafe { &mut *tls.frames.get() };
        assert!(frames.save(0, idx, sp, caller_pc, 0, 0));
        tls.depth.store(1, Release);

        let mut ctx = blank_context(sp);
        let mut carrier = 0u64;
        let mut depth = 1usize;
        let dest = unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, Some(true)) };
        assert_eq!(dest, Some(caller_pc));
        assert_eq!(tls.depth.load(Acquire), 0);
    }
}

#[test]
fn pop_reclaimed_return_mode_mismatch_does_not_confuse_stubs() {
    // 1. TLS-carrier return stub (Some(false)) at equal SP with tls_owns == false must PRUNE,
    //    never falsely match as a stack-frame return or jump to caller_pc - bias.
    let tls = blank_tls();
    let idx = (registry::CAPACITY - 1) as u16;
    let sp = 0x7fff_1800usize;
    let caller_pc = 0x4044_2200usize;
    let frames = unsafe { &mut *tls.frames.get() };
    assert!(frames.save(0, idx, sp, caller_pc, 0x1234, return_offset(false).1));
    tls.depth.store(1, Release);

    let mut ctx = blank_context(sp);
    let mut carrier = 0x9999u64; // != &frames.returns[0] => tls_owns == false
    let mut depth = 1usize;
    assert_eq!(
        unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, Some(false)) },
        None
    );
    assert_eq!(depth, 0);
    assert_eq!(tls.depth.load(Acquire), 0);
    assert_eq!(carrier, 0x9999u64);

    // 2. Stack-frame return stub (Some(true)) at equal SP when carrier happens to equal
    //    &frames.returns[0] (tls_owns == true) must still use bias=0 and leave carrier untouched.
    let tls2 = blank_tls();
    let frames2 = unsafe { &mut *tls2.frames.get() };
    assert!(frames2.save(0, idx, sp, caller_pc, 0xaaaa, 0));
    tls2.depth.store(1, Release);

    let mut ctx2 = blank_context(sp);
    let orig_carrier = frames2.returns.as_ptr() as u64;
    let mut carrier2 = orig_carrier;
    let mut depth2 = 1usize;
    let dest2 = unsafe { pop(&tls2, &mut ctx2, &mut carrier2, &mut depth2, Some(true)) };
    assert_eq!(dest2, Some(caller_pc));
    assert_eq!(carrier2, orig_carrier);
    assert_eq!(tls2.depth.load(Acquire), 0);
}

#[test]
fn pop_reclaimed_multiframe_prunes_bypassed_inner_and_resumes_outer() {
    let tls = blank_tls();
    let idx = (registry::CAPACITY - 1) as u16;
    let outer_sp = 0x7fff_3000usize;
    let inner_sp = 0x7fff_2800usize;
    let outer_pc = 0x4055_0000usize;
    let inner_pc = 0x4055_1000usize;
    let prev_carrier = 0xfeed_faceusize;
    let b = return_offset(false).1;

    let frames = unsafe { &mut *tls.frames.get() };
    assert!(frames.save(0, idx, outer_sp, outer_pc, prev_carrier, b));
    assert!(frames.save(1, idx, inner_sp, inner_pc, 0, 0));
    tls.depth.store(2, Release);

    // Return for outer TLS-carrier frame (carrier points at slot 0, sp == outer_sp):
    // must prune inner bypassed frame (slot 1) and resume outer frame (slot 0).
    let mut ctx = blank_context(outer_sp);
    let mut carrier = frames.returns.as_ptr() as u64;
    let mut depth = 2usize;
    let dest = unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, Some(false)) };
    assert_eq!(dest, Some(outer_pc));
    assert_eq!(ctx.sp, outer_sp as u64);
    assert_eq!(carrier, prev_carrier as u64);
    assert_eq!(depth, 1);
    assert_eq!(tls.depth.load(Acquire), 0);
}

#[test]
fn pop_reclaimed_entry_preserves_active_and_tail_call_prunes_bypassed() {
    let idx = (registry::CAPACITY - 1) as u16;
    let outer_sp = 0x7fff_4000usize;
    let inner_sp = 0x7fff_3800usize;

    // 1. Stack-frame / non-owned outer frame: deeper entry keeps; equal-SP & higher-SP prune.
    let tls = blank_tls();
    let frames = unsafe { &mut *tls.frames.get() };
    assert!(frames.save(0, idx, outer_sp, 0x4000_1000, 0, 0));
    tls.depth.store(1, Release);

    let mut ctx = blank_context(inner_sp);
    let mut carrier = 0u64;
    let mut depth = 1usize;
    assert_eq!(
        unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, None) },
        None
    );
    assert_eq!((depth, tls.depth.load(Acquire)), (1, 1));

    ctx.sp = outer_sp as u64; // equal SP without tls_owns => Prune
    assert_eq!(
        unsafe { pop(&tls, &mut ctx, &mut carrier, &mut depth, None) },
        None
    );
    assert_eq!((depth, tls.depth.load(Acquire)), (0, 0));

    // 2. TLS-carrier outer frame (tls_owns == true): deeper entry keeps, equal-SP tail-call keeps,
    //    unwound higher-SP prunes.
    let tls2 = blank_tls();
    let frames2 = unsafe { &mut *tls2.frames.get() };
    assert!(frames2.save(
        0,
        idx,
        outer_sp,
        0x4000_2000,
        0x5555,
        return_offset(false).1
    ));
    tls2.depth.store(1, Release);

    let mut ctx2 = blank_context(inner_sp);
    let mut carrier2 = frames2.returns.as_ptr() as u64;
    let mut depth2 = 1usize;
    assert_eq!(
        unsafe { pop(&tls2, &mut ctx2, &mut carrier2, &mut depth2, None) },
        None
    );
    assert_eq!((depth2, tls2.depth.load(Acquire)), (1, 1));

    ctx2.sp = outer_sp as u64; // equal SP with tls_owns == true (tail call) => Keep
    assert_eq!(
        unsafe { pop(&tls2, &mut ctx2, &mut carrier2, &mut depth2, None) },
        None
    );
    assert_eq!((depth2, tls2.depth.load(Acquire)), (1, 1));

    ctx2.sp = (outer_sp + 0x100) as u64; // unwound above outer_sp => Prune
    assert_eq!(
        unsafe { pop(&tls2, &mut ctx2, &mut carrier2, &mut depth2, None) },
        None
    );
    assert_eq!((depth2, tls2.depth.load(Acquire)), (0, 0));
}
