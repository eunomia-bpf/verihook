#![forbid(unsafe_code)]
//! Transactions borrow the caller's registry guard. Addresses are private
//! registry entries or freshly prepared pages, never decoded public handles.
use crate::{
    abi, got,
    lifecycle::{self, *},
    os_ops::{self, Request, Result},
    patch::{self, Patch},
    return_stack::*,
};

impl From<crate::Error> for i32 {
    fn from(err: crate::Error) -> Self {
        err as i32
    }
}

pub type Bounds = (usize, usize);

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Callbacks<C, P> {
    pub entry: Option<C>,
    pub leave: Option<C>,
    pub replace: Option<C>,
    pub user: P,
    pub flags: u64,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(ih_runtime, derive(Debug))]
pub struct HookConfig {
    pub entry: bool,
    pub leave: bool,
    pub replace: bool,
    pub flags: u64,
}

impl HookConfig {
    pub fn callbacks<C, P>(self, entry: C, leave: C, replace: C, user: P) -> Callbacks<C, P> {
        Callbacks {
            entry: if self.entry { Some(entry) } else { None },
            leave: if self.leave { Some(leave) } else { None },
            replace: if self.replace { Some(replace) } else { None },
            user,
            flags: self.flags,
        }
    }
}

pub trait HookOs {
    type Options;
    type Leave;
    fn prepare(&mut self, at: Bounds, i: u16, p: Plan, o: &Self::Options) -> Result<usize>;
    fn dirty(&mut self);
    fn reserve(&mut self, site: usize, t: usize, slot: usize) -> Result<usize>;
    fn take(&mut self, id: usize) -> Result<usize>;
    fn set_return(&mut self, i: usize, site: usize);
    fn enable(&mut self, site: usize, state: State);
    fn change(&mut self, site: usize, restore: bool) -> Result<i32>;
    fn release(&mut self, site: usize);
    fn check_leave(&mut self, leave: &Self::Leave) -> Result<()>;
    fn set_leave(&mut self, site: usize, leave: Self::Leave);
}

pub fn attach_ops<O: HookOs>(
    os: &mut O,
    opts: &O::Options,
    target: usize,
    got: usize,
    index: usize,
    plan: Plan,
) -> Result<(usize, i32)> {
    let site = os.prepare((target, got), index as u16, plan, opts)?;
    os.dirty();
    // Serialized reserve repeats the same plan. A pending return pins this slot.
    let id = match os.reserve(site, target, got) {
        Ok(id) => id,
        Err(e) => {
            os.release(site);
            return Err(e);
        }
    };
    os.set_return(index, site);
    if got != 0 {
        os.enable(site, State::Enabled);
    }
    let result = os.change(site, false);
    if let Some(state) = lifecycle::published(result.is_ok(), matches!(result, Ok(0))) {
        os.enable(site, state);
        return Ok((id, result.unwrap_or(abi::EIO)));
    }
    os.take(id)?;
    os.set_return(index, 0);
    os.release(site);
    Err(result.err().unwrap_or(abi::EIO))
}

pub fn toggle_ops<O: HookOs>(
    os: &mut O,
    handle: usize,
    site: usize,
    index: usize,
    state: (usize, usize),
    event: Option<Event>,
) -> Result<i32> {
    let next = lifecycle::toggle(state.0, event, state.1)?;
    if next == State::Reclaimed {
        os.dirty();
        checked(os.change(site, true)?)?;
        let reclaimed = os.take(handle)?;
        os.enable(site, next);
        os.set_return(index, 0);
        os.release(reclaimed);
    } else {
        os.enable(site, next);
    }
    Ok(0)
}

/// Return the callback for publication only after the platform accepts it.
pub fn check_leave<O: HookOs>(os: &mut O, leave: O::Leave) -> Result<O::Leave> {
    os.check_leave(&leave)?;
    Ok(leave)
}

pub fn set_leave_ops<O: HookOs>(os: &mut O, site: usize, leave: O::Leave) -> Result<i32> {
    let leave = check_leave(os, leave)?;
    os.set_leave(site, leave);
    Ok(0)
}

pub fn checked(rc: i32) -> Result<()> {
    ensure!(rc >= 0, rc);
    Ok(())
}

pub fn protection(
    (lo, hi): Bounds,
    at: usize,
    len: usize,
    flags: usize,
    page: usize,
) -> Result<Request> {
    let request = (at, len, flags, lo, hi, page);
    os_ops::validate(request).ok_or(abi::EACCES)?;
    Ok(request)
}

pub trait SlotOs {
    fn load(&mut self) -> usize;
    fn exchange(&mut self, from: usize, to: usize) -> bool;
    fn protect(&mut self, request: Request) -> i32;
}

pub fn replace_ops(
    os: &mut impl SlotOs,
    bounds: Bounds,
    at: usize,
    page: usize,
    change: Bounds,
    ro: bool,
    retry: bool,
) -> Result<i32> {
    use got::SlotAction::*;
    let (from, to) = change;
    let rw = protection(bounds, at, 8, abi::RW, page)?;
    let read = protection(bounds, at, 8, abi::READ, page)?;
    match got::slot_action(os.load(), from, to, retry) {
        Reject => Err(abi::EEXIST),
        RestoreOnly => Ok(if ro { os.protect(read) } else { 0 }),
        Exchange => {
            if ro {
                checked(os.protect(rw))?;
            }
            let ok = os.exchange(from, to);
            got::exchange_result(ok, if ro { os.protect(read) } else { 0 })
        }
    }
}

pub trait TextOs {
    fn load_word(&mut self) -> u64;
    fn mask(&mut self) -> Result<u64>;
    fn restore_mask(&mut self, old: u64) -> Result<()>;
    fn commit_text(&mut self, bytes: &[u8], word: Option<u64>, masked: bool) -> Result<i32>;
}

pub fn patch_text_ops<W, O, L>(
    os: &mut impl TextOs,
    bounds: Bounds,
    p: &Patch,
    site: &SiteData<W, O, L>,
    restore: bool,
    arm: bool,
) -> Result<i32> {
    protection(bounds, p.at, p.len, abi::RW, site.page)?;
    let (len, atomic, masked) = patch::publication(p, &site.plan, restore, arm);
    let buf = patch::replacement(p, restore, arm);
    let bytes = buf.get(..len).ok_or(abi::EINVAL)?;
    let word = if atomic {
        let cur = os.load_word();
        Some(patch::qword(p, cur, restore).map_err(|e| e as i32)?)
    } else {
        None
    };
    if !masked {
        return os.commit_text(bytes, word, false);
    }
    // Restore the writer's mask even on failed publication or drain.
    let old = os.mask()?;
    let rc = os.commit_text(bytes, word, true);
    let restored = os.restore_mask(old);
    // Once published, keep the handle even if restoring the mask failed.
    match (rc, restored) {
        (Ok(0), Err(err)) => Ok(err),
        _ => rc,
    }
}

pub trait ReturnOs {
    fn link(&mut self, index: u16, sp: usize) -> Option<(Bounds, usize)>;
}

pub fn resolve_return_pc_ops(
    os: &mut impl ReturnOs,
    frames: &Frames,
    mut pc: usize,
    min_sp: usize,
    cursor: &mut usize,
    limit: usize,
) -> usize {
    let mut cur = if *cursor < limit { *cursor } else { limit };
    let mut hit_sp = None;
    while pc != 0 && cur > 0 {
        cur -= 1;
        let frame = match frames.peek(cur, limit, min_sp, hit_sp) {
            Peek::Skip => continue,
            Peek::Stop => break,
            Peek::Frame(frame) => frame,
        };
        let next = match os.link(frame.site, frame.sp) {
            Some((ret, signed)) => resolve(pc, frame.pc, ret, signed),
            None => None,
        };
        if let Some(next) = next {
            (pc, *cursor, hit_sp) = (next, cur, Some(frame.sp));
        } else if hit_sp.is_some() {
            break;
        }
    }
    pc
}

#[inline(always)]
pub fn reserve_leave_ops(
    frames: &mut Frames,
    depth: usize,
    index: u16,
    sp: usize,
    caller: usize,
    (carrier, bias): Bounds,
) -> Option<usize> {
    let next = reserve_step(depth)?;
    frames.save(depth, index, sp, caller, carrier, bias);
    Some(next)
}

#[inline(always)]
pub fn pop_ops(
    frames: &Frames,
    depth: usize,
    sp: usize,
    saved: usize,
    tls_owns: bool,
    mode: Option<bool>,
    ret: Option<bool>,
) -> Option<(Record, bool, bool)> {
    let stack = pop_mode(mode, ret, tls_owns);
    let returning = ret.is_some();
    let owns = owns_frame(stack, returning, saved, sp, tls_owns);
    let (frame, resume) = frames.top(depth, sp, returning, owns)?;
    Some((frame, resume, stack))
}

#[repr(C)]
pub struct SiteData<W, O, L> {
    pub(crate) enabled: W,
    pub(crate) active: W,
    pub(crate) target: usize,
    pub(crate) code: usize,
    pub(crate) page: usize,
    pub(crate) original: usize,
    pub(crate) got: (usize, bool),
    pub(crate) ret: (usize, usize),
    pub(crate) arm: (bool, bool),
    pub(crate) plan: Plan,
    pub(crate) opts: O,
    pub(crate) leave: L,
    pub(crate) index: u16,
    pub(crate) patch: Option<patch::Patch>,
}

impl<W, O, L> SiteData<W, O, L> {
    pub fn emission(&self, site: u64, entry: u64, machine: u16) -> patch::Page {
        patch::Page {
            base: self.code,
            site,
            target: self.target,
            entry,
            machine,
            got: self.got.0 != 0,
            plan: self.plan,
        }
    }
}

impl abi::Context {
    pub fn set_override(&mut self, value: u64) {
        (self.override_value, self.overridden) = (value, 1);
    }
}

pub fn prepare_ops<W, O, L>(
    (target, code, page): (usize, usize, usize),
    got: (usize, bool),
    ret: Bounds,
    index: u16,
    plan: Plan,
    (enabled, active): (W, W),
    (opts, leave): (O, L),
) -> SiteData<W, O, L> {
    SiteData {
        enabled,
        active,
        target,
        patch: None,
        code,
        original: code + plan.continuation,
        page,
        opts,
        leave,
        index,
        arm: (false, false),
        got,
        ret,
        plan,
    }
}

/// Clamp the code inspected for automatic frame selection to its verified RX mapping.
pub fn frame_window(
    target: usize,
    (start, end): Bounds,
    plan: &Plan,
    got: usize,
) -> Option<Bounds> {
    reject_if!(got != 0 || plan.stack_frame || target < start || target >= end);
    let lo = crate::layout::larger(target.saturating_sub(65536), start);
    let hi = crate::layout::smaller(target.saturating_add(65536), end);
    reject_if!(lo == 0 || lo >= hi);
    Some((lo, hi))
}

/// Validate the slot before querying its mapping or borrowing the atomic word.
pub fn pointer_perms(
    addr: usize,
    perms: impl FnOnce(usize, usize) -> Result<usize>,
) -> Result<bool> {
    ensure!(got::valid_slot(addr), abi::EINVAL);
    abi::slot_write(perms(addr, 8)?).map_err(|e| e as i32)
}

/// The initial encoding may retry with quiescence, then once more without
/// the landing pad. Never query the host for IBT on other retry paths.
pub fn synthesize_ops(
    page: &mut patch::Page,
    bytes: &mut [u8],
    source: &[u8],
    linux: bool,
    mut ibt: impl FnMut() -> bool,
) -> Result<Option<Patch>> {
    for _ in 0usize..3 {
        let result = patch::synthesize(page, bytes, source);
        if !matches!(result, Err(crate::Error::Unsupported)) {
            return result.map_err(|e| e as i32);
        }
        match retry(&page.plan, page.machine, page.got, linux) {
            Retry::Quiesce => page.plan.quiescent_live = true,
            Retry::CheckLanding if patch::has_endbr64(source) && !ibt() => {
                page.plan.overwrite_landing = true;
            }
            _ => break,
        }
    }
    Err(abi::EOPNOTSUPP)
}

/// A pending frame pins its site until finish, even when a newer entry is bypassed.
pub trait PopOs: Sized {
    fn pending(&self, index: u16) -> (Self, Option<bool>, Option<usize>, usize);
    fn finish(&mut self, ctx: &mut abi::Context, resume: Option<usize>);
}

#[inline(always)]
pub fn drain_ops(
    os: &mut impl PopOs,
    frames: &Frames,
    base: usize,
    ctx: &mut abi::Context,
    carrier: &mut u64,
    depth: &mut usize,
    ret: Option<bool>,
) -> Option<usize> {
    let sp = ctx.sp as usize;
    while let Some((idx, saved)) = frames.peek_top(*depth) {
        let owns = carrier_address(base, *depth - 1) == *carrier as usize;
        let (pending, mode, offset, fallback) = os.pending(idx);
        let (frame, resume, stack) = pop_ops(frames, *depth, sp, saved, owns, mode, ret)?;
        // Keep leaves the current adapter untouched.
        *os = pending;
        if resume {
            ctx.sp = frame.sp as u64;
            if !stack {
                *carrier = frame.carrier as u64;
            }
            // A reclaimed site has no stored bias. Recover it from the stub mode.
            let bias = if stack { 0 } else { bias(fallback) };
            let dest = pop_destination(frame.pc, offset, bias);
            os.finish(ctx, Some(dest));
            return Some(dest);
        }
        os.finish(ctx, None);
        *depth -= 1;
    }
    None
}

pub fn target_ops(
    at: usize,
    indirect: bool,
    flags: u64,
    arm: bool,
    perms: impl FnOnce(usize, usize) -> Result<usize>,
    load: impl FnOnce() -> usize,
) -> Result<(usize, usize, Plan)> {
    let (target, slot) = if indirect {
        pointer_perms(at, perms)?;
        (load(), at)
    } else {
        (at, 0)
    };
    ensure!(target != 0, abi::EINVAL);
    Ok((target, slot, lifecycle::plan(target, flags, indirect, arm)?))
}

pub fn preflight_ops(
    (target, slot): Bounds,
    bounds: Bounds,
    perms: impl FnOnce(usize, usize) -> Result<usize>,
    size: impl FnOnce() -> Result<usize>,
) -> Result<(bool, usize)> {
    let relro = slot != 0 && pointer_perms(slot, perms)?;
    let page = os_ops::page_size(size()?)?;
    if slot == 0 {
        protection(bounds, target, 1, abi::RW, page)?;
    }
    Ok((relro, page))
}

pub fn needs_auth(dest: Option<usize>, stack: usize, site: usize) -> bool {
    !abi::is_return(site) && (dest.is_none() || stack != 0)
}

/// Overrides skip the leave query and never reserve a return frame.
#[inline(always)]
pub fn route_decision(
    overridden: u64,
    original: usize,
    leave: impl FnOnce() -> bool,
) -> (Option<usize>, bool) {
    let dest = abi::original(overridden, original);
    (dest, dest.is_some() && leave())
}
