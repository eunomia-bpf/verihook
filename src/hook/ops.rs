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

pub type Bounds = (usize, usize);

pub trait HookOs {
    type Guard;
    type Options;
    type Leave;
    fn prepare(&mut self, t: usize, g: usize, i: u16, p: Plan, o: &Self::Options) -> Result<usize>;
    fn dirty(&mut self, g: &mut Self::Guard);
    fn reserve(&mut self, g: &mut Self::Guard, site: usize, t: usize, slot: usize)
        -> Result<usize>;
    fn take(&mut self, g: &mut Self::Guard, id: usize) -> Result<usize>;
    fn set_return(&mut self, i: usize, site: usize);
    fn enable(&mut self, site: usize, state: State);
    fn change(&mut self, site: usize, restore: bool) -> Result<i32>;
    fn release(&mut self, site: usize);
    fn check_leave(&mut self, leave: &Self::Leave) -> Result<()>;
    fn set_leave(&mut self, site: usize, leave: Self::Leave);
}

pub fn attach_ops<O: HookOs>(
    os: &mut O,
    guard: &mut O::Guard,
    opts: &O::Options,
    target: usize,
    got: usize,
    index: usize,
    plan: Plan,
) -> Result<(usize, i32)> {
    let site = os.prepare(target, got, index as u16, plan, opts)?;
    os.dirty(guard);
    // Serialized reserve repeats the same plan. A pending return pins this slot.
    let id = match os.reserve(guard, site, target, got) {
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
    os.take(guard, id)?;
    os.set_return(index, 0);
    os.release(site);
    Err(match result {
        Err(e) => e,
        Ok(_) => abi::EIO,
    })
}

pub fn toggle_ops<O: HookOs>(
    os: &mut O,
    guard: &mut O::Guard,
    handle: usize,
    site: usize,
    index: usize,
    state: (usize, usize),
    event: Option<Event>,
) -> Result<i32> {
    let next = lifecycle::toggle(state.0, event, state.1)?;
    if next == State::Reclaimed {
        os.dirty(guard);
        checked(os.change(site, true)?)?;
        let reclaimed = os.take(guard, handle)?;
        os.enable(site, next);
        os.set_return(index, 0);
        os.release(reclaimed);
    } else {
        os.enable(site, next);
    }
    Ok(0)
}

pub fn set_leave_ops<O: HookOs>(os: &mut O, site: usize, leave: O::Leave) -> Result<i32> {
    os.check_leave(&leave)?;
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
    fn load_word(&mut self, at: usize) -> u64;
    fn commit_text(
        &mut self,
        patch: &Patch,
        bytes: &[u8],
        word: Option<u64>,
        restore: bool,
        masked: bool,
    ) -> Result<i32>;
}

pub fn patch_text_ops(
    os: &mut impl TextOs,
    bounds: Bounds,
    p: &Patch,
    page: usize,
    plan: &Plan,
    restore: bool,
    arm: bool,
) -> Result<i32> {
    protection(bounds, p.at, p.len, abi::RW, page)?;
    let (len, atomic, masked) = patch::publication(p, plan, restore, arm);
    let buf = patch::replacement(p, restore, arm);
    let bytes = buf.get(..len).ok_or(abi::EINVAL)?;
    let word = if atomic {
        let cur = os.load_word(p.at & !7);
        match patch::qword(p, cur, restore) {
            Ok(word) => Some(word),
            Err(e) => return Err(e as i32),
        }
    } else {
        None
    };
    os.commit_text(p, bytes, word, restore, masked)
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
