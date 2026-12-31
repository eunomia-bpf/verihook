#![allow(clippy::missing_safety_doc, unsafe_code)]
use crate::{abi, layout, lifecycle, lifecycle::*, patch, registry, return_stack::*, sync};
use atomic::{AtomicRef, AtomicWord, BoundedMutex, MutexGuard};
use core::{arch::global_asm, cell::UnsafeCell, ffi::*, marker::PhantomData, mem::MaybeUninit};
use core::{num::NonZeroUsize, ptr, slice::from_raw_parts, slice::from_raw_parts_mut};

macro_rules! dispatcher {
    ($mode:expr, $($func:ident),*) => {
        abi::select($mode, $($func as *const () as usize),*)
    };
}
// Only for ABI-compatible code pointers with the indicated signature.
macro_rules! function_ptr {
    ($ptr:expr, $ty:ty) => {
        core::mem::transmute::<*mut (), $ty>($ptr)
    };
}
macro_rules! extern_fns {
    ($($func:ident)*) => {
        unsafe extern "C" {
            $(fn $func();)*
        }
    };
}

mod atomic;
#[cfg(target_os = "linux")]
mod got;
#[cfg_attr(target_os = "macos", path = "darwin.rs")]
#[cfg_attr(target_os = "linux", path = "linux.rs")]
mod os;

const ARM: bool = cfg!(target_arch = "aarch64");
const MACHINE: u16 = if ARM { abi::EM_AARCH64 } else { abi::EM_X86_64 };

global_asm!(
    include_str!(concat!(env!("OUT_DIR"), "/dispatch.s")),
    #[cfg(target_os = "macos")]
    dispatch = sym ih_dispatch,
    #[cfg(target_os = "macos")]
    fast_dispatch = sym ih_dispatch_fast,
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    mask = sym atomic::IH_XSAVE_MASK,
);

#[cfg(ih_standalone)]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { ih_unreachable_panic() }
}

pub use crate::abi::Context;
pub use crate::lifecycle::{
    IH_FAST_ABI, IH_HOTPATCH, IH_INT_ONLY, IH_LIVE, IH_QUIESCENT, IH_STACK_FRAME,
};

pub type Callback = unsafe extern "C" fn(*mut Context, Ptr);
type Ptr = *mut c_void;

pub type Options = Callbacks<Callback, Ptr>;

pub type Site = SiteData<AtomicWord, Options, AtomicRef<()>>;

type Name = *const c_char;
type Slot = *mut Ptr;
// Handles encode registry generations. Only the registry can resolve a Site.
type Handle = *mut Site;
use crate::ops::*;
use crate::os_ops::{self, Request, Result};
type LeaveOut<'a> = (&'a mut usize, &'a mut u64, &'a mut [usize; 2]);

const _: () = {
    use core::mem::{offset_of as off, size_of};
    #[cfg(target_arch = "x86_64")]
    assert!(off!(Site, original) == abi::SITE_ORIGINAL_OFFSET);
    assert!(size_of::<Tls>() == TLS_SIZE && registry::CAPACITY <= u16::MAX as usize);
    assert!(off!(Tls, frames) + off!(Frames, saving) == SAVE_GUARD);
    assert!(off!(Frames, previous) - off!(Frames, returns) == PREVIOUS);
};

#[repr(C)]
struct Tls {
    // 0 idle, 1 dispatch bookkeeping, ENTRY_GUARD in entry/replace, caller PC in leave.
    guard: AtomicWord,
    depth: AtomicWord,
    frames: UnsafeCell<Frames>,
}

#[link(name = "c")]
unsafe extern "C" {
    #[cfg(ih_standalone)]
    fn ih_unreachable_panic() -> !;
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    safe fn ih_return_offset() -> usize;
    fn ih_tls_address() -> Ptr;
    #[cfg(target_arch = "x86_64")]
    fn ih_stack_int_enter();
}
extern_fns! {
    ih_entry ih_return ih_override ih_fast_entry ih_fast_return ih_int_entry ih_int_return
    ih_fast_override ih_stack_return ih_stack_enter ih_stack_fast_return ih_stack_int_return ih_stack_fast_enter
}

/// Rust hook handler bound to immutable static state `T`.
///
/// Handlers run on the hooked thread's stack without acquiring the control lock,
/// so callbacks must not invoke control-plane methods re-entrantly while the
/// same thread is already inside a control-plane operation or signal handler.
pub trait Handler<T: Sync + 'static = ()>: 'static {
    fn on_entry(_ctx: &mut Context, _state: &'static T) {}
    fn on_leave(_ctx: &mut Context, _state: &'static T) {}
    fn on_replace(_ctx: &mut Context, _state: &'static T) {}
}
pub use crate::ops::HookConfig;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GotSlot(NonZeroUsize);
pub struct Hook<H: Handler<T>, T: Sync + 'static = ()>(NonZeroUsize, PhantomData<fn(H, T)>);
pub type AttachResult<H, T = ()> = core::result::Result<Hook<H, T>, (Option<Hook<H, T>>, i32)>;

#[allow(unused_mut)]
pub fn strip_pac(mut pc: u64) -> u64 {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("hint #7", inout("x30") pc, options(nomem, nostack, preserves_flags))
    };
    pc
}
impl<H: Handler<T>, T: Sync + 'static> Hook<H, T> {
    unsafe extern "C" fn callback<const K: u8>(ctx_ptr: *mut Context, user: Ptr) {
        // SAFETY: Dispatch lends its context and open registered the static state of type T.
        let (ctx, state) = unsafe { (&mut *ctx_ptr, &*user.cast::<T>()) };
        match K {
            0 => H::on_entry(ctx, state),
            1 => H::on_leave(ctx, state),
            _ => H::on_replace(ctx, state),
        }
    }
    unsafe fn open(at: usize, got: bool, state: &'static T, cfg: HookConfig) -> AttachResult<H, T> {
        let user = ptr::from_ref(state).cast_mut().cast();
        let opts: Options = cfg.callbacks(
            Self::callback::<0>,
            Self::callback::<1>,
            Self::callback::<2>,
            user,
        );
        let mut handle = ptr::null_mut();
        // SAFETY: The caller supplies a live entry or GOT slot and open owns both references.
        let rc = unsafe { attach(at, got, &opts, &mut handle) }.unwrap_or_else(|err| err);
        let hook = NonZeroUsize::new(handle as usize).map(|id| Self(id, PhantomData));
        match rc {
            0 => hook.ok_or((None, abi::EINVAL)),
            _ => Err((hook, rc)),
        }
    }
    /// Attach an inline hook at `target`.
    ///
    /// # Safety
    /// - `target` must be the start of a valid instruction in mapped executable code
    ///   that remains mapped until [`Hook::reclaim_quiescent`] completes.
    /// - Under `IH_QUIESCENT`, no other thread may execute the patch window concurrently;
    ///   under `IH_LIVE`, no foreign `CLONE_VM` or suspended continuation may execute it.
    /// - `Handler` callbacks, [`Context::set_override`] values, and ABI flags
    ///   (`IH_FAST_ABI`, `IH_INT_ONLY`) must match the target's calling convention and
    ///   return type; `leave` must not be used on targets that break normal return-frame
    ///   invariants (such as `setjmp` or `vfork`).
    /// - Do not hook control-plane functions or call control-plane methods re-entrantly
    ///   from a handler running inside a control-plane operation on the same thread.
    pub unsafe fn attach(target: usize, state: &'static T, cfg: HookConfig) -> AttachResult<H, T> {
        unsafe { Self::open(target, false, state, cfg) }
    }
    /// Attach a hook to an eagerly bound GOT function-pointer slot.
    ///
    /// # Safety
    /// - `slot` must still refer to a live, eagerly bound executable function-pointer
    ///   GOT slot (not a `GLOB_DAT` data symbol) whose owning DSO remains loaded until
    ///   [`Hook::reclaim_quiescent`] completes.
    /// - `Handler` callbacks, [`Context::set_override`] values, ABI flags
    ///   (`IH_FAST_ABI`, `IH_INT_ONLY`), `leave` usage, and non-reentrant control-plane
    ///   requirements follow the same contract as [`Hook::attach`].
    pub unsafe fn attach_got(
        slot: GotSlot,
        state: &'static T,
        cfg: HookConfig,
    ) -> AttachResult<H, T> {
        unsafe { Self::open(slot.0.get(), true, state, cfg) }
    }
    pub fn detach(&self) -> Result<()> {
        checked(toggle(self.0.get() as Handle, Some(Event::Disable))?)
    }
    pub fn enable(&self) -> Result<()> {
        checked(toggle(self.0.get() as Handle, Some(Event::Enable))?)
    }
    /// Toggle the return callback.
    ///
    /// # Safety
    /// Same return-frame contract as [`Hook::attach`]: the target must keep normal
    /// return-frame invariants (no `setjmp`/`vfork` targets) while leave is on.
    pub unsafe fn set_leave(&self, on: bool) -> Result<()> {
        let leave_cb = on.then_some(Self::callback::<1> as Callback);
        checked(unsafe { ih_set_leave(self.0.get() as Handle, leave_cb) })
    }
    /// Restore original code and unmap trampoline pages, returning ownership on error.
    ///
    /// # Safety
    /// No thread may be executing the patched window or trampoline page, or hold a
    /// pending return frame through this hook, and the calling thread must not already
    /// hold the non-reentrant control lock.
    pub unsafe fn reclaim_quiescent(self) -> core::result::Result<(), (Self, i32)> {
        checked(unsafe { ih_reclaim_quiescent(self.0.get() as Handle) }).map_err(|err| (self, err))
    }
}
/// Resolve an eagerly bound GOT slot for `symbol` in `module` (Linux ELF only).
///
/// # Safety
/// Caller must serialize concurrent `dlopen`/`dlclose` while this call walks
/// `_r_debug` and mapped ELF headers; the returned [`GotSlot`] is only valid
/// until its owning DSO is unloaded.
pub unsafe fn got_find(module: &CStr, symbol: &CStr) -> Result<GotSlot> {
    let mut slot = ptr::null_mut();
    checked(unsafe { ih_got_find(module.as_ptr(), symbol.as_ptr(), &mut slot) })?;
    let slot = NonZeroUsize::new(slot as usize);
    slot.map(GotSlot).ok_or(abi::EINVAL)
}

// Unified bounded, fork-safe, zero-alloc cold-plane control lock serializing registry and RELRO updates.
static RETURN_SITES: [AtomicRef<Site>; registry::CAPACITY] =
    [const { AtomicRef::new(ptr::null_mut()) }; registry::CAPACITY];
static CONTROL: BoundedMutex<registry::Registry> = BoundedMutex::new(registry::INITIAL);

type SlotGuard = MutexGuard<'static, registry::Registry>;

fn errno(err: crate::Error) -> i32 {
    err as i32
}

fn slots() -> Result<SlotGuard> {
    CONTROL.lock(sync::CONTROL_TIMEOUT_NS)
}

#[no_mangle]
#[cfg_attr(target_os = "linux", link_section = "vh_patch")]
pub unsafe extern "C" fn ih_attach(target: Ptr, opts: *const Options, out: *mut Handle) -> i32 {
    // SAFETY: Forward the caller's target lifetime and input/output pointer contract.
    unsafe { attach(target as usize, false, opts, out) }.unwrap_or_else(|err| err)
}

unsafe fn attach(at: usize, indirect: bool, opts: *const Options, out: *mut Handle) -> Result<i32> {
    let valid = (indirect || at != 0) && !opts.is_null() && !out.is_null();
    ensure!(valid, abi::EINVAL);
    // SAFETY: `out` and `opts` are validated non-null and owned by the caller.
    let (out, opts_ref) = unsafe { (&mut *out.cast::<MaybeUninit<Handle>>(), &*opts) };
    out.write(ptr::null_mut());
    let (target, got) = if indirect {
        pointer_perms(at)?;
        // SAFETY: The caller keeps the checked, aligned slot live.
        let target = unsafe { &*(at as *const AtomicWord) }.load_acquire();
        ensure!(target != 0, abi::EINVAL);
        (target, at)
    } else {
        (at, 0)
    };
    let plan = lifecycle::plan(target, opts_ref.flags, indirect, ARM).map_err(errno)?;
    let mut slots = slots()?;
    let (index, _) = slots.read().plan(target, got).map_err(errno)?;

    let mut tx = HookTx {
        slots: &mut slots,
        active: ptr::null_mut(),
        id: None,
    };
    let (id, rc) = attach_ops(&mut tx, opts_ref, target, got, index, plan)?;
    out.write(id as Handle);
    Ok(rc)
}

fn toggle(handle: Handle, event: Option<Event>) -> Result<i32> {
    let mut slots = slots()?;
    let id = handle as usize;
    let mut tx = HookTx::lookup(&mut slots, id)?;
    let addr = tx.active as usize;
    let site = tx.pinned(addr)?;
    let state = (site.enabled.load_acquire(), site.active.load_acquire());
    let index = site.index as usize;
    toggle_ops(&mut tx, id, addr, index, state, event)
}

// Only lookup and fresh allocation can bind a site. The guard pins it until
// the transaction ends or release consumes the unregistered mapping.
struct HookTx<'a> {
    slots: &'a mut SlotGuard,
    active: Handle,
    id: Option<usize>,
}

impl<'a> HookTx<'a> {
    fn lookup(slots: &'a mut SlotGuard, id: usize) -> Result<Self> {
        let (_, entry) = slots.read().find(id).map_err(errno)?;
        Ok(Self {
            slots,
            active: entry.site as Handle,
            id: Some(id),
        })
    }

    fn pinned(&self, addr: usize) -> Result<&Site> {
        ensure!(self.active as usize == addr, abi::EINVAL);
        // SAFETY: Only the transaction's own live mapping is borrowed.
        unsafe { self.active.as_ref() }.ok_or(abi::EINVAL)
    }
}

impl HookOs for HookTx<'_> {
    type Options = Options;
    type Leave = Option<Callback>;

    fn prepare(&mut self, at: Bounds, index: u16, mut plan: Plan, opts: &Options) -> Result<usize> {
        ensure!(self.active.is_null(), abi::EINVAL);
        let (target, got_slot) = at;
        #[cfg(target_arch = "x86_64")]
        {
            let cpuid = core::arch::x86_64::__cpuid(1);
            // SAFETY: OSXSAVE enables reading XCR0.
            let xcr0 =
                abi::osxsave(cpuid.ecx).then(|| unsafe { core::arch::x86_64::_xgetbv(0) as u32 });
            atomic::publish_xsave(abi::xsave_mask(cpuid.ecx, xcr0.unwrap_or(0)));
        }
        self.check_leave(&opts.leave)?;
        let relro = got_slot != 0 && pointer_perms(got_slot)?;
        let page = page_size()?;
        if got_slot == 0 {
            protection(bounds(), target, 1, abi::RW, page)?;
        }
        let (vm, (code, site, rx)) = (os::vm()?, alloc_site_pages(&plan, page)?);
        auto_frame(target, rx, &mut plan, got_slot);
        let tls = dispatcher!(plan.mode, ih_return, ih_fast_return, ih_int_return);
        let (full, fast, int_only) = (ih_stack_return, ih_stack_fast_return, ih_stack_int_return);
        let frame = dispatcher!(plan.mode, full, fast, int_only);
        let ret = stub(plan.stack_frame, tls, frame, tls_offset());
        let leave = AtomicRef::new(opts.leave.map_or(ptr::null_mut(), |cb| cb as *mut ()));
        let words = (AtomicWord::new(0), AtomicWord::new(0));
        let pages = (target, code, page);
        let got = (got_slot, relro);
        let initial = prepare_ops(pages, got, ret, index, plan, words, (*opts, leave));
        // SAFETY: Both fresh pages are exclusively owned until publication or cleanup.
        let fresh = unsafe { &mut *site.cast::<MaybeUninit<Site>>() }.write(initial);
        self.active = site;
        synthesize(fresh)
            .and_then(|_| {
                let rx = protection(bounds(), code, page, abi::RX, page)?;
                checked(unsafe { vm.protect(rx, abi::RW) })
            })
            .inspect_err(|_| self.release(site as usize))?;
        unsafe { vm.flush(code, code + page) };
        Ok(site as usize)
    }

    fn dirty(&mut self) {
        self.slots.mark_dirty();
    }

    fn reserve(&mut self, site: usize, target: usize, slot: usize) -> Result<usize> {
        let pinned = self.pinned(site)?;
        ensure!(
            self.id.is_none() && (pinned.target, pinned.got.0) == (target, slot),
            abi::EINVAL
        );
        let id = self
            .slots
            .mutate(|r| r.reserve(site, target, slot))
            .map_err(errno)?;
        self.id = Some(id);
        Ok(id)
    }

    fn take(&mut self, id: usize) -> Result<usize> {
        ensure!(self.id == Some(id), abi::EINVAL);
        let site = self.slots.mutate(|r| r.take(id)).map_err(errno)?;
        self.id = None;
        Ok(site)
    }

    fn enable(&mut self, site: usize, state: State) {
        if let Ok(active) = self.pinned(site) {
            active.enabled.store_release(state as usize);
        }
    }

    fn change(&mut self, site: usize, restore: bool) -> Result<i32> {
        change(self.pinned(site)?, restore)
    }

    fn release(&mut self, addr: usize) {
        let Ok(&Site { code, page, .. }) = self.pinned(addr) else {
            return;
        };
        if self.id.is_some() {
            return;
        }
        let site = self.active;
        self.active = ptr::null_mut();
        // SAFETY: Both pages came from alloc_site_pages and all users have released them.
        unsafe {
            os::unmap(code, page);
            os::unmap(site as usize, page);
        }
    }

    fn set_return(&mut self, index: usize, site: usize) {
        let Ok(active) = self.pinned(self.active as usize) else {
            return;
        };
        let value = if self.id.is_some() {
            self.active
        } else {
            ptr::null_mut()
        };
        if index == active.index as usize && site == value as usize {
            if let Some(slot) = RETURN_SITES.get(index) {
                slot.store_release(value);
            }
        }
    }

    fn check_leave(&mut self, _leave: &Option<Callback>) -> Result<()> {
        #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
        if _leave.is_some() {
            return os::check_leave();
        }
        Ok(())
    }

    fn set_leave(&mut self, site: usize, leave: Option<Callback>) {
        let leave_ptr = leave.map_or(ptr::null_mut(), |cb| cb as *mut ());
        if let Ok(active) = self.pinned(site) {
            active.leave.store_release(leave_ptr);
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn ih_detach(handle: Handle) -> i32 {
    toggle(handle, Some(Event::Disable)).unwrap_or_else(|err| err)
}

#[no_mangle]
pub unsafe extern "C" fn ih_enable(handle: Handle) -> i32 {
    toggle(handle, Some(Event::Enable)).unwrap_or_else(|err| err)
}

// Linker boundaries include function tails and padding. Rounding the target
// outwards makes overlap equivalent to rounding the execution range as well.
#[cfg(target_os = "linux")]
global_asm!(
    ".hidden __start_vh_patch, __stop_vh_patch\n.pushsection vh_patch,\"ax\"\n.balign {align}\n.popsection",
    align = const if ARM { 65536 } else { 4096 },
);
unsafe extern "C" {
    #[cfg_attr(target_os = "linux", link_name = "__start_vh_patch")]
    #[cfg_attr(target_os = "macos", link_name = "\x01section$start$__TEXT$__text")]
    static EXEC_LO: u8;
    #[cfg_attr(target_os = "linux", link_name = "__stop_vh_patch")]
    #[cfg_attr(target_os = "macos", link_name = "\x01section$end$__TEXT$__text")]
    static EXEC_HI: u8;
}

fn bounds() -> Bounds {
    (&raw const EXEC_LO as usize, &raw const EXEC_HI as usize)
}
// Err means no code was changed. Ok retains the result of restoring RX.
#[inline(always)]
fn change(site: &Site, restore: bool) -> Result<i32> {
    let Some(patch) = &site.patch else {
        let pair = crate::got::exchange(site.target, site.code, restore);
        // SAFETY: Preparation checked the slot and the attachment pins its mapping.
        return unsafe { replace(site.got.0, pair, site.got.1, restore) };
    };
    let mut text = atomic::Text(site, patch, restore);
    patch_text_ops(&mut text, bounds(), patch, site, restore, ARM)
}

#[no_mangle]
#[cfg_attr(target_os = "linux", link_section = "vh_patch")]
pub unsafe extern "C" fn ih_reclaim_quiescent(handle: Handle) -> i32 {
    toggle(handle, None).unwrap_or_else(|err| err)
}

// Borrow only for this invocation. The assembly accessor selects the current thread.
macro_rules! tls {
    () => {
        unsafe { &*ih_tls_address().cast::<Tls>() }
    };
}

/// Saved caller return PC of the current leave callback, or zero outside one.
pub fn saved_return_pc() -> usize {
    // SAFETY: The assembly accessor returns this thread's static TLS block.
    let tls = tls!();
    saved_pc(tls.guard.load_acquire())
}

#[no_mangle]
pub extern "C" fn ih_saved_return_pc() -> usize {
    saved_return_pc()
}

#[cfg(target_arch = "aarch64")]
macro_rules! pac {
    ($($name:ident $op:literal),+) => {
        $(
            fn $name(mut addr: usize, sp: usize) -> usize {
                // SAFETY: Only PAC-enabled sites use these register-only operations.
                unsafe {
                    core::arch::asm!(".arch_extension pauth", concat!($op, " {0}, {1}"), inout(reg) addr, in(reg) sp, options(nostack, preserves_flags))
                };
                addr
            }
        )+
    };
}
#[cfg(target_arch = "aarch64")]
pac!(sign "pacia", authenticate "autia");

/// Resolve a return-stub PC against the current thread's pending return frames.
/// Outside callbacks, or when `pc` does not match a pending frame at or above
/// `min_sp`, returns `pc` unchanged without updating `cursor`.
pub fn resolve_return_pc(pc: usize, min_sp: usize, cursor: &mut usize) -> usize {
    // SAFETY: Only published frames in this thread's TLS block are inspected.
    let mut tls = tls!();
    let limit = pending_depth(tls.guard.load_acquire(), tls.depth.load_acquire());
    let frames = unsafe { &*tls.frames.get() };
    resolve_return_pc_ops(&mut tls, frames, pc, min_sp, cursor, limit)
}

// A pending frame pins the selected site throughout the borrow.
#[inline(always)]
fn return_site(_tls: &Tls, index: u16) -> Option<&Site> {
    unsafe { RETURN_SITES.get(index as usize)?.load_acquire().as_ref() }
}

fn signed_link(site: &Site, _sp: usize) -> usize {
    #[cfg(target_arch = "aarch64")]
    if site.arm.0 {
        return sign(site.ret.0, abi::sign_sp(site.plan.stack_frame, _sp));
    }
    site.ret.0
}

impl ReturnOs for &Tls {
    fn link(&mut self, index: u16, sp: usize) -> Option<(Bounds, usize)> {
        // SAFETY: The pending frame pins its site while resolving the saved link.
        let site = return_site(self, index)?;
        Some((site.ret, signed_link(site, sp)))
    }
}

#[no_mangle]
pub unsafe extern "C" fn ih_resolve_return_pc(pc: usize, min: usize, cursor: *mut usize) -> usize {
    if !cursor.is_aligned() || cursor.is_null() {
        return pc;
    }
    resolve_return_pc(pc, min, unsafe { &mut *cursor })
}

#[no_mangle]
pub unsafe extern "C" fn ih_set_leave(handle: Handle, leave: Option<Callback>) -> i32 {
    let update = || {
        let mut slots = slots()?;
        let mut tx = HookTx::lookup(&mut slots, handle as usize)?;
        let site = tx.active as usize;
        set_leave_ops(&mut tx, site, leave)
    };
    update().unwrap_or_else(|err| err)
}

fn page_size() -> Result<usize> {
    let page = os::page_size()?;
    ensure!(layout::valid_page(page), abi::EOPNOTSUPP);
    Ok(page)
}

/// Never replace a racing allocation. Reject a different hint even on older
/// Linux kernels that ignore MAP_FIXED_NOREPLACE.
fn map(hint: usize, size: usize, exact: bool) -> Result<usize> {
    let addr = os::map(hint, size, exact)?;
    if abi::accepted_address(addr, hint, exact) {
        return Ok(addr);
    }
    unsafe { os::unmap(addr, size) };
    Err(abi::ENOMEM)
}

fn alloc_site_pages(plan: &Plan, page: usize) -> Result<(usize, Handle, Bounds)> {
    let (candidates, count, rx) = os::candidates(plan.start, plan.window, page)?;
    // SAFETY: Anonymous mappings cannot replace existing pages. Only roll back our own.
    let try_map = |addr| map(addr, page, true).ok();
    let mut gaps = candidates.into_iter().take(count);
    let code = gaps.find_map(try_map).ok_or(abi::ENOMEM)?;
    let unmap_code = |_: &_| unsafe { os::unmap(code, page) };
    let data = map(0, page, false).inspect_err(unmap_code)?;
    Ok((code, data as *mut Site, rx))
}

// Run even when `leave` is initially null so later `ih_set_leave` inherits the safe frame mode.
fn auto_frame(target: usize, rx: Bounds, plan: &mut Plan, got: usize) {
    if let Some((lo, hi)) = frame_window(target, rx, plan, got) {
        // SAFETY: `rx` is a verified RX VMA containing `target`, clamped to non-null `[lo, hi)`.
        let code = unsafe { from_raw_parts(lo as *const u8, hi - lo) };
        plan.stack_frame = crate::stack_args::register_only(code, target - lo, ARM);
    }
}

fn tls_offset() -> usize {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    // SAFETY: The stub only compares unwind provider symbols.
    return ih_return_offset();
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    abi::RETURN_PC
}

fn synthesize(site: &mut Site) -> Result<()> {
    let entry = dispatcher!(site.plan.mode, ih_entry, ih_fast_entry, ih_int_entry);
    let addr = site as *mut Site as u64;
    let page = site.emission(addr, entry as u64, MACHINE);
    // SAFETY: `site.code` is an exclusive RW page of `site.page` bytes; `plan.start..+window` is readable RX text.
    let bytes = unsafe { from_raw_parts_mut(site.code as *mut u8, site.page) };
    let source = unsafe { from_raw_parts(site.plan.start as *const u8, site.plan.window) };
    let res = patch::synthesize(&page, bytes, source).map_err(errno);
    if matches!(res, Err(abi::EOPNOTSUPP)) {
        match retry(&site.plan, MACHINE, page.got, cfg!(target_os = "linux")) {
            Retry::Quiesce => site.plan.quiescent_live = true,
            #[cfg(target_arch = "x86_64")]
            Retry::CheckLanding if patch::has_endbr64(source) && !os::ibt() => {
                site.plan.overwrite_landing = true;
            }
            _ => return Err(abi::EOPNOTSUPP),
        }
        return synthesize(site);
    }
    site.patch = res?;
    // Keep the original attribute even across retries of a failed RX restore.
    #[cfg(target_arch = "aarch64")]
    if let Some(patch) = &site.patch {
        #[cfg(target_os = "linux")]
        {
            site.arm.1 = os::bti(patch.at)?;
        }
        site.arm.0 = patch.pac && os::pac()?;
    }
    Ok(())
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_os = "linux", no_mangle)]
unsafe extern "C" fn ih_dispatch(site: *mut Site, raw_regs: *mut [u64; 16]) -> usize {
    let sp = raw_regs as usize + abi::FRAME_X86;
    let (mut storage, mut sf) = (MaybeUninit::uninit(), [0; 2]);
    // SAFETY: The entry stub lends its saved register frame for this dispatch.
    let (ctx, regs) = (context(&mut storage), unsafe { &mut *raw_regs });
    // TLS-carrier ih_return enters with rsp = entry_sp + 8; ih_stack_return pops rbp to entry_sp.
    abi::intel_context(ctx, *regs, sp as u64, site.is_null());
    let carrier = &mut regs[abi::X86_CARRIER];
    let dest = unsafe { route(site, ctx, sp as *mut usize, carrier, &mut sf) };
    let Some(dest) = dest else {
        regs[abi::X86_RESULT] = ctx.override_value;
        return ih_override as *const () as usize;
    };
    if abi::is_stack_return(site as usize) {
        return ih_override as *const () as usize;
    }
    if sf[0] != 0 {
        // SAFETY: `[sp - 24..sp)` lies inside the 128-byte SysV red zone reserved by `ih_entry`.
        unsafe { ((sp - 24) as *mut [usize; 3]).write([sf[0], sf[1], regs[9] as usize]) };
        regs[9] = (sp - 8) as u64;
        return ih_stack_enter as *const () as usize;
    }
    dest
}

#[inline(always)]
fn snapshot(dst: &mut u64, value: u64) {
    // SAFETY: The register snapshot owns this aligned word.
    unsafe { ptr::write_volatile(dst, value) }
}

// Volatile writes keep the integer path independent of SIMD and host memset.
#[inline(always)]
fn context(storage: &mut MaybeUninit<Context>) -> &mut Context {
    // SAFETY: Context consists entirely of aligned u64 words, all initialized below.
    let words = storage.as_mut_ptr().cast::<u64>();
    (0..size_of::<Context>() / 8).for_each(|idx| unsafe { ptr::write_volatile(words.add(idx), 0) });
    unsafe { storage.assume_init_mut() }
}

#[cfg_attr(target_os = "linux", no_mangle)]
unsafe extern "C" fn ih_dispatch_fast(
    site: *mut Site,
    raw_regs: *mut u64,
    mut carrier: u64,
    fp: u64,
    #[cfg(target_arch = "aarch64")] out: *mut [usize; 2],
) -> abi::Transfer {
    let (mut storage, mut sf) = (MaybeUninit::uninit(), [0usize; 2]);
    let ctx = context(&mut storage);
    let is_entry = !abi::is_return(site as usize);
    let sr = abi::is_stack_return(site as usize);
    // SAFETY: Only entries carry a live site. Return stubs pass a sentinel.
    let mode = if is_entry {
        unsafe { (*site).plan.mode }
    } else {
        0
    };
    let vec = ARM && mode == IH_FAST_ABI;
    let (arg_count, index, _) = abi::fast_frame(ARM, is_entry, vec);
    let sp = raw_regs as usize + abi::fast_sp_offset(ARM, is_entry, vec, sr);
    let ret = raw_regs.wrapping_add(abi::FAST_LINK).cast();
    let ((fp_r, sp_r), result) = (abi::fast_gpr(ARM), raw_regs.wrapping_add(index));
    // SAFETY: The stub saves the argument prefix and result word selected by fast_frame.
    for (idx, arg) in ctx.args.iter_mut().take(arg_count).enumerate() {
        snapshot(arg, unsafe { *raw_regs.add(idx) });
    }
    (ctx.sp, ctx.retval) = (sp as u64, unsafe { *result });
    snapshot(&mut ctx.gpr[fp_r], fp);
    snapshot(&mut ctx.gpr[sp_r], sp as u64);
    let routed = unsafe { route(site, ctx, ret, &mut carrier, &mut sf) };
    #[cfg(target_arch = "aarch64")]
    if (routed.is_none() || sf[0] != 0) && unsafe { (*site).arm.0 } {
        unsafe { *ret = authenticate(*ret, sp) };
    }
    let mut dest = routed.unwrap_or_else(|| {
        unsafe { *result = ctx.override_value };
        ih_fast_override as *const () as usize
    });
    #[cfg(target_arch = "x86_64")]
    if sf[0] != 0 {
        // SAFETY: `[sp - 8]` is the alignment slot reserved by `ih_fast_entry`/`ih_int_entry`.
        unsafe { ((sp - 8) as *mut usize).write(sf[0]) };
        let fast = ih_stack_fast_enter;
        dest = dispatcher!(mode, fast, fast, ih_stack_int_enter);
    }
    #[cfg(target_arch = "aarch64")]
    if sf[0] != 0 {
        // SAFETY: `out` points to the 16-byte stack scratch slot in `ih_bridge`.
        unsafe { out.write(sf) };
        dest = ih_stack_fast_enter as *const () as usize;
    }
    abi::Transfer { dest, carrier }
}

#[inline(always)]
fn invoke(tls: &Tls, site: &Site, ctx: &mut Context, cb: Option<Callback>, guard: usize) {
    if let Some(cb) = cb {
        tls.guard.store_release(guard);
        // SAFETY: The active site pins the callback and bound user data through the call.
        unsafe { cb(ctx, site.opts.user) };
        tls.guard.store_release(1);
    }
}

#[inline(always)]
fn pop(
    tls: &Tls,
    ctx: &mut Context,
    carrier: &mut u64,
    depth: &mut usize,
    ret_mode: Option<bool>,
) -> Option<usize> {
    // SAFETY: `tls.guard` is held exclusively on the current thread during `pop`.
    let frames = unsafe { &*tls.frames.get() };
    let sp = ctx.sp as usize;
    let base = frames.returns.as_ptr() as usize;
    while let Some((idx, saved)) = frames.peek_top(*depth) {
        // Reclaimed sites clear `RETURN_SITES[idx]`; fall back to the saved return PC.
        // SAFETY: Pending frames pin live sites until the active count is released.
        let site = return_site(tls, idx);
        let tls_owns = carrier_address(base, *depth - 1) == *carrier as usize;
        let mode = site.map(|entry| entry.plan.stack_frame);
        let (frame, resume, stack_frame) =
            pop_ops(frames, *depth, sp, saved, tls_owns, mode, ret_mode)?;
        let fallback = if stack_frame { 0 } else { bias(tls_offset()) };
        let destination = pop_destination(frame.pc, site.map(|s| s.ret.1), fallback);
        if resume {
            ctx.sp = frame.sp as u64;
            if !stack_frame {
                *carrier = frame.carrier as u64;
            }
            if let Some(site) = site {
                ctx.ip = site.target as u64;
                // SAFETY: `site.leave` only ever stores null or a `Callback` pointer.
                let leave = site.leave.load_acquire();
                let cb = unsafe { function_ptr!(leave, Option<Callback>) };
                invoke(tls, site, ctx, cb, destination.max(1));
            }
        }
        tls.depth.decrement_bounded();
        if let Some(site) = site {
            site.active.fetch_sub_release(1);
        }
        if resume {
            return Some(destination);
        }
        *depth -= 1;
    }
    None
}

#[inline(always)]
fn reserve_leave(tls: &Tls, site: &Site, depth: usize, sp: usize, out: LeaveOut<'_>) -> Option<()> {
    let (ret_slot, carrier, sf) = out;
    let stub = signed_link(site, sp);
    let caller = *ret_slot;
    #[cfg(target_arch = "aarch64")]
    let caller = if site.arm.0 {
        authenticate(caller, sp)
    } else {
        caller
    };
    // SAFETY: The dispatch guard excludes nested saves. End the borrow before publishing depth.
    let frames = unsafe { &mut *tls.frames.get() };
    let saved = (*carrier as usize, site.ret.1);
    let next = reserve_leave_ops(frames, depth, site.index, sp, caller, saved)?;
    let base = frames.returns.as_ptr() as usize;
    tls.depth.store_release(next);
    if site.plan.stack_frame {
        *sf = [site.original, stub];
    } else {
        *carrier = carrier_address(base, depth) as u64;
        *ret_slot = stub;
    }
    Some(())
}

#[inline(always)]
unsafe fn route(
    site_ptr: *mut Site,
    ctx: &mut Context,
    ret_slot: *mut usize,
    carrier: &mut u64,
    sf: &mut [usize; 2],
) -> Option<usize> {
    // SAFETY: The stub uses the current thread's TLS and passes a live site on entry.
    let tls = tls!();
    // Publish the guard before inspecting or reserving a TLS frame. An
    // interrupt must never inspect a partially initialized reservation.
    let (guard, _reset) = tls.guard.enter();
    let ret_mode = abi::return_mode(site_ptr as usize);
    // Return stubs pass sentinels, never addresses.
    let entry = ret_mode.is_none().then(|| unsafe { &*site_ptr });
    if let Some(site) = entry.filter(|s| !enter(s.enabled.load_acquire(), guard)) {
        return Some(site.original);
    }
    let entry_sp = ctx.sp as usize;
    let mut depth = tls.depth.load_acquire();
    let dest = pop(tls, ctx, carrier, &mut depth, ret_mode);
    // SAFETY: A return stub resumes via pop. Only entries continue to callbacks.
    let Some(site) = entry else { return dest };
    site.active.fetch_add_acq_rel(1);
    ctx.ip = site.target as u64;
    invoke(tls, site, ctx, site.opts.entry, ENTRY_GUARD);
    invoke(tls, site, ctx, site.opts.replace, ENTRY_GUARD);
    let original = abi::original(ctx.overridden, site.original);
    let returning = original.is_some() && !site.leave.load_acquire().is_null();
    // SAFETY: Only an entry with leave enabled borrows the stub's saved link slot.
    if returning {
        let out = (unsafe { &mut *ret_slot }, carrier, sf);
        if reserve_leave(tls, site, depth, entry_sp, out).is_some() {
            return original;
        }
    }
    site.active.fetch_sub_release(1);
    original
}

#[cfg(target_arch = "aarch64")]
#[cfg_attr(target_os = "linux", no_mangle)]
unsafe extern "C" fn ih_dispatch(site: *mut Site, raw_regs: *mut abi::Registers) -> abi::Transfer {
    let sp = raw_regs as usize + abi::FRAME_ARM;
    let (mut storage, mut sf) = (MaybeUninit::uninit(), [0; 2]);
    // SAFETY: The entry stub lends its saved register frame for this dispatch.
    let (regs, ctx) = (unsafe { &mut *raw_regs }, context(&mut storage));
    // Keep snapshots independent of host memcpy, which may itself be hooked.
    // SAFETY: Both register prefixes fit their respective context arrays.
    (0..31).for_each(|idx| snapshot(&mut ctx.gpr[idx], regs.x[idx]));
    (0..8).for_each(|idx| snapshot(&mut ctx.args[idx], regs.x[idx]));
    let sp_words = sp as *const u64;
    (ctx.retval, ctx.sp, ctx.flags) = (regs.x[0], sp as u64, regs.flags);
    // SAFETY: Per-site entry stub spilled original x16/x17 at `[sp - 32]` and `[sp - 24]`.
    (ctx.gpr[16], ctx.gpr[17]) = unsafe { (*sp_words.sub(4), *sp_words.sub(3)) };
    ctx.gpr[31] = sp as u64;
    let link = regs.x.as_mut_ptr().wrapping_add(abi::ARM_LINK).cast();
    let dest = unsafe { route(site, ctx, link, &mut regs.x[abi::ARM_CARRIER], &mut sf) };
    if (dest.is_none() || sf[0] != 0) && unsafe { (*site).arm.0 } {
        regs.x[30] = authenticate(regs.x[30] as usize, sp) as u64;
    }
    let (ov, mut carrier) = (ih_override as *const () as usize, 0);
    let dest = match dest {
        None => {
            regs.x[0] = ctx.override_value;
            ov
        }
        Some(target_pc) if abi::is_return(site as usize) => {
            regs.x[30] = target_pc as u64;
            ov
        }
        Some(_) if sf[0] != 0 => {
            // SAFETY: `[sp - 16]` is the unused stub x30 spill slot above `ih_entry`'s frame.
            unsafe { ((sp - 16) as *mut usize).write(sf[0]) };
            carrier = sf[1] as u64;
            ih_stack_enter as *const () as usize
        }
        Some(target_pc) => target_pc,
    };
    abi::Transfer { dest, carrier }
}

/// Exact dlpi_name filter; empty string selects the main executable.
#[no_mangle]
pub unsafe extern "C" fn ih_got_find(module: Name, name: Name, out: *mut Slot) -> i32 {
    if module.is_null() || name.is_null() || out.is_null() {
        return abi::EINVAL;
    }
    unsafe { *out = ptr::null_mut() };
    #[cfg(target_os = "linux")]
    return unsafe { got::find(module, name, out) };
    #[cfg(target_os = "macos")]
    return crate::got::DARWIN_FIND;
}

#[no_mangle]
pub unsafe extern "C" fn ih_got_attach(slot: Slot, opts: *const Options, out: *mut Handle) -> i32 {
    // SAFETY: Forward the caller's slot and pointer lifetime contract.
    unsafe { attach(slot as usize, true, opts, out) }.unwrap_or_else(|err| err)
}

/// Cold-plane pointer substitution for an embedding-resolved GOT/data slot.
/// Replacement and original functions are owned by the embedding application.
#[no_mangle]
pub unsafe extern "C" fn ih_pointer_replace(slot: Slot, from: Ptr, to: Ptr) -> i32 {
    // SAFETY: The caller retains the slot and both callees through the checked exchange.
    let go = |ro| unsafe { replace(slot as usize, (from as usize, to as usize), ro, false) };
    let res = slots().and_then(|_guard| pointer_perms(slot as usize).and_then(go));
    res.unwrap_or_else(|err| err)
}

fn pointer_perms(addr: usize) -> Result<bool> {
    ensure!(crate::got::valid_slot(addr), abi::EINVAL);
    abi::slot_write(os::perms(addr, 8)?).map_err(errno)
}

unsafe fn replace(at: usize, pair: (usize, usize), ro: bool, retry: bool) -> Result<i32> {
    // SAFETY: Caller validated `at` via `pointer_perms` as an aligned, mapped slot.
    let (page, vm) = (page_size()?, os::vm()?);

    let slot = unsafe { &*(at as *const AtomicWord) };
    replace_ops(&mut (slot, vm), bounds(), at, page, pair, ro, retry)
}

impl SlotOs for (&AtomicWord, os::Vm) {
    fn load(&mut self) -> usize {
        self.0.load_acquire()
    }

    fn exchange(&mut self, from: usize, to: usize) -> bool {
        self.0.exchange(from, to)
    }

    fn protect(&mut self, req: Request) -> i32 {
        // SAFETY: Both requests cover only the caller's validated slot.
        unsafe { self.1.protect(req, abi::READ) }
    }
}

#[cfg(all(test, not(miri)))]
#[path = "../../tests/unit/reclaimed_pop.rs"]
mod reclaimed_pop_tests;
