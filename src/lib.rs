#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#![allow(clippy::missing_safety_doc, unsafe_code)]
//! Raw in-process callbacks. Serialize control operations. Keep target mappings,
//! callbacks and user data alive until quiescent reclamation. Never dereference
//! a site handle. Retain a non-null handle even when attachment returns an error.
//! See the [integration contract].
//!
//! [integration contract]:
//!     https://github.com/eunomia-bpf/verihook/blob/main/docs/bpftime-integration.md
use core::{arch::global_asm, cell::UnsafeCell, ffi::*, marker::PhantomData, mem::MaybeUninit};
use core::{num::NonZeroUsize, ptr, slice::from_raw_parts, slice::from_raw_parts_mut};
use engine::{
    abi, layout, lifecycle, lifecycle::*, patch, registry, return_stack::*, sync as sync_model,
};
#[cfg(target_arch = "x86_64")]
use sync::AtomicU32Cell;
use sync::{
    patch_atomics, seq_cst_fence, AtomicRef, AtomicWord, BoundedDepth, BoundedMutex, MutexGuard,
    ReentrantGuard,
};
pub mod engine;

// Keep validation ahead of publication and preserve the original errno.
macro_rules! ensure {
    ($ok:expr, $err:expr) => {
        if !$ok {
            return Err($err);
        }
    };
}
macro_rules! dispatcher {
    ($mode:expr, $($func:ident),*) => { abi::select($mode, $($func as *const () as usize),*) };
}
// Only for ABI-compatible code pointers with the indicated signature.
macro_rules! function_ptr {
    ($ptr:expr, $ty:ty) => {
        core::mem::transmute::<*mut (), $ty>($ptr)
    };
}
macro_rules! extern_fns {
    ($($func:ident)*) => { unsafe extern "C" { $(fn $func();)* } };
}

#[cfg(target_os = "linux")]
mod got;
#[cfg_attr(target_os = "macos", path = "darwin.rs")]
#[cfg_attr(target_os = "linux", path = "linux.rs")]
mod os;
mod sync;

const ARM: bool = cfg!(target_arch = "aarch64");
const MACHINE: u16 = if ARM { abi::EM_AARCH64 } else { abi::EM_X86_64 };

global_asm!(
    include_str!(concat!(env!("OUT_DIR"), "/dispatch.s")),
    #[cfg(target_os = "macos")]
    dispatch = sym ih_dispatch,
    #[cfg(target_os = "macos")]
    fast_dispatch = sym ih_dispatch_fast,
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    mask = sym IH_XSAVE_MASK,
);

#[cfg(ih_standalone)]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { ih_unreachable_panic() }
}

pub use engine::lifecycle::{
    IH_FAST_ABI, IH_HOTPATCH, IH_INT_ONLY, IH_LIVE, IH_QUIESCENT, IH_STACK_FRAME,
};
pub use engine::{abi::Context, x86};

pub type Callback = unsafe extern "C" fn(*mut Context, Ptr);
type Ptr = *mut c_void;

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Options {
    pub entry: Option<Callback>,
    pub leave: Option<Callback>,
    pub replace: Option<Callback>,
    pub user: Ptr,
    pub flags: u64,
}

#[repr(C)]
pub struct Site {
    enabled: AtomicWord,
    active: AtomicWord,
    target: usize,
    code: usize,
    page: usize,
    original: usize,
    got: (usize, bool),
    ret: (usize, usize),
    arm: (bool, bool),
    plan: Plan,
    opts: Options,
    leave: AtomicRef<()>,
    index: u16,
    patch: Option<patch::Patch>,
}

type Slot = *mut Ptr;
// Handles encode registry generations. Only the registry can resolve a Site.
type Handle = *mut Site;
type Result<T> = core::result::Result<T, i32>;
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
    guard: ReentrantGuard,
    depth: BoundedDepth,
    frames: UnsafeCell<Frames>,
}

#[link(name = "c")]
unsafe extern "C" {
    #[cfg(ih_standalone)]
    fn ih_unreachable_panic() -> !;
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    fn ih_return_offset() -> usize;
    fn ih_tls_address() -> Ptr;
    #[cfg(target_arch = "x86_64")]
    fn ih_stack_int_enter();
}
extern_fns! {
    ih_entry ih_return ih_override ih_fast_entry ih_fast_return ih_int_entry ih_int_return
    ih_fast_override ih_stack_return ih_stack_enter ih_stack_fast_return ih_stack_int_return ih_stack_fast_enter
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_os = "linux", no_mangle)]
static IH_XSAVE_MASK: AtomicU32Cell = AtomicU32Cell::new(0);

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
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct HookConfig {
    pub entry: bool,
    pub leave: bool,
    pub replace: bool,
    pub flags: u64,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GotSlot(NonZeroUsize);
pub struct Hook<H: Handler<T>, T: Sync + 'static = ()>(NonZeroUsize, PhantomData<fn(H, T)>);
pub type AttachResult<H, T = ()> = core::result::Result<Hook<H, T>, (Option<Hook<H, T>>, i32)>;

impl Context {
    pub fn set_override(&mut self, value: u64) {
        (self.override_value, self.overridden) = (value, 1);
    }
}
#[allow(unused_mut)]
pub fn strip_pac(mut pc: u64) -> u64 {
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("hint #7", inout("x30") pc, options(nomem, nostack, preserves_flags))
    };
    pc
}
unsafe extern "C" fn callback_trampoline<H: Handler<T>, T: Sync + 'static, const K: u8>(
    ctx_ptr: *mut Context,
    user: Ptr,
) {
    // SAFETY: Dispatch lends its context and open registered the static state of type T.
    let (ctx, state) = unsafe { (&mut *ctx_ptr, &*user.cast::<T>()) };
    match K {
        0 => H::on_entry(ctx, state),
        1 => H::on_leave(ctx, state),
        _ => H::on_replace(ctx, state),
    }
}
impl<H: Handler<T>, T: Sync + 'static> Hook<H, T> {
    fn open(
        state: &'static T,
        cfg: HookConfig,
        attach: impl FnOnce(&Options, &mut Handle) -> i32,
    ) -> AttachResult<H, T> {
        let opts = Options {
            entry: cfg
                .entry
                .then_some(callback_trampoline::<H, T, 0> as Callback),
            leave: cfg
                .leave
                .then_some(callback_trampoline::<H, T, 1> as Callback),
            replace: cfg
                .replace
                .then_some(callback_trampoline::<H, T, 2> as Callback),
            user: ptr::from_ref(state).cast_mut().cast(),
            flags: cfg.flags,
        };
        let mut handle = ptr::null_mut();
        let rc = attach(&opts, &mut handle);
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
        // SAFETY: The caller supplies live code and open supplies both references.
        Self::open(state, cfg, |opts, out| unsafe {
            ih_attach(target as Ptr, opts, out)
        })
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
        // SAFETY: The caller keeps the slot live and open supplies both references.
        Self::open(state, cfg, |opts, out| unsafe {
            ih_got_attach(slot.0.get() as Slot, opts, out)
        })
    }
    pub fn detach(&self) -> Result<()> {
        checked(unsafe { ih_detach(self.0.get() as Handle) })
    }
    pub fn enable(&self) -> Result<()> {
        checked(unsafe { ih_enable(self.0.get() as Handle) })
    }
    /// Toggle the return callback.
    ///
    /// # Safety
    /// Same return-frame contract as [`Hook::attach`]: the target must keep normal
    /// return-frame invariants (no `setjmp`/`vfork` targets) while leave is on.
    pub unsafe fn set_leave(&self, on: bool) -> Result<()> {
        let leave_cb = on.then_some(callback_trampoline::<H, T, 1> as Callback);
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

fn slots() -> Result<SlotGuard> {
    CONTROL.lock(sync_model::CONTROL_TIMEOUT_NS)
}

fn set_return(index: usize, site: *mut Site) {
    if let Some(slot) = RETURN_SITES.get(index) {
        slot.store_release(site);
    }
}

#[no_mangle]
#[cfg_attr(target_os = "linux", link_section = "vh_patch")]
pub unsafe extern "C" fn ih_attach(target: Ptr, opts: *const Options, out: *mut Handle) -> i32 {
    // SAFETY: Forward the caller's target lifetime and input/output pointer contract.
    unsafe { attach(target as usize, 0, opts, out) }.unwrap_or_else(|err| err)
}

unsafe fn attach(target: usize, got: usize, opts: *const Options, out: *mut Handle) -> Result<i32> {
    let valid = target != 0 && !opts.is_null() && !out.is_null();
    ensure!(valid, abi::EINVAL);
    // SAFETY: `out` and `opts` are validated non-null and owned by the caller.
    unsafe { *out = ptr::null_mut() };
    let opts_ref = unsafe { &*opts };
    let plan = lifecycle::plan(target, opts_ref.flags, got != 0, ARM).map_err(errno)?;
    let mut slots = slots()?;
    let (index, _) = slots.read().plan(target, got).map_err(errno)?;
    let site_ptr = prepare(target, opts_ref, got, plan)?;
    // SAFETY: A failed reservation leaves both pages unpublished.
    let drop_site = |_: &_| unsafe { release(site_ptr) };
    slots.mark_dirty();
    let id = slots.mutate(|reg| reg.reserve(site_ptr as usize, target, got));
    let id = id.inspect_err(drop_site).map_err(errno)?;
    // Serialized reserve repeats the same plan. A pending return pins this slot.
    // SAFETY: `site_ptr` is exclusively owned before publication.
    unsafe { (*site_ptr).index = index as u16 };
    let site = unsafe { &*site_ptr };
    set_return(index, site_ptr);
    if got != 0 {
        site.enabled.store_release(State::Enabled as usize);
    }
    let result = change(site, false);
    if let Some(state) = lifecycle::published(result.is_ok(), matches!(result, Ok(0))) {
        site.enabled.store_release(state as usize);
        unsafe { *out = id as Handle };
    } else {
        slots.mutate(|reg| reg.take(id)).map_err(errno)?;
        set_return(index, ptr::null_mut());
        // SAFETY: Nothing was patched and both registry references are gone.
        unsafe { release(site_ptr) };
    }
    result
}

fn toggle(handle: Handle, event: Option<Event>) -> Result<i32> {
    let mut slots = slots()?;
    let (_, entry) = slots.read().find(handle as usize).map_err(errno)?;
    // SAFETY: `slots` lock serializes reclamation against concurrent control calls.
    let site = unsafe { &*(entry.site as *const Site) };
    let next = lifecycle::toggle(
        site.enabled.load_acquire(),
        event,
        site.active.load_acquire(),
    )?;
    if next == State::Reclaimed {
        slots.mark_dirty();
        checked(change(site, true)?)?;
        let reclaimed = slots
            .mutate(|reg| reg.take(handle as usize))
            .map_err(errno)?;
        site.enabled.store_release(next as usize);
        set_return(site.index as usize, ptr::null_mut());
        // SAFETY: Only quiescent reclaim reaches this branch, after unpublishing the site.
        unsafe { release(reclaimed as *mut Site) };
    } else {
        site.enabled.store_release(next as usize);
    }
    Ok(0)
}

#[no_mangle]
pub unsafe extern "C" fn ih_detach(handle: Handle) -> i32 {
    toggle(handle, Some(Event::Disable)).unwrap_or_else(|err| err)
}

#[no_mangle]
pub unsafe extern "C" fn ih_enable(handle: Handle) -> i32 {
    toggle(handle, Some(Event::Enable)).unwrap_or_else(|err| err)
}

/// Temporarily mask all maskable Linux signals while patching non-atomic live text,
/// unconditionally restoring the caller's original signal mask on exit.
fn with_signal_guard<T>(masked: bool, body: impl FnOnce() -> Result<T>) -> Result<T> {
    if !masked {
        return body();
    }
    let mut old = 0u64;
    os::mask_signals(&mut old)?;
    let result = body();
    os::restore_signals(old);
    result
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

fn protection(at: usize, len: usize, flags: usize, page: usize) -> Result<abi::VerifiedProtect> {
    let (lo, hi) = (&raw const EXEC_LO as usize, &raw const EXEC_HI as usize);
    abi::VerifiedProtect::new(at, len, flags, lo, hi, page).ok_or(abi::EACCES)
}

// Err means no code was changed. Ok retains the result of restoring RX.
#[inline(always)]
fn change(site: &Site, restore: bool) -> Result<i32> {
    let Some(patch) = &site.patch else {
        let (from, to) = engine::got::exchange(site.target, site.code, restore);
        // SAFETY: Preparation checked the slot and the attachment pins its mapping.
        return unsafe { replace(site.got.0, from, to, site.got.1, restore) };
    };
    patch_text(site, patch, restore)
}

fn patch_text(site: &Site, patch: &patch::Patch, restore: bool) -> Result<i32> {
    protection(patch.at, patch.len, abi::RW, site.page)?;
    let hot = !restore && site.plan.hotpatch;
    let len = if hot { 5 } else { patch.len };
    let buf = patch::replacement(patch, restore, ARM);
    let bytes = buf.get(..len).ok_or(abi::EINVAL)?;
    let atomic = !ARM && patch.len <= 8 && (patch.at & 7) + patch.len <= 8 && !hot;
    let mut word = None;
    if atomic {
        // SAFETY: Target text page is readable and `patch.at & !7` is 8-byte aligned.
        let cur = unsafe { patch_atomics::load_u64_seq_cst(patch.at & !7) };
        word = Some(patch::qword(patch, cur, restore).map_err(errno)?);
    }
    let commit = || commit_text(site, patch, bytes, word, restore);
    let masked = !restore && site.plan.quiescent_live;
    with_signal_guard(masked, || {
        if !masked {
            return commit();
        }
        if lifecycle::live_quiescent(site.plan.live, os::single_threaded(), true) {
            #[cfg(target_os = "linux")]
            os::recover_if_pending()?;
            return commit();
        }
        #[cfg(target_os = "linux")]
        return os::with_quiesced_threads(patch.at, patch.at + patch.len, commit);
        #[cfg(not(target_os = "linux"))]
        Err(abi::EOPNOTSUPP)
    })
}

// Prepare both requests and all dynamic symbols before removing execute.
// Keep the entire writable interval inside the linker-bounded text section.
#[inline(never)]
#[cfg_attr(target_os = "linux", link_section = "vh_patch")]
fn commit_text(
    site: &Site,
    patch: &patch::Patch,
    bytes: &[u8],
    word: Option<u64>,
    restore: bool,
) -> Result<i32> {
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    let vm = os::Vm(site.arm.1);
    #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
    let vm = os::vm()?;
    let plan = |flags| protection(patch.at, patch.len, flags, site.page);
    let write = plan(abi::text_write(site.plan.live, restore))?;
    let rx = plan(abi::RX)?;
    // SAFETY: The site retains its mapped patch window through flush and RX restore.
    checked(unsafe { vm.protect(write) })?;
    if let Some(word) = word {
        // SAFETY: `patch.at..patch.at+patch.len` lies inside an aligned 8-byte writable text qword.
        unsafe { patch_atomics::store_u64_seq_cst(patch.at & !7, word) };
    } else if ARM && !restore {
        // SAFETY: AArch64 instructions are 4-byte aligned and writable under `prot`.
        unsafe { patch_atomics::store_u32_seq_cst(patch.at, patch.word) };
    } else {
        // SAFETY: Caller ensured quiescence or single-threaded masked-signal execution.
        for (offset, byte) in bytes.iter().enumerate() {
            unsafe { ptr::write_volatile((patch.at + offset) as *mut u8, *byte) };
        }
        if !restore && site.plan.hotpatch {
            seq_cst_fence();
            // SAFETY: 2-byte short jump publishes the already-written 5-byte prologue entry.
            unsafe { patch_atomics::store_u16_seq_cst(site.target, engine::hotpatch::JUMP) };
        }
    }
    unsafe {
        vm.flush(patch.at, patch.at + patch.len);
        Ok(vm.protect(rx))
    }
}

#[no_mangle]
#[cfg_attr(target_os = "linux", link_section = "vh_patch")]
pub unsafe extern "C" fn ih_reclaim_quiescent(handle: Handle) -> i32 {
    toggle(handle, None).unwrap_or_else(|err| err)
}

unsafe fn release(site: *mut Site) {
    // SAFETY: `site` was allocated by `alloc_site_pages` and is no longer referenced.
    unsafe {
        os::unmap((*site).code, (*site).page);
        os::unmap(site as usize, (*site).page);
    }
}

fn errno(err: engine::Error) -> i32 {
    err as i32
}

fn checked(rc: i32) -> Result<()> {
    (rc >= 0).then_some(()).ok_or(rc)
}

/// Saved caller return PC of the current leave callback, or zero outside one.
pub fn saved_return_pc() -> usize {
    // SAFETY: The assembly accessor returns this thread's static TLS block.
    let tls = unsafe { &*ih_tls_address().cast::<Tls>() };
    match tls.guard.load_acquire() {
        1 | ENTRY_GUARD => 0,
        pc => pc,
    }
}

#[no_mangle]
pub extern "C" fn ih_saved_return_pc() -> usize {
    saved_return_pc()
}

#[cfg(target_arch = "aarch64")]
fn sign_sp(site: &Site, sp: usize) -> usize {
    sp.wrapping_sub(site.plan.stack_frame as usize * abi::STACK_FRAME_BYTES)
}
#[cfg(target_arch = "aarch64")]
macro_rules! pac {
    ($($name:ident $op:literal),+) => { $(fn $name(mut addr: usize, sp: usize) -> usize {
        // SAFETY: Only PAC-enabled sites use these register-only operations.
        unsafe { core::arch::asm!(".arch_extension pauth", concat!($op, " {0}, {1}"), inout(reg) addr, in(reg) sp, options(nostack, preserves_flags)) };
        addr
    })+ };
}
#[cfg(target_arch = "aarch64")]
pac!(sign "pacia", authenticate "autia");

/// Resolve a return-stub PC against the current thread's pending return frames.
/// Outside callbacks, or when `pc` does not match a pending frame at or above
/// `min_sp`, returns `pc` unchanged without updating `cursor`.
pub fn resolve_return_pc(mut pc: usize, min_sp: usize, cursor: &mut usize) -> usize {
    // SAFETY: Only published frames in this thread's TLS block are inspected.
    let tls = unsafe { &*ih_tls_address().cast::<Tls>() };
    let limit = pending_depth(tls.guard.load_acquire(), tls.depth.load_acquire());
    let (frames, mut cur, mut hit_sp) = (unsafe { &*tls.frames.get() }, (*cursor).min(limit), None);
    while pc != 0 && cur > 0 {
        cur -= 1;
        let frame = match frames.peek(cur, limit, min_sp, hit_sp) {
            Peek::Skip => continue,
            Peek::Stop => break,
            Peek::Frame(frame) => frame,
        };
        let slot = RETURN_SITES.get(frame.site as usize);
        let site = slot.and_then(|entry| unsafe { entry.load_acquire().as_ref() });
        #[cfg(target_arch = "aarch64")]
        let hit = |candidate: &Site| {
            pc == candidate.ret.0
                || (candidate.arm.0 && pc == sign(candidate.ret.0, sign_sp(candidate, frame.sp)))
        };
        #[cfg(not(target_arch = "aarch64"))]
        let hit = |candidate: &Site| pc == candidate.ret.0;
        if let Some(matched) = site.filter(|candidate| hit(candidate)) {
            (pc, *cursor, hit_sp) = (frame.pc.wrapping_add(matched.ret.1), cur, Some(frame.sp));
        } else if hit_sp.is_some() {
            break;
        }
    }
    pc
}

#[no_mangle]
pub unsafe extern "C" fn ih_resolve_return_pc(
    pc: usize,
    min_sp: usize,
    cursor: *mut usize,
) -> usize {
    let cursor = (cursor.is_aligned() && !cursor.is_null()).then_some(cursor);
    cursor.map_or(pc, |ptr| {
        resolve_return_pc(pc, min_sp, unsafe { &mut *ptr })
    })
}

#[no_mangle]
pub unsafe extern "C" fn ih_set_leave(handle: Handle, leave: Option<Callback>) -> i32 {
    let go = || {
        let slots = slots()?;
        let (_, entry) = slots.read().find(handle as usize).map_err(errno)?;
        check_leave(leave)?;
        let leave_ptr = leave.map_or(ptr::null_mut(), |cb| cb as *mut ());
        // SAFETY: The registry guard excludes reclamation through the store.
        let site = unsafe { &*(entry.site as *const Site) };
        site.leave.store_release(leave_ptr);
        Ok(0)
    };
    go().unwrap_or_else(|err| err)
}

fn check_leave(_leave: Option<Callback>) -> Result<()> {
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    if _leave.is_some() {
        return os::check_leave();
    }
    Ok(())
}

fn page_size() -> Result<usize> {
    let page = os::page_size()?;
    layout::valid_page(page)
        .then_some(page)
        .ok_or(abi::EOPNOTSUPP)
}

type Cands = ([usize; 64], usize, (usize, usize));
fn alloc_site_pages(plan: &Plan, page: usize) -> Result<(usize, *mut Site, (usize, usize))> {
    let (candidates, count, rx) = os::candidates(plan.start, plan.window, page)?;
    // SAFETY: Anonymous mappings cannot replace existing pages. Only roll back our own.
    let try_map = |addr| unsafe { os::map(addr, page, true) }.ok();
    let code = candidates
        .into_iter()
        .take(count)
        .find_map(try_map)
        .ok_or(abi::ENOMEM)?;
    let unmap_code = |_: &_| unsafe { os::unmap(code, page) };
    let data = unsafe { os::map(0, page, false) }.inspect_err(unmap_code)?;
    Ok((code, data as *mut Site, rx))
}

// Run even when `leave` is initially null so later `ih_set_leave` inherits the safe frame mode.
fn auto_frame(target: usize, rx: (usize, usize), plan: &mut Plan) {
    if plan.stack_frame || target < rx.0 || target >= rx.1 {
        return;
    }
    let lo = target.saturating_sub(65536).max(rx.0);
    let hi = target.saturating_add(65536).min(rx.1);
    if lo == 0 || lo >= hi {
        return;
    }
    // SAFETY: `rx` is a verified RX VMA containing `target`, clamped to non-null `[lo, hi)`.
    let code = unsafe { from_raw_parts(lo as *const u8, hi - lo) };
    plan.stack_frame = engine::stack_args::register_only(code, target - lo, ARM);
}

fn return_offset(stack_frame: bool) -> (usize, usize) {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let off = if stack_frame {
        abi::RETURN_PC
    } else {
        unsafe { ih_return_offset() }
    };
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let off = abi::RETURN_PC;
    (off, if stack_frame { 0 } else { bias(off) })
}

fn return_stub(plan: &Plan) -> (usize, usize) {
    let (off, ret_bias) = return_offset(plan.stack_frame);
    let (full, fast, int_only) = (ih_stack_return, ih_stack_fast_return, ih_stack_int_return);
    let base = if plan.stack_frame {
        dispatcher!(plan.mode, full, fast, int_only)
    } else {
        dispatcher!(plan.mode, ih_return, ih_fast_return, ih_int_return)
    };
    (base + off, ret_bias)
}

fn prepare(target: usize, opts: &Options, got_slot: usize, mut plan: Plan) -> Result<*mut Site> {
    #[cfg(target_arch = "x86_64")]
    {
        let cpuid = core::arch::x86_64::__cpuid(1);
        // SAFETY: OSXSAVE enables reading XCR0.
        let xcr0 =
            abi::osxsave(cpuid.ecx).then(|| unsafe { core::arch::x86_64::_xgetbv(0) as u32 });
        IH_XSAVE_MASK.store_release(abi::xsave_mask(cpuid.ecx, xcr0.unwrap_or(0)));
    }
    check_leave(opts.leave)?;
    let relro = got_slot != 0 && pointer_perms(got_slot)?;
    let page = page_size()?;
    if got_slot == 0 {
        protection(target, 1, abi::RW, page)?;
    }
    let (vm, (code, site, rx)) = (os::vm()?, alloc_site_pages(&plan, page)?);
    if got_slot == 0 {
        auto_frame(target, rx, &mut plan);
    }
    let ret = return_stub(&plan);
    let initial = Site {
        enabled: AtomicWord::new(0),
        active: AtomicWord::new(0),
        target,
        patch: None,
        code,
        original: code + plan.continuation,
        page,
        opts: *opts,
        leave: AtomicRef::new(opts.leave.map_or(ptr::null_mut(), |cb| cb as *mut ())),
        index: 0,
        arm: (false, false),
        got: (got_slot, relro),
        ret,
        plan,
    };
    // SAFETY: Both fresh pages are exclusively owned until publication or cleanup.
    unsafe { site.write(initial) };
    synthesize(unsafe { &mut *site }, true)
        .and_then(|_| {
            let rx = protection(code, page, abi::RX, page)?;
            checked(unsafe { vm.protect(rx) })
        })
        .inspect_err(|_| unsafe { release(site) })?;
    unsafe { vm.flush(code, code + page) };
    Ok(site)
}

fn synthesize(site: &mut Site, retry_live: bool) -> Result<()> {
    let page = patch::Page {
        base: site.code,
        site: site as *mut Site as u64,
        target: site.target,
        entry: dispatcher!(site.plan.mode, ih_entry, ih_fast_entry, ih_int_entry) as u64,
        machine: MACHINE,
        got: site.got.0 != 0,
        plan: site.plan,
    };
    // SAFETY: `site.code` is an exclusive RW page of `site.page` bytes; `plan.start..+window` is readable RX text.
    let bytes = unsafe { from_raw_parts_mut(site.code as *mut u8, site.page) };
    let source = unsafe { from_raw_parts(site.plan.start as *const u8, site.plan.window) };
    let res = patch::synthesize(&page, bytes, source).map_err(errno);
    let live = cfg!(target_os = "linux") && retry_live && site.plan.live && !site.plan.hotpatch;
    if matches!(res, Err(abi::EOPNOTSUPP)) {
        if live && !page.got {
            site.plan.quiescent_live = true;
            return synthesize(site, false);
        }
        #[cfg(target_arch = "x86_64")]
        if lifecycle::can_overwrite_landing(
            MACHINE,
            site.plan.live,
            site.plan.quiescent_live,
            site.plan.hotpatch,
            page.got,
            site.plan.overwrite_landing,
        ) && patch::has_endbr64(source)
            && !os::ibt()
        {
            site.plan.overwrite_landing = true;
            return synthesize(site, false);
        }
    }
    site.patch = res?;
    // Keep the original attribute even across retries of a failed RX restore.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    if let Some(patch) = &site.patch {
        site.arm.1 = os::bti(patch.at)?;
    }
    #[cfg(target_arch = "aarch64")]
    if site.patch.as_ref().is_some_and(|patch| patch.pac) {
        site.arm.0 = os::pac()?;
    }
    Ok(())
}

#[cfg(target_arch = "x86_64")]
#[cfg_attr(target_os = "linux", no_mangle)]
unsafe extern "C" fn ih_dispatch(site: *mut Site, raw_regs: *mut [u64; 16]) -> usize {
    let (sp, mut storage, mut sf) = (
        raw_regs as usize + abi::FRAME_X86,
        MaybeUninit::uninit(),
        [0; 2],
    );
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
        unsafe { ((sp - 8) as *mut u64).write(regs[9]) };
        unsafe { ((sp - 24) as *mut [usize; 2]).write(sf) };
        regs[9] = (sp - 8) as u64;
        return ih_stack_enter as *const () as usize;
    }
    dest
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
    let vec = ARM && is_entry && unsafe { (*site).plan.mode } == IH_FAST_ABI;
    let (arg_count, index, _) = abi::fast_frame(ARM, is_entry, vec);
    let sp = raw_regs as usize + abi::fast_sp_offset(ARM, is_entry, vec, sr);
    let ret = raw_regs.wrapping_add(abi::FAST_LINK).cast();
    let ((fp_r, sp_r), result) = (abi::fast_gpr(ARM), raw_regs.wrapping_add(index));
    // SAFETY: The stub saves the argument prefix and result word selected by fast_frame.
    for (idx, arg) in ctx.args.iter_mut().take(arg_count).enumerate() {
        unsafe { ptr::write_volatile(arg, *raw_regs.add(idx)) };
    }
    (ctx.sp, ctx.retval) = (sp as u64, unsafe { *result });
    unsafe {
        ptr::write_volatile(&mut ctx.gpr[fp_r], fp);
        ptr::write_volatile(&mut ctx.gpr[sp_r], sp as u64);
    }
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
        let fast_enter = ih_stack_fast_enter;
        dest = dispatcher!(
            unsafe { (*site).plan.mode },
            fast_enter,
            fast_enter,
            ih_stack_int_enter
        );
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
fn pop(
    tls: &Tls,
    ctx: &mut Context,
    carrier: &mut u64,
    depth: &mut usize,
    ret_mode: Option<bool>,
) -> Option<usize> {
    // SAFETY: `tls.guard` is held exclusively on the current thread during `pop`.
    let (frames, sp, returning) = (
        unsafe { &*tls.frames.get() },
        ctx.sp as usize,
        ret_mode.is_some(),
    );
    let base = frames.returns.as_ptr() as usize;
    while let Some((idx, saved)) = frames.peek_top(*depth) {
        // Reclaimed sites clear `RETURN_SITES[idx]`; fall back to the saved return PC.
        // SAFETY: Pending frames pin live sites until the active count is released.
        let site = RETURN_SITES
            .get(idx as usize)
            .and_then(|slot| unsafe { slot.load_acquire().as_ref() });
        let tls_owns = base.wrapping_add(*depth * 8).wrapping_sub(8) == *carrier as usize;
        let stack_frame = pop_mode(site.map(|entry| entry.plan.stack_frame), ret_mode, tls_owns);
        let owns = owns_frame(stack_frame, returning, saved, sp, tls_owns);
        let Some((frame, resume)) = frames.top(*depth, sp, returning, owns) else {
            break;
        };
        let destination = pop_destination(
            frame.pc,
            site.map(|entry| entry.ret.1),
            return_offset(stack_frame).1,
        );
        if resume {
            ctx.sp = frame.sp as u64;
            if !stack_frame {
                *carrier = frame.carrier as u64;
            }
            if let Some(site) = site {
                ctx.ip = site.target as u64;
                // SAFETY: `site.leave` only ever stores null or a `Callback` pointer.
                if let Some(cb) =
                    unsafe { function_ptr!(site.leave.load_acquire(), Option<Callback>) }
                {
                    tls.guard.set_stage(destination.max(1));
                    // SAFETY: The pending frame pins the registered callback and user data.
                    unsafe { cb(ctx, site.opts.user) };
                    tls.guard.set_stage(1);
                }
            }
        }
        let _ = tls.depth.decrement_bounded(release_step);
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
fn reserve_leave(tls: &Tls, site: &Site, depth: usize, sp: usize, out: LeaveOut<'_>) -> bool {
    let (ret_slot, carrier, sf) = out;
    let Some(next) = reserve_step(depth) else {
        return false;
    };
    let (caller, stub) = (*ret_slot, site.ret.0);
    #[cfg(target_arch = "aarch64")]
    let (caller, stub) = if site.arm.0 {
        (authenticate(caller, sp), sign(stub, sign_sp(site, sp)))
    } else {
        (caller, stub)
    };
    // SAFETY: The dispatch guard excludes nested saves. End the borrow before publishing depth.
    let frames = unsafe { &mut *tls.frames.get() };
    frames.save(depth, site.index, sp, caller, *carrier as usize, site.ret.1);
    let base = frames.returns.as_ptr() as usize;
    tls.depth.publish(next);
    if site.plan.stack_frame {
        *sf = [site.original, stub];
    } else {
        *carrier = (base + depth * 8) as u64;
        *ret_slot = stub;
    }
    true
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
    let tls = unsafe { &*ih_tls_address().cast::<Tls>() };
    // Publish the guard before inspecting or reserving a TLS frame. An
    // interrupt must never inspect a partially initialized reservation.
    let (guard, _reset) = tls.guard.enter();
    let returning = abi::is_return(site_ptr as usize);
    if !returning {
        let site = unsafe { &*site_ptr };
        if !enter(site.enabled.load_acquire(), guard) {
            return Some(site.original);
        }
    }
    let entry_sp = ctx.sp as usize;
    let mut depth = tls.depth.load_acquire();
    let ret_mode = returning.then(|| abi::is_stack_return(site_ptr as usize));
    if let Some(dest) = pop(tls, ctx, carrier, &mut depth, ret_mode) {
        return Some(dest);
    }
    // SAFETY: A return stub resumes via pop. Only entries continue to callbacks.
    let site = unsafe { &*site_ptr };
    site.active.fetch_add_acq_rel(1);
    ctx.ip = site.target as u64;
    // SAFETY: Attach binds these callbacks to the user pointer for the site lifetime.
    for cb in [site.opts.entry, site.opts.replace].into_iter().flatten() {
        tls.guard.set_stage(ENTRY_GUARD);
        unsafe { cb(ctx, site.opts.user) };
        tls.guard.set_stage(1);
    }
    let original = (ctx.overridden == 0).then_some(site.original);
    let returning = original.is_some() && !site.leave.load_acquire().is_null();
    // SAFETY: Only an entry with leave enabled borrows the stub's saved link slot.
    if !returning
        || !reserve_leave(
            tls,
            site,
            depth,
            entry_sp,
            (unsafe { &mut *ret_slot }, carrier, sf),
        )
    {
        site.active.fetch_sub_release(1);
    }
    original
}

#[cfg(target_arch = "aarch64")]
#[cfg_attr(target_os = "linux", no_mangle)]
unsafe extern "C" fn ih_dispatch(site: *mut Site, raw_regs: *mut abi::Registers) -> abi::Transfer {
    let (sp, mut storage, mut sf) = (
        raw_regs as usize + abi::FRAME_ARM,
        MaybeUninit::uninit(),
        [0; 2],
    );
    // SAFETY: The entry stub lends its saved register frame for this dispatch.
    let (regs, ctx) = (unsafe { &mut *raw_regs }, context(&mut storage));
    // Keep snapshots independent of host memcpy, which may itself be hooked.
    // SAFETY: Both register prefixes fit their respective context arrays.
    (0..31).for_each(|idx| unsafe { ptr::write_volatile(&mut ctx.gpr[idx], regs.x[idx]) });
    (0..8).for_each(|idx| unsafe { ptr::write_volatile(&mut ctx.args[idx], regs.x[idx]) });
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
pub unsafe extern "C" fn ih_got_find(
    module: *const c_char,
    name: *const c_char,
    out: *mut Slot,
) -> i32 {
    if module.is_null() || name.is_null() || out.is_null() {
        return abi::EINVAL;
    }
    unsafe { *out = ptr::null_mut() };
    #[cfg(target_os = "linux")]
    return unsafe { got::find(module, name, out) };
    #[cfg(target_os = "macos")]
    return engine::got::DARWIN_FIND;
}

#[no_mangle]
pub unsafe extern "C" fn ih_got_attach(slot: Slot, opts: *const Options, out: *mut Handle) -> i32 {
    if opts.is_null() || out.is_null() {
        return abi::EINVAL;
    }
    unsafe { *out = ptr::null_mut() };
    let go = |_| {
        // SAFETY: The caller keeps the aligned slot and both arguments live.
        let target = unsafe { patch_atomics::load_usize_acquire(slot as usize) };
        unsafe { attach(target, slot as usize, opts, out) }
    };
    let res = pointer_perms(slot as usize).and_then(go);
    res.unwrap_or_else(|err| err)
}

/// Cold-plane pointer substitution for an embedding-resolved GOT/data slot.
/// Replacement and original functions are owned by the embedding application.
#[no_mangle]
pub unsafe extern "C" fn ih_pointer_replace(slot: Slot, from: Ptr, to: Ptr) -> i32 {
    // SAFETY: The caller retains the slot and both callees through the checked exchange.
    let go = |ro| unsafe { replace(slot as usize, from as usize, to as usize, ro, false) };
    let res = slots().and_then(|_guard| pointer_perms(slot as usize).and_then(go));
    res.unwrap_or_else(|err| err)
}

fn pointer_perms(addr: usize) -> Result<bool> {
    ensure!(engine::got::valid_slot(addr), abi::EINVAL);
    abi::slot_write(os::perms(addr, 8)?).map_err(errno)
}

unsafe fn replace(at: usize, from: usize, to: usize, ro: bool, retry: bool) -> Result<i32> {
    use engine::got::{exchange_result, slot_action, SlotAction::*};
    // SAFETY: Caller validated `at` via `pointer_perms` as an aligned, mapped slot.
    let (page, vm) = (page_size()?, os::vm()?);
    let rw = protection(at, 8, abi::RW, page)?;
    let read = protection(at, 8, abi::READ, page)?;
    let prot = |plan| if ro { unsafe { vm.protect(plan) } } else { 0 };
    let current = unsafe { patch_atomics::load_usize_acquire(at) };
    match slot_action(current, from, to, retry) {
        Reject => Err(abi::EEXIST),
        RestoreOnly => Ok(prot(read)),
        Exchange => {
            checked(prot(rw))?;
            let ok = unsafe { patch_atomics::compare_exchange_usize_seq_cst(at, from, to) };
            exchange_result(ok, prot(read))
        }
    }
}

#[cfg(all(test, not(miri)))]
#[path = "../tests/unit/reclaimed_pop.rs"]
mod reclaimed_pop_tests;

#[cfg(all(test, not(miri)))]
#[path = "../tests/unit/control_lock.rs"]
mod control_lock_tests;
