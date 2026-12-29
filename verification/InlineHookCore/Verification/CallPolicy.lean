import InlineHookCore.AdapterFacts

namespace Flow.Runtime

abbrev EventTable := List (Body × List String)

-- The reverse inclusion prevents stale permissions even for unreachable blocks.
def ExactEvents (rows : EventTable) : Prop :=
  ∀ p ∈ rows, OnlyEvents p.1 p.2 ∧ ∀ e ∈ p.2, e ∈ p.1.code.map Block.event

def exactCheck (rows : EventTable) : Bool :=
  rows.all fun (f, allowed) =>
    f.code.all (fun b => allowed.contains b.event) &&
    allowed.all (f.code.map Block.event).contains

theorem exact_events {rows : EventTable} (h : exactCheck rows = true) : ExactEvents rows := by
  intro p hp
  obtain ⟨forward, back⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  exact ⟨only_events forward, fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp back e he)⟩

-- Apply to any proposed symbol, including names absent from the current graphs.
def osEvent (e : String) : Bool :=
  "verihook::os::".toByteArray.data.toList.isPrefixOf e.toByteArray.data.toList

def Restricted (rows : EventTable) (os extra : List String) : Prop :=
  ∀ p ∈ rows, ∀ e, (osEvent e = true ∧ e ∉ os) ∨ e ∈ extra → Excludes p.1 e

def restrictionCheck (rows : EventTable) (os extra : List String) : Bool :=
  rows.all fun p => p.2.all fun e => (!osEvent e || os.contains e) && !extra.contains e

theorem restrict_events {rows : EventTable} {os extra : List String}
    (paths : ∀ p ∈ rows, OnlyEvents p.1 p.2)
    (cert : restrictionCheck rows os extra = true) : Restricted rows os extra := by
  intro p hp e bad
  apply (paths p hp).excludes
  intro mem
  have h := List.all_eq_true.mp (List.all_eq_true.mp cert p hp) e mem
  rcases bad with ⟨isOS, absent⟩ | forbidden
  · simp [isOS, absent] at h
  · simp [forbidden] at h

def hostCalls : List String :=
  ["malloc", "calloc", "realloc", "free", "alloc", "dealloc", "printf", "fprintf", "puts",
   "fwrite", "write", "syscall", "futex", "yield_now", "with_proc", "sys", "map", "unmap",
   "protect", "tgkill", "sigaction"]

private def same (fs : List Body) (events : List String) : EventTable :=
  fs.map (·, events)

private def exits := ["Return", "UnwindResume"]
private def branches := ["Switch", "Goto"] ++ exits
private def fallible := ["core::result::branch", "core::result::from_residual",
  "UndefinedBehavior"] ++ branches
private def closure := ["Return", "UndefinedBehavior"]

def atomicEvents : EventTable :=
  same [sync_load_acquire, sync_load_acquire_2, sync_load_acquire_3, sync_load_acquire_4]
    ("core::sync::atomic::load" :: exits) ++
  same [sync_store_release, sync_store_release_2, sync_store_release_3]
    ("core::sync::atomic::store" :: exits)

def hotEvents : EventTable :=
  same [authenticate, sign, strip_pac] ("InlineAsm" :: closure) ++
  same [engine_abi_original, engine_return_stack_saved_pc] ["Switch", "Goto", "Return"] ++
  [(engine_abi_return_mode, ["verihook::engine::abi::is_return", "verihook::engine::abi::is_stack_return"] ++ branches),
   (engine_abi_sign_sp, "core::num::wrapping_sub" :: branches),
   (engine_return_stack_carrier_address, ["core::num::wrapping_mul", "core::num::wrapping_add"] ++ exits),
   (engine_return_stack_resolve, "core::num::wrapping_add" :: branches),
   (snapshot, "core::ptr::write_volatile" :: exits),
   (callback_trampoline, ["core::ptr::mut_ptr::cast", "Indirect"] ++ branches),
   (context, ["core::mem::maybe_uninit::as_mut_ptr", "core::ptr::mut_ptr::cast", "core::mem::size_of",
     "Assert", "core::iter::traits::iterator::Iterator::for_each",
     "core::mem::maybe_uninit::assume_init_mut"] ++ exits),
   (context_call_mut, ["core::ptr::mut_ptr::add", "core::ptr::write_volatile"] ++ exits),
   (context_call_once, "verihook::context::call_mut" :: closure),
   (ih_dispatch, ["core::intrinsics::add_with_overflow", "Assert", "core::mem::maybe_uninit::uninit",
     "verihook::context", "core::ptr::mut_ptr::is_null",
     "verihook::engine::abi::intel_context", "verihook::route",
     "verihook::engine::abi::is_stack_return", "core::intrinsics::sub_with_overflow",
     "core::ptr::mut_ptr::write", "UndefinedBehavior"] ++ branches),
   (ih_dispatch_2, ["core::intrinsics::add_with_overflow", "Assert", "core::mem::maybe_uninit::uninit",
     "verihook::context", "core::iter::traits::iterator::Iterator::for_each",
     "core::ptr::const_ptr::sub", "core::slice::as_mut_ptr",
     "core::ptr::mut_ptr::wrapping_add", "core::ptr::mut_ptr::cast", "verihook::route",
     "core::option::is_none", "verihook::authenticate", "verihook::engine::abi::is_return",
     "core::intrinsics::sub_with_overflow", "core::ptr::mut_ptr::write", "UndefinedBehavior"] ++ branches)] ++
  same [ih_dispatch_call_mut, ih_dispatch_call_mut_2]
    (["Assert", "verihook::snapshot"] ++ exits) ++
  same [ih_dispatch_call_once, ih_dispatch_call_once_2]
    ("verihook::ih_dispatch::call_mut" :: closure) ++
  [(ih_dispatch_fast, ["core::mem::maybe_uninit::uninit", "verihook::context", "verihook::engine::abi::is_return",
     "verihook::engine::abi::is_stack_return", "verihook::engine::abi::fast_frame",
     "verihook::engine::abi::fast_sp_offset", "core::intrinsics::add_with_overflow", "Assert",
     "core::ptr::mut_ptr::wrapping_add", "core::ptr::mut_ptr::cast",
     "verihook::engine::abi::fast_gpr", "core::slice::iter_mut",
     "core::iter::traits::iterator::Iterator::take",
     "core::iter::traits::iterator::Iterator::enumerate",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::enumerate::next",
     "verihook::snapshot", "verihook::route", "core::option::unwrap_or_else",
     "core::intrinsics::sub_with_overflow", "core::ptr::mut_ptr::write",
     "verihook::engine::abi::select", "UndefinedBehavior", "core::ptr::mut_ptr::add"] ++ branches),
   (ih_dispatch_fast_2, ["core::mem::maybe_uninit::uninit", "verihook::context", "verihook::engine::abi::is_return",
     "verihook::engine::abi::is_stack_return", "verihook::engine::abi::fast_frame",
     "verihook::engine::abi::fast_sp_offset", "core::intrinsics::add_with_overflow", "Assert",
     "core::ptr::mut_ptr::wrapping_add", "core::ptr::mut_ptr::cast",
     "verihook::engine::abi::fast_gpr", "core::slice::iter_mut",
     "core::iter::traits::iterator::Iterator::take",
     "core::iter::traits::iterator::Iterator::enumerate",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::enumerate::next",
     "verihook::snapshot", "verihook::route", "core::option::is_none",
     "verihook::authenticate", "core::option::unwrap_or_else", "core::ptr::mut_ptr::write",
     "core::ptr::mut_ptr::add", "UndefinedBehavior"] ++ branches)] ++
  same [ih_dispatch_fast_call_once, pop_call_once_3, pop_call_once_4, strip_pac_2, tls_offset]
    ["Return"] ++
  [(ih_resolve_return_pc, ["core::ptr::mut_ptr::is_aligned", "core::ptr::mut_ptr::is_null", "core::bool::then_some",
     "core::option::map_or"] ++ branches),
   (ih_resolve_return_pc_call_once, "verihook::resolve_return_pc" :: exits),
   (ih_saved_return_pc, "verihook::saved_return_pc" :: exits),
   (pop, ["core::cell::get", "core::option::is_some", "core::slice::as_ptr",
     "verihook::engine::return_stack::peek_top", "core::slice::get", "core::option::and_then",
     "verihook::engine::return_stack::carrier_address", "Assert", "core::option::map",
     "verihook::engine::return_stack::pop_mode", "verihook::engine::return_stack::owns_frame",
     "verihook::engine::return_stack::top", "verihook::tls_offset",
     "verihook::engine::return_stack::bias", "verihook::engine::return_stack::pop_destination", "verihook::sync::load_acquire",
     "core::intrinsics::transmute", "core::cmp::impls::max", "verihook::sync::set_stage",
     "Indirect", "verihook::sync::decrement_bounded", "verihook::sync::fetch_sub_release",
     "core::intrinsics::sub_with_overflow", "UndefinedBehavior"] ++ branches)] ++
  same [pop_call_once, pop_call_once_2]
    (["verihook::sync::load_acquire", "core::ptr::mut_ptr::as_ref"] ++ exits) ++
  [(reserve_leave, ["verihook::engine::return_stack::reserve_step", "core::cell::get",
     "verihook::engine::return_stack::save", "core::slice::as_ptr", "verihook::sync::publish",
     "verihook::engine::return_stack::carrier_address"] ++ branches),
   (reserve_leave_2, ["verihook::engine::return_stack::reserve_step", "verihook::authenticate",
     "verihook::engine::abi::sign_sp", "verihook::sign", "core::cell::get",
     "verihook::engine::return_stack::save", "core::slice::as_ptr", "verihook::sync::publish",
     "verihook::engine::return_stack::carrier_address"] ++ branches)] ++
  same [resolve_return_pc, resolve_return_pc_2]
    (["verihook::ih_tls_address", "core::ptr::mut_ptr::cast", "verihook::sync::load_acquire",
     "verihook::engine::return_stack::pending_depth", "core::cell::get",
     "core::cmp::impls::min", "core::intrinsics::sub_with_overflow", "Assert",
     "verihook::engine::return_stack::peek", "core::slice::get", "core::option::and_then",
     "core::option::is_some", "UndefinedBehavior"] ++ branches) ++
  same [resolve_return_pc_call_once, resolve_return_pc_call_once_2]
    (["verihook::sync::load_acquire", "core::ptr::mut_ptr::as_ref", "core::option::branch",
      "core::option::from_residual", "verihook::engine::return_stack::resolve",
      "UndefinedBehavior"] ++ branches) ++
  [(resolve_return_pc_call_once_3, ["verihook::sync::load_acquire", "core::ptr::mut_ptr::as_ref",
     "core::option::branch", "core::option::from_residual", "verihook::engine::abi::sign_sp",
     "verihook::sign", "verihook::engine::return_stack::resolve", "UndefinedBehavior"] ++ branches),
   (tls_offset_2, "verihook::ih_return_offset" :: exits),
   (route, ["verihook::ih_tls_address", "core::ptr::mut_ptr::cast", "verihook::sync::enter",
     "Drop(DropGlue)", "verihook::engine::abi::return_mode", "core::option::is_none", "verihook::sync::load_acquire",
     "verihook::engine::return_stack::enter", "verihook::pop",
     "verihook::sync::fetch_add_acq_rel", "core::array::iter::into_iter",
     "core::iter::traits::iterator::Iterator::flatten",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::flatten::next",
     "Drop(core::iter::adapters::flatten::Flatten::DropGlue)", "verihook::engine::abi::original",
     "core::option::is_some", "core::ptr::mut_ptr::is_null", "verihook::reserve_leave",
     "verihook::sync::fetch_sub_release", "Drop(verihook::sync::ReentrantLease::DropGlue)",
     "verihook::sync::set_stage", "Indirect", "UndefinedBehavior", "UnwindTerminate",
     "Drop(core::array::iter::IntoIter::DropGlue)"] ++ branches),
   (saved_return_pc, ["verihook::ih_tls_address", "core::ptr::mut_ptr::cast", "verihook::sync::load_acquire",
     "verihook::engine::return_stack::saved_pc"] ++ exits),
   (sync_ReentrantLease_DropGlue, "verihook::sync::drop" :: exits),
   (sync_decrement_bounded, ["core::sync::atomic::load", "core::iter::traits::collect::into_iter",
     "core::iter::range::next", "Drop", "Indirect", "core::sync::atomic::compare_exchange",
     "UndefinedBehavior", "UnwindTerminate"] ++ branches),
   (sync_enter, ["core::sync::atomic::swap", "Drop(verihook::sync::ReentrantLease::DropGlue)"] ++ exits),
   (sync_fetch_add_acq_rel, "core::sync::atomic::fetch_add" :: exits),
   (sync_fetch_sub_release, "core::sync::atomic::fetch_sub" :: exits)] ++
  same [sync_publish, sync_set_stage, sync_drop] ("core::sync::atomic::store" :: exits)

def parkAuxEvents : EventTable :=
  same [os_quiesce_call_once, os_quiesce_call_mut]
    ("verihook::os::quiesce::writer_alive" :: closure) ++
  same [sync_call_once, sync_call_mut] ("verihook::sync::load_acquire" :: closure)

def parkWrapperEvents : EventTable :=
  [(os_futex_wait_2, ["Assert", "core::slice::as_ptr", "verihook::os::sys"] ++ branches)] ++
  same [os_tgkill, os_yield_now_2] ("verihook::os::sys" :: exits) ++
  [(os_tid_2, "verihook::os::sys" :: branches)]

def rawEvents : EventTable :=
  [(os_sys, "verihook::os::syscall" :: exits)] ++
  same [os_syscall, os_syscall_2]
    (["verihook::engine::abi::flags", "verihook::engine::abi::linux_flags", "Assert",
     "verihook::engine::abi::addr", "verihook::engine::abi::size", "InlineAsm",
     "UndefinedBehavior"] ++ branches)

def lockEvents : EventTable :=
  [(engine_abi_owner_pid, ["Switch", "Goto", "Return"]),
   (engine_abi_clock_ns, ["core::num::wrapping_mul", "core::num::wrapping_add"] ++ exits),
   (slots, "verihook::sync::lock" :: exits),
   (sync_MutexGuard_DropGlue, "verihook::sync::drop" :: exits),
   (sync_futex_word, ["core::sync::atomic::as_ptr", "core::ptr::mut_ptr::cast"] ++ exits),
   (sync_lock, ["verihook::os::pid", "verihook::os::tid", "verihook::sync::lock_inner"] ++ fallible),
   (sync_lock_inner, ["core::iter::traits::collect::into_iter", "core::iter::range::next",
     "core::sync::atomic::load", "verihook::os::now", "core::option::get_or_insert",
     "core::num::wrapping_sub", "verihook::engine::sync::mutex_step",
     "core::sync::atomic::compare_exchange", "core::result::is_ok",
     "Drop(verihook::sync::MutexGuard::DropGlue)", "verihook::os::yield_now",
     "verihook::sync::futex_word", "verihook::os::futex_wait", "UndefinedBehavior"] ++ branches),
   (sync_unlock, ["core::sync::atomic::swap", "verihook::engine::sync::needs_wake",
     "verihook::sync::futex_word", "verihook::os::futex_wake"] ++ branches),
   (sync_drop_3, "verihook::sync::unlock" :: exits)]

def leaveEvents : EventTable :=
  same [check_leave, ih_set_leave_Closure_call_once, ih_set_leave_call_once_2] ["Return"] ++
  [(check_leave_2, ["core::option::is_some", "verihook::os::check_leave"] ++ branches),
   (ih_set_leave, ["verihook::ih_set_leave::call", "core::result::unwrap_or_else"] ++ exits),
   (ih_set_leave_call, ["verihook::slots", "Drop(verihook::sync::MutexGuard::DropGlue)",
     "Drop(core::ops::control_flow::ControlFlow::DropGlue)", "verihook::sync::read",
     "verihook::engine::registry::find", "core::result::map_err", "verihook::check_leave",
     "core::ptr::null_mut", "core::option::map_or", "verihook::sync::store_release",
     "UnwindTerminate", "Drop(core::result::Result::DropGlue)"] ++ fallible),
   (ih_set_leave_call_mut, "verihook::ih_set_leave::call" :: exits),
   (ih_set_leave_call_once, "verihook::ih_set_leave::call_mut" :: closure),
   (set_leave, ["core::bool::then_some", "core::num::nonzero::get", "verihook::ih_set_leave",
     "verihook::checked"] ++ exits),
   (sync_read, "core::cell::get" :: exits)]

def toggleEvents : EventTable :=
  [(detach, ["core::num::nonzero::get", "verihook::ih_detach", "verihook::checked"] ++ exits),
   (enable, ["core::num::nonzero::get", "verihook::ih_enable", "verihook::checked"] ++ exits)] ++
  same [ih_detach, ih_enable] (["verihook::toggle", "core::result::unwrap_or_else"] ++ exits) ++
  same [ih_detach_call_once, ih_enable_call_once, toggle_PromotedConst] ["Return"] ++
  same [toggle, toggle_2]
    (["verihook::slots", "Drop(verihook::sync::MutexGuard::DropGlue)",
     "Drop(core::ops::control_flow::ControlFlow::DropGlue)", "verihook::sync::read",
     "verihook::engine::registry::find", "core::result::map_err",
     "verihook::sync::load_acquire", "verihook::engine::lifecycle::toggle",
     "verihook::engine::lifecycle::eq", "verihook::sync::mark_dirty", "verihook::change",
     "verihook::checked", "verihook::sync::mutate", "verihook::sync::store_release",
     "core::ptr::null_mut", "verihook::set_return", "verihook::release", "UnwindTerminate",
     "Drop(core::result::Result::DropGlue)"] ++ fallible) ++
  [(toggle_call_once, "verihook::engine::registry::take" :: exits)]

def pointerEvents : EventTable :=
  [(checked, ["core::bool::then_some", "core::option::ok_or"] ++ exits),
   (ih_pointer_replace, ["verihook::slots", "core::result::and_then", "core::result::unwrap_or_else",
     "Drop(core::result::Result::DropGlue)", "UnwindTerminate"] ++ exits),
   (ih_pointer_replace_call, "verihook::replace" :: exits),
   (ih_pointer_replace_call_mut, "verihook::ih_pointer_replace::call" :: exits),
   (ih_pointer_replace_call_once, "verihook::ih_pointer_replace::call_mut" :: closure),
   (ih_pointer_replace_call_once_2, ["verihook::pointer_perms", "core::result::and_then",
     "Drop(verihook::sync::MutexGuard::DropGlue)", "UnwindTerminate"] ++ exits),
   (ih_pointer_replace_call_once_3, ["Return"]),
   (page_size, ["verihook::os::page_size", "verihook::engine::layout::valid_page", "core::bool::then_some",
     "core::option::ok_or"] ++ fallible)] ++
  same [pointer_perms, pointer_perms_2]
    (["verihook::engine::got::valid_slot", "verihook::os::perms",
     "verihook::engine::abi::slot_write", "core::result::map_err"] ++ fallible) ++
  [(protection, ["verihook::engine::abi::new", "core::option::ok_or"] ++ exits),
   (replace, ["verihook::page_size", "verihook::os::vm", "verihook::protection",
     "verihook::sync::patch_atomics::load_usize_acquire",
     "verihook::engine::got::slot_action", "verihook::replace::call", "verihook::checked",
     "verihook::sync::patch_atomics::compare_exchange_usize_seq_cst",
     "verihook::engine::got::exchange_result"] ++ fallible),
   (replace_call, "verihook::os::protect" :: branches),
   (replace_call_mut, "verihook::replace::call" :: exits),
   (replace_call_once, "verihook::replace::call_mut" :: closure),
   (sync_patch_atomics_compare_exchange_usize_seq_cst, ["core::sync::atomic::compare_exchange", "core::result::is_ok"] ++ exits),
   (sync_patch_atomics_load_usize_acquire, "core::sync::atomic::load" :: exits)]

def gotEvents : EventTable :=
  same [got_find, got_find_2]
    (["core::ffi::c_str::from_ptr", "core::ffi::c_str::to_bytes", "core::ptr::read_volatile",
     "core::iter::traits::collect::into_iter", "core::iter::range::next",
     "core::ptr::const_ptr::as_ref", "verihook::engine::got::module_matches",
     "core::slice::raw::from_raw_parts", "verihook::engine::elf::headers",
     "verihook::engine::got::header_address", "verihook::got::visit", "UndefinedBehavior"] ++ branches) ++
  [(got_visit, ["core::array::index", "core::slice::iter", "core::iter::traits::iterator::Iterator::zip",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::zip::next",
     "verihook::engine::elf::loaded::find", "core::result::ok", "core::option::branch",
     "verihook::engine::elf::loaded_slot", "core::option::from_residual", "UndefinedBehavior",
     "verihook::engine::elf::address", "verihook::engine::elf::metadata",
     "core::slice::raw::from_raw_parts"] ++ branches),
   (got_visit_PromotedConst, ["Return"]),
   (got_find_3, ["core::ptr::null_mut", "core::ffi::c_str::as_ptr", "verihook::ih_got_find",
     "verihook::checked", "core::num::nonzero::new", "core::option::map",
     "core::option::ok_or"] ++ fallible),
   (ih_got_find, ["core::ptr::const_ptr::is_null", "core::ptr::mut_ptr::is_null", "core::ptr::null_mut"] ++ branches)] ++
  same [ih_got_find_2, ih_got_find_3]
    (["core::ptr::const_ptr::is_null", "core::ptr::mut_ptr::is_null", "core::ptr::null_mut",
     "verihook::got::find"] ++ branches)

def heavyEvents : EventTable :=
  [(engine_lifecycle_retry, "verihook::engine::lifecycle::can_overwrite_landing" :: branches),
   (engine_patch_publication, ["core::intrinsics::sub_with_overflow", "Assert", "UndefinedBehavior"] ++ branches),
   (engine_return_stack_stub, ["core::num::wrapping_add", "verihook::engine::return_stack::bias"] ++ branches),
   (alloc_site_pages, ["verihook::os::candidates", "core::array::iter::into_iter",
     "core::iter::traits::iterator::Iterator::take",
     "core::iter::traits::iterator::Iterator::find_map", "core::option::ok_or",
     "Drop(core::iter::adapters::take::Take::DropGlue)", "verihook::os::map",
     "core::result::inspect_err", "UnwindTerminate",
     "Drop(core::array::iter::IntoIter::DropGlue)"] ++ fallible),
   (alloc_site_pages_call, ["verihook::os::map", "core::result::ok"] ++ exits)] ++
  same [alloc_site_pages_call_2, release] ("verihook::os::unmap" :: exits) ++
  same [alloc_site_pages_call_mut, alloc_site_pages_call_mut_2]
    ("verihook::alloc_site_pages::call" :: exits) ++
  same [alloc_site_pages_call_once, alloc_site_pages_call_once_2]
    ("verihook::alloc_site_pages::call_mut" :: closure) ++
  same [attach, attach_got] ("verihook::open" :: exits) ++
  same [attach_2, attach_3]
    (["core::ptr::const_ptr::is_null", "core::ptr::mut_ptr::is_null", "core::ptr::null_mut",
     "verihook::engine::lifecycle::plan", "core::result::map_err", "verihook::slots",
     "Drop(verihook::sync::MutexGuard::DropGlue)",
     "Drop(core::ops::control_flow::ControlFlow::DropGlue)", "verihook::sync::read",
     "verihook::engine::registry::plan", "verihook::prepare", "verihook::sync::mark_dirty",
     "verihook::sync::mutate", "core::result::inspect_err", "verihook::set_return",
     "verihook::sync::store_release", "verihook::change", "core::result::is_ok",
     "verihook::engine::lifecycle::published", "verihook::release", "UnwindTerminate",
     "Drop(core::result::Result::DropGlue)"] ++ fallible) ++
  same [attach_call, attach_call_2, prepare_call_once_4, prepare_call_once_5]
    ("verihook::release" :: exits) ++
  [(attach_call_mut, "verihook::attach::call" :: exits),
   (attach_call_once, "verihook::ih_attach" :: exits),
   (attach_call_once_2, "verihook::attach::call_mut" :: closure),
   (attach_call_once_3, "verihook::engine::registry::reserve" :: exits),
   (attach_call_once_4, "verihook::engine::registry::take" :: exits),
   (attach_got_call_once, ["core::num::nonzero::get", "verihook::ih_got_attach"] ++ exits),
   (auto_frame, ["core::num::saturating_sub", "core::cmp::impls::max", "core::num::saturating_add",
     "core::cmp::impls::min", "core::intrinsics::sub_with_overflow", "Assert",
     "core::slice::raw::from_raw_parts", "verihook::engine::stack_args::register_only",
     "UndefinedBehavior"] ++ branches),
   (change, ["verihook::patch_text", "verihook::engine::got::exchange", "verihook::replace"] ++ branches),
   (commit_text, ["verihook::engine::abi::text_write", "verihook::commit_text::call", "verihook::os::protect",
     "verihook::checked", "verihook::sync::patch_atomics::store_u64_seq_cst",
     "verihook::sync::patch_atomics::store_u32_seq_cst", "core::slice::iter",
     "core::iter::traits::iterator::Iterator::enumerate",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::enumerate::next",
     "verihook::sync::seq_cst_fence", "verihook::sync::patch_atomics::store_u16_seq_cst",
     "core::intrinsics::add_with_overflow", "Assert", "verihook::os::flush",
     "core::ptr::write_volatile"] ++ fallible),
   (commit_text_2, ["verihook::os::vm", "verihook::engine::abi::text_write", "verihook::commit_text::call",
     "verihook::os::protect", "verihook::checked",
     "verihook::sync::patch_atomics::store_u64_seq_cst",
     "verihook::sync::patch_atomics::store_u32_seq_cst", "core::slice::iter",
     "core::iter::traits::iterator::Iterator::enumerate",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::enumerate::next",
     "verihook::sync::seq_cst_fence", "verihook::sync::patch_atomics::store_u16_seq_cst",
     "core::intrinsics::add_with_overflow", "Assert", "verihook::os::flush",
     "core::ptr::write_volatile"] ++ fallible),
   (commit_text_call, "verihook::protection" :: exits),
   (commit_text_call_mut, "verihook::commit_text::call" :: exits),
   (commit_text_call_once, "verihook::commit_text::call_mut" :: closure)] ++
  same [errno, ih_attach_call_once, ih_got_attach_call_once_2, ih_reclaim_quiescent_call_once,
        open_call_once_2, prepare_call_once_2, reclaim_quiescent_call_once,
        synthesize_call_once]
    ["Return"] ++
  [(ih_attach, ["verihook::attach", "core::result::unwrap_or_else"] ++ exits),
   (ih_got_attach, ["core::ptr::const_ptr::is_null", "core::ptr::mut_ptr::is_null", "core::ptr::null_mut",
     "verihook::pointer_perms", "core::result::and_then", "core::result::unwrap_or_else"] ++ branches),
   (ih_got_attach_call, ["verihook::sync::patch_atomics::load_usize_acquire", "verihook::attach"] ++ exits),
   (ih_got_attach_call_mut, "verihook::ih_got_attach::call" :: exits),
   (ih_got_attach_call_once, "verihook::ih_got_attach::call_mut" :: closure),
   (ih_reclaim_quiescent, ["verihook::toggle", "core::result::unwrap_or_else"] ++ exits),
   (open_call, "core::bool::then_some" :: exits),
   (open_call_mut, "verihook::open::call" :: exits),
   (open_call_once, "verihook::open::call_mut" :: closure),
   («open», ["verihook::open::call", "core::ptr::from_ref", "core::ptr::const_ptr::cast_mut",
     "core::ptr::mut_ptr::cast", "core::ptr::null_mut", "Indirect", "core::num::nonzero::new",
     "core::option::map", "core::option::ok_or", "Drop", "UnwindTerminate"] ++ branches)] ++
  same [patch_text, patch_text_2]
    (["verihook::protection", "verihook::engine::patch::replacement", "core::slice::get",
     "core::option::ok_or", "verihook::engine::patch::publication",
     "verihook::sync::patch_atomics::load_u64_seq_cst", "verihook::engine::patch::qword",
     "core::result::map_err", "verihook::with_signal_guard"] ++ fallible) ++
  [(patch_text_call, "verihook::commit_text" :: exits),
   (patch_text_call_mut, "verihook::patch_text::call" :: exits),
   (patch_text_call_once, "verihook::patch_text::call_mut" :: closure),
   (patch_text_call_once_2, ["verihook::os::single_threaded", "verihook::engine::lifecycle::live_quiescent",
     "verihook::patch_text::call"] ++ branches),
   (patch_text_call_once_3, ["verihook::os::single_threaded", "verihook::engine::lifecycle::live_quiescent",
     "verihook::os::quiesce::recover_if_pending", "verihook::patch_text::call",
     "core::intrinsics::add_with_overflow", "Assert",
     "verihook::os::quiesce::with_quiesced_threads"] ++ fallible)] ++
  same [prepare, prepare_2]
    (["core::core_arch::x86::cpuid::__cpuid", "verihook::engine::abi::osxsave", "core::bool::then",
     "core::option::unwrap_or", "verihook::engine::abi::xsave_mask",
     "verihook::sync::store_release", "verihook::check_leave", "verihook::pointer_perms",
     "verihook::page_size", "verihook::protection", "verihook::os::vm",
     "verihook::alloc_site_pages", "verihook::auto_frame", "verihook::engine::abi::select",
     "verihook::tls_offset", "verihook::engine::return_stack::stub",
     "verihook::sync::new", "core::intrinsics::add_with_overflow", "Assert",
     "core::ptr::null_mut", "core::option::map_or", "core::ptr::mut_ptr::cast",
     "core::mem::maybe_uninit::write",
     "verihook::synthesize", "core::result::and_then", "core::result::inspect_err",
     "verihook::os::flush"] ++ fallible) ++
  [(prepare_3, ["verihook::check_leave", "verihook::pointer_perms", "verihook::page_size",
     "verihook::protection", "verihook::os::vm", "verihook::alloc_site_pages",
     "verihook::auto_frame", "verihook::engine::abi::select",
     "verihook::tls_offset", "verihook::engine::return_stack::stub", "verihook::sync::new",
     "core::intrinsics::add_with_overflow", "Assert", "core::ptr::null_mut",
     "core::option::map_or", "core::ptr::mut_ptr::cast",
     "core::mem::maybe_uninit::write", "verihook::synthesize",
     "core::result::and_then", "core::result::inspect_err", "verihook::os::flush"] ++ fallible),
   (prepare_call_once, "core::core_arch::x86::xsave::_xgetbv" :: exits),
   (prepare_call_once_3, ["verihook::protection", "verihook::os::protect", "verihook::checked"] ++ fallible),
   (reclaim_quiescent, ["core::num::nonzero::get", "verihook::ih_reclaim_quiescent", "verihook::checked",
     "core::result::map_err"] ++ exits),
   (set_return, ["core::slice::get", "verihook::sync::store_release"] ++ branches),
   (sync_DirtyGuard_DropGlue, "verihook::sync::drop" :: exits),
   (sync_acquire, ["core::iter::traits::collect::into_iter", "core::iter::range::next",
     "core::sync::atomic::load", "verihook::engine::sync::gate_acquire",
     "core::sync::atomic::compare_exchange", "core::result::is_ok", "UndefinedBehavior"] ++ branches),
   (sync_finish, ["verihook::engine::sync::gate_release", "core::sync::atomic::store"] ++ exits)] ++
  same [sync_is_busy, sync_load_relaxed, sync_patch_atomics_load_u64_seq_cst]
    ("core::sync::atomic::load" :: exits) ++
  [(sync_mark_dirty, "core::sync::atomic::fetch_or" :: exits),
   (sync_mutate, ["core::sync::atomic::fetch_or", "core::cell::get", "Indirect",
     "Drop(verihook::sync::DirtyGuard::DropGlue)", "Drop", "UnwindTerminate"] ++ exits)] ++
  same [sync_new, sync_new_2, sync_new_5, sync_new_6]
    ("core::sync::atomic::new" :: exits) ++
  [(sync_new_3, "core::sync::atomic::new" :: closure),
   (sync_new_4, ["core::sync::atomic::new", "core::cell::new", "Drop(core::cell::UnsafeCell::DropGlue)",
     "Drop", "UnwindTerminate"] ++ exits)] ++
  same [sync_patch_atomics_store_u16_seq_cst, sync_patch_atomics_store_u32_seq_cst,
        sync_patch_atomics_store_u64_seq_cst, sync_reset, sync_store_relaxed]
    ("core::sync::atomic::store" :: exits) ++
  [(sync_seq_cst_fence, "core::sync::atomic::fence" :: exits),
   (sync_signal_all, ["core::sync::atomic::store", "core::sync::atomic::as_ptr", "verihook::os::futex_wake"] ++ exits),
   (sync_wait_until, ["core::iter::traits::collect::into_iter", "core::iter::range::next", "Drop", "Indirect",
     "verihook::os::now", "verihook::engine::sync::poll_should_continue",
     "verihook::os::yield_now", "UnwindTerminate"] ++ fallible),
   (synthesize_3, ["verihook::engine::abi::select", "core::slice::raw::from_raw_parts_mut",
     "core::slice::raw::from_raw_parts", "verihook::engine::patch::synthesize",
     "core::result::map_err", "verihook::engine::lifecycle::retry", "verihook::synthesize", "core::option::as_ref",
     "core::option::is_some_and", "verihook::os::pac"] ++ fallible)] ++
  same [synthesize, synthesize_2]
    (["verihook::engine::abi::select", "core::slice::raw::from_raw_parts_mut",
     "core::slice::raw::from_raw_parts", "verihook::engine::patch::synthesize",
     "core::result::map_err", "verihook::engine::lifecycle::retry", "verihook::synthesize",
     "verihook::engine::patch::has_endbr64", "verihook::os::ibt"] ++ fallible) ++
  [(synthesize_4, ["verihook::engine::abi::select", "core::slice::raw::from_raw_parts_mut",
     "core::slice::raw::from_raw_parts", "verihook::engine::patch::synthesize",
     "core::result::map_err", "verihook::engine::lifecycle::retry", "verihook::synthesize", "verihook::os::bti",
     "core::option::as_ref", "core::option::is_some_and", "verihook::os::pac"] ++ fallible),
   (with_signal_guard, ["verihook::os::mask_signals", "Indirect", "verihook::os::restore_signals",
     "Drop(core::result::Result::DropGlue)", "Drop", "UnwindTerminate"] ++ fallible),
   (sync_drop_2, "core::sync::atomic::fetch_and" :: branches),
   (call_once, "verihook::GotSlot" :: closure),
   (call_once_2, "verihook::errno" :: closure)]

def linuxEvents : EventTable :=
  [(os_NR, ["Switch", "Goto", "Return"]),
   (os_aux_value, ["core::mem::size_of_val", "verihook::os::with_proc", "core::mem::size_of", "Assert",
     "core::slice::get", "core::option::ok_or", "verihook::engine::layout::aux",
     "core::result::map_err"] ++ fallible),
   (os_aux_value_call_once, ["core::iter::traits::collect::into_iter", "core::iter::range::next",
     "core::slice::as_mut_ptr", "verihook::os::sys", "verihook::engine::abi::read_step",
     "UndefinedBehavior"] ++ branches),
   (os_bti, ["verihook::os::aux_value", "verihook::os::each_line", "core::option::ok_or"] ++ fallible),
   (os_bti_call_mut, ["verihook::os::guarded", "core::option::is_some"] ++ fallible),
   (os_bti_call_once, "verihook::os::bti::call_mut" :: closure),
   (os_candidates_2, ["core::num::checked_add", "core::option::ok_or", "verihook::os::each_line"] ++ fallible),
   (os_candidates_call_mut, ["verihook::engine::maps::parse_line", "verihook::engine::maps::cover",
     "verihook::engine::layout::candidate", "verihook::engine::layout::larger"] ++ branches),
   (os_candidates_call_once_3, "verihook::os::candidates::call_mut" :: closure),
   (os_check_leave, ["verihook::os::sys", "verihook::engine::abi::check_leave"] ++ exits),
   (os_each_line, ["verihook::os::with_proc", "Drop", "Drop(verihook::os::each_line::Closure1::DropGlue)",
     "UnwindTerminate"] ++ exits)] ++
  same [os_each_line_Closure1_DropGlue, os_read_proc_once_Closure_DropGlue] ("Drop" :: exits) ++
  [(os_each_line_Closure_call, ["core::slice::as_mut_ptr", "verihook::os::sys"] ++ exits),
   (os_each_line_Closure_call_mut, "verihook::os::each_line::Closure::call" :: exits),
   (os_each_line_Closure_call_once, "verihook::os::each_line::Closure::call_mut" :: closure)] ++
  same [os_each_line_call, os_each_line_read_call_mut, os_futex_wait_EAGAIN_2,
        os_futex_wait_ETIMEDOUT_2, os_futex_wait_FUTEX_WAIT_PRIVATE,
        os_mask_signals_PromotedConst, os_park_handler_addr, os_vm_2]
    ["Return"] ++
  [(os_each_line_call_mut, "verihook::os::each_line::call" :: exits),
   (os_each_line_call_once, "verihook::os::each_line::call_mut" :: closure),
   (os_each_line_call_once_2, ["verihook::os::each_line::call", "verihook::os::each_line_read",
     "Drop(verihook::os::each_line::Closure1::DropGlue)", "Drop", "UnwindTerminate"] ++ exits),
   (os_each_line_read, ["core::iter::traits::collect::into_iter", "core::iter::range::next", "Drop", "Indirect",
     "core::slice::get", "core::option::ok_or", "core::slice::is_empty", "core::slice::iter",
     "core::slice::iter::position", "core::slice::len", "core::option::map_or",
     "core::slice::split_at_checked", "verihook::engine::maps::push_line", "UnwindTerminate"] ++ fallible),
   (os_each_line_read_call_once, "verihook::os::each_line_read::call_mut" :: closure),
   (os_each_line_read_call_once_2, ["core::intrinsics::add_with_overflow", "Assert", "UndefinedBehavior"] ++ exits),
   (os_flush_2, "InlineAsm" :: closure),
   (os_flush_3, ["InlineAsm", "verihook::engine::abi::cache_lines", "core::intrinsics::sub_with_overflow",
     "Assert", "core::iter::traits::iterator::Iterator::step_by",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::step_by::next",
     "UndefinedBehavior"] ++ branches)] ++
  same [os_futex_wake_2, os_unmap_2] ("verihook::os::sys" :: exits) ++
  [(os_getdents64, ["core::slice::as_mut_ptr", "core::slice::len", "verihook::os::sys"] ++ exits),
   (os_guarded, ["core::slice::strip_prefix", "core::slice::split",
     "core::iter::traits::iterator::Iterator::any", "verihook::engine::maps::parse_line",
     "core::option::is_some", "verihook::engine::maps::lookup", "core::result::is_ok",
     "verihook::engine::maps::next_vma"] ++ fallible),
   (os_ibt_2, ["verihook::os::each_line", "core::result::is_err"] ++ exits),
   (os_map_2, ["verihook::engine::abi::map_flags", "verihook::os::sys",
     "verihook::engine::abi::accepted_address", "verihook::os::unmap"] ++ branches),
   (os_mask_signals_2, ["verihook::engine::abi::signal_args", "verihook::os::sys", "verihook::checked"] ++ exits),
   (os_now_2, ["core::slice::as_mut_ptr", "verihook::os::sys", "Assert",
     "verihook::engine::abi::clock_ns"] ++ branches),
   (os_pac_2, "verihook::os::aux_value" :: fallible),
   (os_page_size_2, "verihook::os::aux_value" :: exits)] ++
  same [os_park_sigaction, os_park_sigaction_2] ("verihook::os::park_handler_addr" :: exits) ++
  [(os_perms_3, ["verihook::os::each_line", "core::option::ok_or"] ++ fallible),
   (os_perms_call_mut, ["verihook::engine::maps::lookup", "core::result::ok", "core::option::is_some"] ++ exits),
   (os_perms_call_once, "verihook::os::perms::call_mut" :: closure),
   (os_pid_2, ["verihook::os::sys", "verihook::engine::abi::owner_pid"] ++ exits),
   (os_protect_2, "verihook::os::syscall" :: exits),
   (os_read_proc_once, ["verihook::os::with_proc", "core::result::ok", "core::option::branch", "Switch",
     "Drop(core::option::Option::DropGlue)",
     "Drop(core::ops::control_flow::ControlFlow::DropGlue)", "Drop",
     "core::option::from_residual", "UnwindTerminate", "UndefinedBehavior",
     "Drop(core::result::Result::DropGlue)",
     "Drop(verihook::os::read_proc_once::Closure::DropGlue)"] ++ exits),
   (os_read_proc_once_call_once, ["core::mem::maybe_uninit::uninit", "core::mem::maybe_uninit::as_mut_ptr",
     "core::ptr::mut_ptr::cast", "core::iter::traits::collect::into_iter",
     "core::iter::range::next", "Drop(verihook::os::read_proc_once::Closure::DropGlue)",
     "core::ptr::mut_ptr::add", "core::intrinsics::sub_with_overflow", "Assert",
     "verihook::os::sys", "core::intrinsics::add_with_overflow",
     "core::slice::raw::from_raw_parts", "Indirect", "Drop(core::option::Option::DropGlue)",
     "Drop", "UnwindTerminate", "UndefinedBehavior"] ++ branches),
   (os_restore_rt, ["InlineAsm", "UndefinedBehavior"]),
   (os_restore_signals_2, ["verihook::engine::abi::signal_args", "verihook::os::sys"] ++ exits),
   (os_sigaction, ["core::option::map_or", "core::slice::as_mut_ptr", "core::iter::traits::collect::into_iter",
     "core::iter::range::next", "verihook::os::sys", "UndefinedBehavior"] ++ branches),
   (os_sigaction_call_once, "core::slice::as_ptr" :: exits),
   (os_single_threaded_2, ["verihook::os::each_line", "core::result::is_ok"] ++ branches),
   (os_single_threaded_call_mut, ["core::slice::starts_with", "verihook::engine::maps::single_threaded"] ++ branches),
   (os_single_threaded_call_once, "verihook::os::single_threaded::call_mut" :: closure),
   (os_with_proc, ["core::ffi::c_str::as_ptr", "verihook::engine::abi::open_args", "verihook::os::sys",
     "Indirect", "Drop(core::result::Result::DropGlue)", "Drop", "UnwindTerminate"] ++ branches)]

def darwinEvents : EventTable :=
  [(os_apply, ["verihook::engine::abi::flags", "verihook::engine::abi::mach_protection",
     "verihook::engine::abi::addr", "verihook::engine::abi::size", "Indirect"] ++ exits),
   (os_candidates, ["verihook::os::vm", "verihook::os::perms", "verihook::os::region", "core::result::ok",
     "core::option::filter", "core::option::map_or", "verihook::engine::layout::search",
     "core::iter::traits::collect::into_iter", "core::iter::range::next",
     "verihook::engine::layout::candidate"] ++ fallible),
   (os_candidates_call_once, ["Switch", "Goto", "Return"])] ++
  same [os_candidates_call_once_2, os_futex_wait_EAGAIN, os_futex_wait_ETIMEDOUT,
        os_futex_wait_ULOCK_WAIT_NO_ERRNO, os_futex_wake_ULOCK_WAKE_ALL,
        os_futex_wake_ULOCK_WAKE_ONE, os_ibt, os_mask_signals, os_now_CLOCK_MONOTONIC,
        os_pac, os_restore_signals, os_single_threaded, os_vm_RTLD_DEFAULT]
    ["Return"] ++
  [(os_flush, ["core::intrinsics::sub_with_overflow", "Assert", "Indirect", "UndefinedBehavior"] ++ exits),
   (os_futex_wait, ["verihook::engine::sync::darwin_wait_micros", "verihook::os::__ulock_wait"] ++ branches),
   (os_futex_wake, "verihook::os::__ulock_wake" :: branches),
   (os_map, ["verihook::os::mmap", "verihook::engine::abi::accepted_address", "verihook::os::unmap"] ++ branches),
   (os_now, ["verihook::os::clock_gettime", "Assert",
     "verihook::engine::abi::clock_ns"] ++ branches),
   (os_page_size, "verihook::os::getpagesize" :: exits),
   (os_perms, ["core::num::checked_add", "core::option::ok_or", "core::iter::traits::collect::into_iter",
     "core::iter::range::next", "verihook::os::region", "core::option::get_or_insert",
     "verihook::engine::maps::cover"] ++ fallible),
   (os_perms_2, ["verihook::os::vm", "verihook::os::perms"] ++ fallible),
   (os_pid, ["verihook::os::getpid", "verihook::engine::abi::owner_pid"] ++ exits),
   (os_protect, ["verihook::engine::abi::addr", "verihook::engine::abi::size", "verihook::engine::abi::flags",
     "verihook::os::spares_callees", "verihook::os::apply", "verihook::os::perms",
     "core::result::unwrap_or", "verihook::engine::abi::revert", "verihook::protection"] ++ branches),
   (os_region, ["core::mem::maybe_uninit::uninit", "core::slice::as_mut_ptr", "core::ptr::mut_ptr::cast",
     "Indirect", "Assert", "core::mem::maybe_uninit::assume_init", "core::num::checked_add",
     "core::option::ok_or"] ++ fallible),
   (os_spares_callees, ["core::array::iter::into_iter", "core::iter::traits::iterator::Iterator::all",
     "Drop(core::array::iter::IntoIter::DropGlue)", "UnwindTerminate"] ++ exits),
   (os_spares_callees_Closure_call_once, ["verihook::engine::abi::addr", "verihook::engine::abi::size",
     "verihook::engine::abi::page_disjoint"] ++ branches),
   (os_spares_callees_call_mut, ["verihook::os::region", "core::result::is_ok_and"] ++ exits),
   (os_spares_callees_call_once, "verihook::os::spares_callees::call_mut" :: closure),
   (os_tid, ["verihook::os::pthread_self", "verihook::os::pthread_mach_thread_np"] ++ branches),
   (os_unmap, "verihook::os::munmap" :: exits),
   (os_vm, ["verihook::os::vm::call", "core::intrinsics::transmute", "verihook::os::page_size"] ++ fallible),
   (os_vm_call, ["core::ffi::c_str::as_ptr", "verihook::os::dlsym", "core::ptr::mut_ptr::is_null",
     "core::bool::then_some", "core::option::ok_or"] ++ exits),
   (os_vm_call_mut, "verihook::os::vm::call" :: exits),
   (os_vm_call_once, "verihook::os::vm::call_mut" :: closure),
   (os_yield_now, "verihook::os::sched_yield" :: exits)]

def quiesceEvents : EventTable :=
  same [os_quiesce_LEAVING, os_quiesce_PENDING_OLD, os_quiesce_SLOTS,
        os_quiesce_blocked_call_once, os_quiesce_drain_slots_Closure_PromotedConst,
        os_quiesce_drain_slots_Closure_call_once, os_quiesce_invite_call_once,
        os_quiesce_scan_PromotedConst, os_quiesce_scan_PromotedConst1,
        os_quiesce_settle_call_mut_2, os_quiesce_settle_call_once_4,
        os_quiesce_status_field_call_once_2,
        os_quiesce_with_quiesced_threads_PromotedConst,
        os_quiesce_with_quiesced_threads_call_once_3]
    ["Return"] ++
  same [os_quiesce_PENDING_SIG, os_quiesce_PENDING_USED, os_quiesce_QUIESCE_LOCK, os_quiesce_WAKE,
        os_quiesce_WRITER_PID, os_quiesce_WRITER_TID, os_quiesce_new]
    ("verihook::sync::new" :: exits) ++
  [(os_quiesce_acquire_round, ["verihook::os::now", "core::num::saturating_add", "verihook::os::pid", "verihook::os::tid",
     "verihook::sync::acquire", "verihook::os::quiesce::recover_pending"] ++ fallible),
   (os_quiesce_all_still_parked, ["core::slice::iter", "core::iter::traits::iterator::Iterator::take",
     "core::iter::traits::iterator::Iterator::all"] ++ exits),
   (os_quiesce_all_still_parked_call_mut, "verihook::sync::load_acquire" :: exits),
   (os_quiesce_all_still_parked_call_once, "verihook::os::quiesce::all_still_parked::call_mut" :: closure),
   (os_quiesce_blocked, ["verihook::engine::maps::format_proc_status", "core::slice::get", "core::option::ok_or",
     "core::ffi::c_str::from_bytes_with_nul", "core::result::map_err",
     "verihook::os::quiesce::status_field", "verihook::engine::maps::signal_is_blocked"] ++ fallible)] ++
  same [os_quiesce_clear_pending, os_quiesce_retire]
    ("verihook::sync::store_release" :: exits) ++
  [(os_quiesce_commit_if_parked, ["verihook::os::quiesce::all_still_parked", "core::option::take", "core::option::ok_or",
     "Drop", "Indirect", "Drop(core::ops::control_flow::ControlFlow::DropGlue)",
     "UnwindTerminate", "Drop(core::result::Result::DropGlue)",
     "Drop(core::option::Option::DropGlue)"] ++ fallible),
   (os_quiesce_drain_slots, ["core::slice::iter", "core::iter::traits::iterator::Iterator::take",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::take::next",
     "verihook::sync::load_acquire", "verihook::sync::wait_until",
     "verihook::os::quiesce::retire", "UndefinedBehavior"] ++ branches),
   (os_quiesce_drain_slots_call_mut, ["verihook::os::tgkill", "verihook::os::quiesce::task_starttime", "core::option::is_some_and",
     "verihook::sync::load_acquire", "verihook::os::quiesce::blocked", "core::result::eq",
     "verihook::engine::lifecycle::drained"] ++ branches),
   (os_quiesce_drain_slots_call_once, "verihook::os::quiesce::drain_slots::call_mut" :: closure),
   (os_quiesce_finish, ["verihook::os::quiesce::release", "core::result::is_ok",
     "verihook::os::quiesce::restore_disposition", "verihook::sync::store_release",
     "verihook::os::quiesce::clear_pending", "verihook::engine::lifecycle::finish",
     "verihook::sync::finish"] ++ branches),
   (os_quiesce_install, ["verihook::os::park_sigaction", "core::ops::range::new",
     "core::iter::traits::iterator::Iterator::rev", "core::iter::traits::collect::into_iter",
     "core::iter::adapters::rev::next", "verihook::os::sigaction", "Assert",
     "verihook::os::quiesce::save_pending", "core::result::inspect_err",
     "core::array::equality::ne", "verihook::os::quiesce::restore_disposition",
     "verihook::os::quiesce::clear_pending"] ++ fallible),
   (os_quiesce_install_call_once, "verihook::os::quiesce::clear_pending" :: exits),
   (os_quiesce_invite, ["core::slice::iter", "core::iter::traits::iterator::Iterator::take",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::take::next",
     "core::slice::get", "core::option::ok_or", "verihook::os::quiesce::blocked",
     "core::result::map_err", "verihook::os::quiesce::task_starttime",
     "verihook::sync::store_relaxed", "verihook::sync::store_release",
     "verihook::os::quiesce::signal", "verihook::os::quiesce::retire",
     "core::intrinsics::add_with_overflow", "Assert", "verihook::sync::load_acquire",
     "verihook::engine::lifecycle::slot_invite_action"] ++ fallible),
   (os_quiesce_park_all, ["core::iter::traits::collect::into_iter", "core::iter::range::next",
     "verihook::os::quiesce::park_all::call", "verihook::os::with_proc", "core::slice::get",
     "core::option::ok_or", "verihook::engine::lifecycle::snapshot", "verihook::os::now",
     "core::slice::iter", "core::slice::iter::all", "core::slice::iter::into_iter",
     "core::slice::iter::next", "verihook::sync::wait_until"] ++ fallible),
   (os_quiesce_park_all_call, "verihook::os::quiesce::status_field" :: exits),
   (os_quiesce_park_all_call_2, ["verihook::sync::load_acquire", "verihook::engine::lifecycle::slot_parked_outside"] ++ exits)] ++
  same [os_quiesce_park_all_call_mut, os_quiesce_park_all_call_mut_2]
    ("verihook::os::quiesce::park_all::call" :: exits) ++
  [(os_quiesce_park_all_call_mut_3, ["verihook::sync::load_acquire", "verihook::sync::load_relaxed", "verihook::os::tgkill"] ++ branches)] ++
  same [os_quiesce_park_all_call_once, os_quiesce_park_all_call_once_3,
        os_quiesce_park_all_call_once_4]
    ("verihook::os::quiesce::park_all::call_mut" :: closure) ++
  [(os_quiesce_park_all_call_once_2, "verihook::os::quiesce::scan" :: exits),
   (os_quiesce_recover_if_pending, ["verihook::sync::is_busy", "verihook::os::quiesce::acquire_round", "verihook::sync::finish"] ++ fallible),
   (os_quiesce_recover_pending, ["verihook::sync::signal_all", "verihook::sync::store_release",
     "verihook::sync::load_acquire", "core::array::into_iter", "core::slice::iter::next",
     "verihook::os::quiesce::retire", "UndefinedBehavior",
     "verihook::os::quiesce::drain_slots", "core::result::is_err", "core::array::each_ref",
     "core::array::map", "verihook::os::quiesce::restore_disposition",
     "verihook::sync::finish", "verihook::os::quiesce::clear_pending"] ++ branches),
   (os_quiesce_release, ["verihook::sync::signal_all", "verihook::os::now", "core::num::saturating_add",
     "verihook::os::quiesce::drain_slots"] ++ fallible),
   (os_quiesce_restore_disposition, ["verihook::os::park_handler_addr", "verihook::os::sigaction", "core::result::is_ok_and"] ++ exits),
   (os_quiesce_restore_disposition_call_once, ["Assert", "verihook::os::sigaction", "core::result::is_ok"] ++ branches),
   (os_quiesce_save_pending, ["core::slice::len", "core::iter::traits::iterator::Iterator::rev",
     "core::iter::traits::collect::into_iter", "core::iter::adapters::rev::next",
     "verihook::sync::store_release", "Assert", "UndefinedBehavior"] ++ branches),
   (os_quiesce_scan, ["core::iter::traits::collect::into_iter", "core::iter::range::next", "verihook::os::now",
     "verihook::os::getdents64", "core::slice::get", "core::option::ok_or",
     "core::slice::is_empty", "verihook::engine::maps::parse_dirent64",
     "core::cmp::impls::eq", "verihook::engine::maps::parse_uint",
     "verihook::os::quiesce::invite", "core::intrinsics::add_with_overflow", "Assert"] ++ fallible),
   (os_quiesce_settle, ["verihook::sync::store_release", "core::iter::traits::collect::into_iter",
     "core::iter::range::next", "verihook::sync::reset", "verihook::os::quiesce::park_all",
     "core::iter::traits::iterator::Iterator::rev",
     "core::iter::traits::iterator::Iterator::any", "verihook::os::quiesce::release",
     "core::result::is_err", "verihook::sync::wait_until", "verihook::os::now",
     "core::result::is_ok_and", "core::result::and_then", "UndefinedBehavior"] ++ branches),
   (os_quiesce_settle_Closure_call_once, "Assert" :: exits),
   (os_quiesce_settle_call, ["verihook::os::sigaction", "core::result::is_ok_and"] ++ exits),
   (os_quiesce_settle_call_mut, "verihook::os::quiesce::settle::call" :: exits)] ++
  same [os_quiesce_settle_call_once, os_quiesce_settle_call_once_3]
    ("verihook::os::quiesce::settle::call_mut" :: closure) ++
  [(os_quiesce_settle_call_once_2, "verihook::os::quiesce::commit_if_parked" :: exits),
   (os_quiesce_signal, "verihook::os::tgkill" :: exits),
   (os_quiesce_status_field, ["verihook::os::each_line", "core::result::map_err", "core::option::and_then",
     "verihook::engine::maps::unique_field", "verihook::engine::maps::parse_uint"] ++ fallible),
   (os_quiesce_status_field_call_mut, ["core::slice::strip_prefix", "core::option::map", "core::option::is_some",
     "core::slice::len", "core::slice::get_mut", "core::option::ok_or",
     "core::slice::copy_from_slice"] ++ fallible),
   (os_quiesce_status_field_call_once, "verihook::os::quiesce::status_field::call_mut" :: closure),
   (os_quiesce_status_field_call_once_3, "core::slice::get" :: exits),
   (os_quiesce_task_starttime, ["verihook::engine::maps::format_proc_status", "Assert", "core::slice::get",
     "core::option::branch", "core::ffi::c_str::from_bytes_with_nul", "core::result::ok",
     "verihook::os::read_proc_once", "core::option::from_residual", "UndefinedBehavior"] ++ branches),
   (os_quiesce_with_quiesced_threads, ["verihook::os::quiesce::acquire_round", "Drop", "core::iter::traits::collect::into_iter",
     "core::iter::range::next", "Drop(core::option::Option::DropGlue)",
     "verihook::os::quiesce::install", "core::result::inspect_err", "core::result::map_err",
     "verihook::os::quiesce::settle", "core::result::is_err", "verihook::os::now",
     "core::result::is_ok_and", "verihook::os::quiesce::finish", "core::result::eq",
     "core::intrinsics::sub_with_overflow", "Assert", "UnwindTerminate"] ++ fallible),
   (os_quiesce_with_quiesced_threads_call, ["Switch", "Goto", "Return"]),
   (os_quiesce_with_quiesced_threads_call_mut, "verihook::os::quiesce::with_quiesced_threads::call" :: exits),
   (os_quiesce_with_quiesced_threads_call_once, "verihook::os::quiesce::with_quiesced_threads::call_mut" :: closure),
   (os_quiesce_with_quiesced_threads_call_once_2, "verihook::sync::finish" :: exits)]

-- Locations of aggregate construction and dispatch can differ (e.g. Read).
-- Each row gives the caller, body, constructor PC, variant, byte offset and call PC.
abbrev Site := String × Body × Nat × String × Nat × Nat

def linuxSites : List Site := [
  ("verihook::os::aux_value::call_once", os_aux_value_call_once, 5, "Sys::Read", 43, 6),
  ("verihook::os::check_leave", os_check_leave, 0, "Sys::Shadow", 381, 0),
  ("verihook::os::each_line::Closure::call", os_each_line_Closure_call, 0, "Sys::Read", 95, 1),
  ("verihook::os::futex_wait", os_futex_wait_2, 3, "Sys::Futex", 387, 3),
  ("verihook::os::futex_wake", os_futex_wake_2, 0, "Sys::Futex", 428, 0),
  ("verihook::os::getdents64", os_getdents64, 2, "Sys::Tasks", 192, 2),
  ("verihook::os::map", os_map_2, 1, "Sys::Map", 222, 1),
  ("verihook::os::mask_signals", os_mask_signals_2, 1, "Sys::Mask", 189, 1),
  ("verihook::os::now", os_now_2, 1, "Sys::Clock", 252, 1),
  ("verihook::os::pid", os_pid_2, 0, "Sys::Pid", 59, 0),
  ("verihook::os::protect", os_protect_2, 0, "Call::Protect", 133, 0),
  ("verihook::os::read_proc_once::call_once", os_read_proc_once_call_once, 8, "Sys::Read", 43, 11),
  ("verihook::os::restore_signals", os_restore_signals_2, 1, "Sys::Mask", 168, 1),
  ("verihook::os::sigaction", os_sigaction, 7, "Sys::Action", 63, 7),
  ("verihook::os::sys", os_sys, 0, "Call::Sys", 111, 0),
  ("verihook::os::tgkill", os_tgkill, 0, "Sys::Signal", 41, 0),
  ("verihook::os::tid", os_tid_2, 0, "Sys::Tid", 60, 0),
  ("verihook::os::unmap", os_unmap_2, 0, "Sys::Unmap", 59, 0),
  ("verihook::os::with_proc", os_with_proc, 0, "Sys::Open", 59, 2),
  ("verihook::os::with_proc", os_with_proc, 8, "Sys::Close", 79, 8),
  ("verihook::os::yield_now", os_yield_now_2, 0, "Sys::Yield", 59, 0)]

def operationAt (f : Body) (pc offset : Nat) (fragment : String) : Bool :=
  match f.code[pc]? with
  | none => false
  | some b => fragment.toByteArray.data.toList.isPrefixOf
      (b.operations.toByteArray.data.toList.drop offset)

def checkSite : Site → Bool
  | (name, f, pc, tag, offset, call) =>
    operationAt f pc offset (tag ++ " {") &&
    (f.code.zipIdx.filter (fun (b, _) => b.event == "verihook::os::sys" ||
      b.event == "verihook::os::syscall")).map Prod.snd ==
      (if name == "verihook::os::with_proc" then [2, 8] else [call]) &&
    (f.code[call]?).map Block.event == some
      (if tag == "Call::Protect" || tag == "Call::Sys" then "verihook::os::syscall"
       else "verihook::os::sys")

def LinuxSitesChecked : Prop :=
  constructors = linuxSites.map (fun (name, f, pc, tag, _, _) => (name, f, pc, tag)) ∧
  ∀ site ∈ linuxSites, checkSite site = true

-- For any call to a named adapter on a checked walk, limit the variants
-- constructed by that callee. This is one edge of composition, not dataflow.
def CallsSelecting (rows : EventTable) (tags : List String) : Prop :=
  ∀ p ∈ rows, ∀ c ∈ constructors, c.2.2.2 ∉ tags → Excludes p.1 c.1

def Selects (names tags : List String) : Prop :=
  ∀ c ∈ constructors, c.1 ∈ names → c.2.2.2 ∈ tags

theorem Restricted.calls_selecting {rows os extra tags}
    (paths : Restricted rows os extra) (allowed : Selects os tags)
    (names : constructors.all (fun c => osEvent c.1) = true) :
    CallsSelecting rows tags := by
  intro p hp c hc absent
  exact paths p hp _ (.inl ⟨List.all_eq_true.mp names _ hc, fun h => absent (allowed c hc h)⟩)

theorem selects_only {names tags : List String}
    (h : constructors.all (fun c => !names.contains c.1 || tags.contains c.2.2.2) = true) :
    Selects names tags := by
  intro c hc mem
  have := List.all_eq_true.mp h c hc
  simpa [mem] using this

-- The common dispatcher inspects both variants. This is distinct from
-- constructing a protection request in the park or lock path.
def RawDispatch (f : Body) : Prop :=
  operationAt f 1 53 "Call::Sys)._0" = true ∧
  operationAt f 2 49 "Call::Protect)._0" = true

def LinuxNumbers : Prop :=
  numbersLinuxX86 = [("Map", 9), ("Unmap", 11), ("Open", 257), ("Read", 0), ("Close", 3),
    ("Mask", 14), ("Shadow", 158), ("Action", 13), ("Pid", 39), ("Tid", 186), ("Tasks", 217),
    ("Signal", 234), ("Futex", 202), ("Clock", 228), ("Yield", 24)] ∧
  numbersLinuxArm = [("Map", 222), ("Unmap", 215), ("Open", 56), ("Read", 63), ("Close", 57),
    ("Mask", 135), ("Action", 134), ("Pid", 172), ("Tid", 178), ("Tasks", 61), ("Signal", 131),
    ("Futex", 98), ("Clock", 113), ("Yield", 124)]

def darwinSymbols := ["mach_vm_protect", "mach_vm_region_recurse", "sys_icache_invalidate"].map
  fun name => name.toByteArray.data.toList ++ [0]

def DarwinSymbolsChecked : Prop :=
  symbolsDarwinX86 = darwinSymbols ∧ symbolsDarwinArm = darwinSymbols ∧
  (os_vm.code.zipIdx.filter (fun (b, _) => b.event == "verihook::os::vm::call")).map Prod.snd =
    [0, 3, 6] ∧
  operationAt os_vm 0 332 "verihook::os::vm::{promoted_const}" = true ∧
  operationAt os_vm 3 337 "verihook::os::vm::{promoted_const#1}" = true ∧
  operationAt os_vm 6 341 "verihook::os::vm::{promoted_const#2}" = true ∧
  operationAt os_apply 2 81 "(*self).protect_fn; storage_live(_9); _9 = copy mach_task_self_;" = true ∧
  operationAt os_region 3 67 "mach_task_self_;" = true ∧
  operationAt os_region 3 135 "(*self).query;" = true ∧
  operationAt os_flush 0 64 "(*self).invalidate;" = true

def asmOperations (f : Body) : List String :=
  (f.code.filter fun b => b.event == "InlineAsm").map Block.operations

-- Pin the complete inline assembly blocks, including the separate signal restorer.
def AssemblyChecked : Prop :=
  asmOperations sign = [
    "storage_live(_0); storage_live(_3); _3 = copy sp; asm!(\".arch_extension pauth\\npacia {0}, {1}\", inout(reg) copy addr => addr, in(reg) move _3, options(preserves_flags, nostack)) -> fallthrough: bb1, unwind: bb2;"] ∧
  asmOperations authenticate = [
    "storage_live(_0); storage_live(_3); _3 = copy sp; asm!(\".arch_extension pauth\\nautia {0}, {1}\", inout(reg) copy addr => addr, in(reg) move _3, options(preserves_flags, nostack)) -> fallthrough: bb1, unwind: bb2;"] ∧
  asmOperations strip_pac = [
    "storage_live(_0); asm!(\"hint #7\", inout(\"x30\") copy pc => pc, options(nomem, preserves_flags, nostack)) -> fallthrough: bb1, unwind: bb2;"] ∧
  asmOperations os_syscall = [
    "_45 = copy args_3[copy _46]; asm!(\"svc 0\", in(\"x8\") move _29, inlateout(\"x0\") move _30 => ret, in(\"x1\") move _33, in(\"x2\") move _36, in(\"x3\") move _39, in(\"x4\") move _42, in(\"x5\") move _45, options(nostack)) -> fallthrough: bb15, unwind: bb16;"] ∧
  asmOperations os_syscall_2 = [
    "_45 = copy args_3[copy _46]; asm!(\"syscall\", inlateout(\"ax\") move _29 => ret, in(\"di\") move _30, in(\"si\") move _33, in(\"dx\") move _36, in(\"r10\") move _39, in(\"r8\") move _42, in(\"r9\") move _45, lateout(\"cx\") _, lateout(\"r11\") _, options(nostack)) -> fallthrough: bb15, unwind: bb16;"] ∧
  asmOperations os_flush_2 = [
    "storage_live(_0); // Serialize the writer. Other CPUs still need a synchronized restart. asm!(\"mfence\\nmov rsi, rbx\\ncpuid\\nmov rbx, rsi\", inout(\"ax\") const 0i32 => _, out(\"cx\") _, out(\"dx\") _, out(\"si\") _, options(nostack)) -> fallthrough: bb1, unwind: bb2;"] ∧
  asmOperations os_flush_3 = [
    "storage_live(_0); storage_live(_17); storage_live(_24); storage_live(_35); storage_live(_42); storage_live(ctr); // SAFETY: The caller supplies a mapped interval for cache maintenance. asm!(\"mrs {0}, ctr_el0\", out(reg) ctr, options(nostack)) -> fallthrough: bb1, unwind: bb32;",
    "storage_dead(_23); storage_dead(_21); storage_dead(iter_20); storage_dead(_9); asm!(\"dsb ish\", options(nostack)) -> fallthrough: bb10, unwind: bb25;",
    "storage_dead(_41); storage_dead(_39); storage_dead(iter_38); storage_dead(_27); asm!(\"dsb ish\\nisb\", options(nostack)) -> fallthrough: bb18, unwind: bb19;",
    "storage_live(addr_43); addr_43 = copy (_39 as variant Option::Some)._0; storage_live(_44); _44 = copy addr_43; asm!(\"ic ivau, {0}\", in(reg) move _44, options(nostack)) -> fallthrough: bb21, unwind: bb22;",
    "storage_live(addr_25); addr_25 = copy (_21 as variant Option::Some)._0; storage_live(_26); _26 = copy addr_25; asm!(\"dc cvau, {0}\", in(reg) move _26, options(nostack)) -> fallthrough: bb27, unwind: bb28;"] ∧
  asmOperations os_restore_rt = [
    "storage_live(_0); naked_asm!(\"mov eax, 15\\nsyscall\") -> unwind: bb1;"]

end Flow.Runtime
