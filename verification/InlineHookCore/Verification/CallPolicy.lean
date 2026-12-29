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

-- Constants, compile-time assertions, default methods and trait implementations.
def supportEvents : EventTable :=
  same [«ARM», «ARM_2», «GotSlot», «Handler_on_entry», «Handler_on_leave», «Handler_on_replace»,
    «RETURN_SITES», «assert_fields_are_eq», «assert_fields_are_eq_2», «clone», «clone_2», «clone_3»,
    «set_override»] ["Return"] ++
  same [«CONTROL», «IH_XSAVE_MASK»] ("verihook::sync::new" :: exits) ++
  same [«MACHINE», «eq»] ["Goto", "Return", "Switch"] ++
  same [«_», «__2»] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::mem::size_of", "core::panicking::panic"] ++ branches) ++
  same [«default»] ("core::default::default" :: exits) ++
  same [«eq_2»] ("core::num::nonzero::eq" :: exits) ++
  same [«fmt»] ("core::fmt::debug_struct_field4_finish" :: exits) ++
  same [«fmt_2»] ("core::fmt::debug_struct_field1_finish" :: exits) ++
  same [«panic»] ["UndefinedBehavior", "UnwindResume", "verihook::ih_unreachable_panic"] ++
  same [«sync__»] (["Switch", "UndefinedBehavior", "core::panicking::panic"] ++ exits)

-- Independent, fixed sets for the engine, including helpers shared with other policies.
def engineEvents : EventTable :=
  same [engine_aarch64_branch] ("verihook::engine::aarch64::relocate" :: exits) ++
  same [engine_aarch64_class, engine_abi_accepted_address, engine_abi_check_leave, engine_abi_fast_frame,
    engine_abi_fast_gpr, engine_abi_linux_flags, engine_abi_mach_protection, engine_abi_map_flags,
    engine_abi_original, engine_abi_owner_pid, engine_abi_revert, engine_abi_select, engine_abi_sigprocmask,
    engine_abi_slot_write, engine_abi_text_write, engine_elf_metadata, engine_elf_pointer_kind,
    engine_got_exchange, engine_got_exchange_result, engine_got_slot_action, engine_got_valid_slot,
    engine_hotpatch_validate_call_mut, engine_layout_larger, engine_layout_slot, engine_layout_smaller,
    engine_lifecycle_can_overwrite_landing, engine_lifecycle_decode, engine_lifecycle_drained,
    engine_lifecycle_finish, engine_lifecycle_live_quiescent, engine_lifecycle_pc_disjoint,
    engine_lifecycle_permitted, engine_lifecycle_published, engine_lifecycle_slot_invite_action,
    engine_lifecycle_transition, engine_maps_next_vma, engine_maps_unique_field, engine_patch_branch_class,
    engine_registry_conflicts, engine_return_stack_bias, engine_return_stack_bypassed,
    engine_return_stack_enter, engine_return_stack_owns_frame, engine_return_stack_saved_pc,
    engine_stack_args_eq, engine_stack_args_with_sp, engine_sync_event_should_wait, engine_sync_needs_wake,
    engine_sync_poll_should_continue, engine_thunk_mode, engine_x86_expanded, engine_x86_extended,
    engine_x86_plain] ["Goto", "Return", "Switch"] ++
  same [engine_aarch64_landing] (["Drop(core::array::iter::IntoIter::DropGlue)",
    "Drop(core::iter::adapters::enumerate::Enumerate::DropGlue)", "UndefinedBehavior", "UnwindTerminate",
    "core::array::iter::into_iter", "core::iter::adapters::enumerate::next",
    "core::iter::traits::collect::into_iter", "core::iter::traits::iterator::Iterator::enumerate"] ++
    branches) ++
  same [engine_aarch64_relocate] (["Assert", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::option::ok_or", "verihook::engine::aarch64::class",
    "verihook::engine::aarch64::target", "verihook::engine::delta"] ++ fallible) ++
  same [engine_aarch64_signed] (["Assert", "UndefinedBehavior", "core::intrinsics::sub_with_overflow"] ++
    exits) ++
  same [engine_aarch64_target] (["Assert", "core::num::wrapping_add", "core::option::map",
    "verihook::engine::aarch64::class", "verihook::engine::aarch64::signed"] ++ branches) ++
  same [engine_aarch64_target_call_once] (["Assert", "core::num::wrapping_add",
    "verihook::engine::aarch64::signed"] ++ exits) ++
  same [engine_aarch64_validate, engine_aarch64_validate_2] (["core::cmp::PartialEq::ne",
    "core::option::map", "core::option::unwrap_or", "verihook::engine::aarch64::class",
    "verihook::engine::aarch64::target"] ++ branches) ++
  same [engine_aarch64_validate_call_once, engine_abi_ALL_SIGNALS, engine_abi_ARCH_PRCTL,
    engine_abi_ARM_ARGS, engine_abi_ARM_CARRIER, engine_abi_ARM_LINK, engine_abi_ARM_NR,
    engine_abi_ARM_SIGPROCMASK, engine_abi_AT_FDCWD, engine_abi_AT_HWCAP, engine_abi_AT_HWCAP2,
    engine_abi_AT_PAGESZ, engine_abi_CLOCK_GETTIME, engine_abi_CLOEXEC, engine_abi_DARWIN_MAP_PRIVATE_ANON,
    engine_abi_EACCES, engine_abi_EBADF, engine_abi_EBUSY, engine_abi_EEXIST, engine_abi_EINTR,
    engine_abi_EINVAL, engine_abi_EIO, engine_abi_EM_AARCH64, engine_abi_EM_X86_64, engine_abi_ENOMEM,
    engine_abi_ENOSPC, engine_abi_ENOSYS, engine_abi_EOPNOTSUPP, engine_abi_ERANGE, engine_abi_ESRCH,
    engine_abi_FAST_LINK, engine_abi_FRAME_ARM, engine_abi_FRAME_X86, engine_abi_FUTEX,
    engine_abi_FUTEX_WAIT_PRIVATE, engine_abi_FUTEX_WAKE_PRIVATE, engine_abi_GETDENTS64, engine_abi_GETPID,
    engine_abi_GETTID, engine_abi_INTEL_ARGS, engine_abi_INTEL_NR, engine_abi_INTEL_SIGPROCMASK,
    engine_abi_PROT_BTI, engine_abi_PT_DYNAMIC, engine_abi_PT_GNU_RELRO, engine_abi_PT_LOAD,
    engine_abi_READ, engine_abi_RETURN_PC, engine_abi_RT_SIGACTION, engine_abi_RW, engine_abi_RWX,
    engine_abi_RX, engine_abi_SA_RESTART, engine_abi_SA_RESTORER, engine_abi_SA_SIGINFO,
    engine_abi_SCHED_YIELD, engine_abi_SHSTK_STATUS, engine_abi_SIGNAL_PC, engine_abi_SIGSET_SIZE,
    engine_abi_SIG_BLOCK, engine_abi_SIG_SETMASK, engine_abi_SITE_ORIGINAL_OFFSET,
    engine_abi_STACK_FRAME_BYTES, engine_abi_STACK_RETURN, engine_abi_STDIO_FD_END, engine_abi_SYS_CLOSE,
    engine_abi_SYS_MMAP, engine_abi_SYS_MPROTECT, engine_abi_SYS_MUNMAP, engine_abi_SYS_OPENAT,
    engine_abi_SYS_READ, engine_abi_TGKILL, engine_abi_VM_PROT_COPY, engine_abi_X86_CARRIER,
    engine_abi_X86_RESULT, engine_abi_addr, engine_abi_flags, engine_abi_is_return,
    engine_abi_is_stack_return, engine_abi_open_args, engine_abi_osxsave, engine_abi_signal_args,
    engine_abi_size, engine_clone, engine_elf_EMPTY_SEGMENT, engine_elf_EMPTY_SEGMENT_PromotedConst,
    engine_elf_clone, engine_elf_clone_2, engine_elf_headers_PromotedConst,
    engine_elf_headers_PromotedConst1, engine_elf_headers_call_once, engine_elf_headers_call_once_2,
    engine_elf_segment_call_once, engine_elf_u32at_call_once, engine_elf_u64at_call_once,
    engine_got_DARWIN_FIND, engine_got_HEADER_SIZE, engine_got_PHDR_LIMIT, engine_got_WALK_LIMIT,
    engine_hotpatch_validate_PromotedConst, engine_layout_reachable_PromotedConst,
    engine_layout_reachable_PromotedConst1, engine_lifecycle_IH_FAST_ABI, engine_lifecycle_IH_HOTPATCH,
    engine_lifecycle_IH_INT_ONLY, engine_lifecycle_IH_LIVE, engine_lifecycle_IH_QUIESCENT,
    engine_lifecycle_IH_STACK_FRAME, engine_lifecycle_clone, engine_lifecycle_clone_2,
    engine_lifecycle_clone_3, engine_maps_ibt_token_PromotedConst, engine_maps_threads_header_PromotedConst,
    engine_patch_finish_PromotedConst, engine_patch_has_endbr64_PromotedConst,
    engine_patch_landing_PromotedConst, engine_patch_qword_call_once, engine_registry_CAPACITY,
    engine_registry_EMPTY, engine_registry_INITIAL, engine_registry_clone, engine_return_stack_CAPACITY,
    engine_return_stack_ENTRY_GUARD, engine_return_stack_PREVIOUS, engine_return_stack_SAVE_GUARD,
    engine_return_stack_TLS_SIZE, engine_return_stack_clone, engine_stack_args_assert_fields_are_eq,
    engine_stack_args_clone, engine_stack_args_entry_start_PromotedConst, engine_stack_args_is_x86_byte_op,
    engine_stack_args_is_x86_grp, engine_stack_args_is_x86_noop, engine_stack_args_is_x86_vec,
    engine_stack_args_overlap, engine_stack_args_step_x86_PromotedConst, engine_stack_args_with_fp,
    engine_stack_args_x86_lea_PromotedConst, engine_stack_args_x86_lea_PromotedConst1,
    engine_stack_args_x86_lea_PromotedConst2, engine_stack_args_x86_lea_PromotedConst3,
    engine_stack_args_x86_lea_PromotedConst4, engine_stack_args_x86_lea_PromotedConst5,
    engine_sync_CONTROL_SLICE_NS, engine_sync_CONTROL_TIMEOUT_NS, engine_sync_DEPTH_MAX_RETRIES,
    engine_sync_DIRTY, engine_sync_FALLBACK_ITERS, engine_sync_GATE_MAX_RETRIES,
    engine_sync_MAX_CONTROL_ATTEMPTS, engine_sync_MAX_EINTR_RETRIES, engine_sync_MAX_PID,
    engine_sync_MAX_PROC_READS, engine_sync_MAX_RT_SIGNALS, engine_sync_MAX_VMA_STEPS,
    engine_sync_PARK_MAX_WAITS, engine_sync_PARK_SLICE_NS, engine_sync_POISONED, engine_sync_POISONED_U64,
    engine_sync_POLL_MAX_ITERS, engine_sync_WAITERS, engine_sync_YIELD_LIMIT, engine_sync_clone,
    engine_sync_clone_2, engine_thunk_ARM, engine_thunk_FAST_A, engine_thunk_FAST_X, engine_thunk_TAIL,
    engine_thunk_X86, engine_thunk_build_PromotedConst, engine_thunk_build_PromotedConst1,
    engine_thunk_build_PromotedConst2, engine_thunk_build_PromotedConst3,
    engine_thunk_check_fast_PromotedConst, engine_thunk_check_fast_PromotedConst1,
    engine_thunk_check_fast_PromotedConst2, engine_thunk_check_fast_PromotedConst3,
    engine_thunk_fast_PromotedConst, engine_thunk_fast_PromotedConst1, engine_thunk_fast_PromotedConst2,
    engine_thunk_validate_PromotedConst, engine_thunk_validate_PromotedConst1,
    engine_thunk_validate_PromotedConst2, engine_thunk_validate_PromotedConst3,
    engine_validator_stream_PromotedConst, engine_validator_stream_PromotedConst1,
    engine_x86_assert_fields_are_eq, engine_x86_clone, engine_x86_clone_2, engine_x86_clone_3,
    engine_x86_clone_4, engine_x86_clone_6, engine_x86_emit_PromotedConst, engine_x86_emit_PromotedConst1,
    engine_x86_emit_PromotedConst2, engine_x86_target_call_once] ["Return"] ++
  same [engine_abi_HWCAP2_BTI, engine_abi_HWCAP_PACA, engine_abi_cache_lines, engine_lifecycle_LEAVING_BIT,
    engine_stack_args_is_arm_reg_alu] ("Assert" :: exits) ++
  same [engine_abi_clock_ns, engine_return_stack_carrier_address] (["core::num::wrapping_add",
    "core::num::wrapping_mul"] ++ exits) ++
  same [engine_abi_fast_sp_offset] ("verihook::engine::abi::fast_frame" :: branches) ++
  same [engine_abi_intel_context] (["core::array::index_mut", "core::num::wrapping_sub",
    "core::slice::copy_from_slice"] ++ branches) ++
  same [engine_abi_new] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "verihook::engine::layout::pages"] ++ branches) ++
  same [engine_abi_page_disjoint] (["core::option::is_some", "verihook::engine::abi::new"] ++ exits) ++
  same [engine_abi_read_step, engine_got_contains] ("core::num::checked_add" :: branches) ++
  same [engine_abi_return_mode] (["verihook::engine::abi::is_return",
    "verihook::engine::abi::is_stack_return"] ++ branches) ++
  same [engine_abi_sign_sp] ("core::num::wrapping_sub" :: branches) ++
  same [engine_abi_xsave_mask] ("verihook::engine::abi::osxsave" :: branches) ++
  same [engine_delta, engine_layout_valid_page, engine_maps_distance, engine_maps_signal_is_blocked,
    engine_patch_publication, engine_return_stack_peek_top, engine_return_stack_pending_depth,
    engine_return_stack_release_step, engine_stack_args_x86_min_off] (["Assert", "UndefinedBehavior",
    "core::intrinsics::sub_with_overflow"] ++ branches) ++
  same [engine_elf_address, engine_stack_args_range_ok] (["UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::from_residual"] ++ branches) ++
  same [engine_elf_headers] (["core::array::equality::ne", "core::cmp::PartialEq::ne",
    "core::convert::num::ptr_try_from_impls::try_from", "core::convert::try_into",
    "core::num::from_le_bytes", "core::result::map_err", "core::slice::get", "verihook::engine::elf::u64at",
    "verihook::engine::window"] ++ fallible) ++
  same [engine_elf_loaded_find] (["Assert", "core::intrinsics::add_with_overflow",
    "core::intrinsics::mul_with_overflow", "verihook::engine::elf::loaded::lookup",
    "verihook::engine::elf::loaded::pointer", "verihook::engine::elf::u64at", "verihook::engine::window"] ++
    fallible) ++
  same [engine_elf_loaded_lookup] (["core::option::ok_or", "verihook::engine::elf::loaded::read",
    "verihook::engine::elf::loaded::search", "verihook::engine::elf::u32at"] ++ fallible) ++
  same [engine_elf_loaded_part] (["Assert", "verihook::engine::elf::segment"] ++ exits) ++
  same [engine_elf_loaded_pointer] (["core::num::checked_add", "core::option::ok_or", "core::result::is_ok",
    "verihook::engine::elf::loaded::read"] ++ branches) ++
  same [engine_elf_loaded_read] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "verihook::engine::elf::loaded::part"] ++ branches) ++
  same [engine_elf_loaded_search] (["Assert", "core::intrinsics::add_with_overflow",
    "verihook::engine::elf::loaded::read", "verihook::engine::elf::pointer_kind",
    "verihook::engine::elf::table_size", "verihook::engine::elf::u32at", "verihook::engine::elf::u64at",
    "verihook::engine::got::matches", "verihook::engine::got::slot", "verihook::engine::got::symbol",
    "verihook::engine::window"] ++ fallible) ++
  same [engine_elf_loaded_slot] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::slice::len", "verihook::engine::elf::readable_slot"] ++ branches) ++
  same [engine_elf_readable_slot] (["UndefinedBehavior", "core::num::checked_add",
    "verihook::engine::got::contains"] ++ branches) ++
  same [engine_elf_segment] (["core::convert::num::ptr_try_from_impls::try_from", "core::num::checked_sub",
    "core::option::ok_or", "core::result::map_err", "verihook::engine::window"] ++ fallible) ++
  same [engine_elf_table_size] (["Assert", "UndefinedBehavior", "core::intrinsics::mul_with_overflow"] ++
    branches) ++
  same [engine_elf_u32at, engine_elf_u64at] (["core::convert::try_into", "core::num::from_le_bytes",
    "core::result::map_err", "verihook::engine::window"] ++ fallible) ++
  same [engine_eq, engine_lifecycle_eq] ("core::intrinsics::discriminant_value" :: exits) ++
  same [engine_fmt] (["UndefinedBehavior", "core::fmt::debug_c_like_enum_write_str"] ++ branches) ++
  same [engine_got_header_address] (["Assert", "UndefinedBehavior", "core::intrinsics::mul_with_overflow",
    "core::num::checked_add", "core::option::branch", "core::option::from_residual"] ++ branches) ++
  same [engine_got_matches] (["Assert", "core::cmp::impls::eq", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::slice::len", "verihook::engine::window"] ++ fallible) ++
  same [engine_got_module_matches] ("core::cmp::impls::eq" :: branches) ++
  same [engine_got_slot] (["core::num::checked_add", "core::option::ok_or"] ++ fallible) ++
  same [engine_got_symbol] (["core::num::checked_add", "core::num::checked_mul", "core::option::ok_or"] ++
    fallible) ++
  same [engine_hotpatch_JUMP] ("core::num::from_le_bytes" :: exits) ++
  same [engine_hotpatch_validate] (["core::cmp::PartialEq::ne", "core::slice::get", "core::slice::iter",
    "core::slice::iter::all", "core::slice::len", "verihook::engine::x86::decode"] ++ fallible) ++
  same [engine_hotpatch_validate_call_once] ("verihook::engine::hotpatch::validate::call_mut" :: closure) ++
  same [engine_layout_aux, engine_maps_push_line, engine_maps_threads_value] (["Assert",
    "UndefinedBehavior", "core::intrinsics::add_with_overflow", "core::slice::len"] ++ branches) ++
  same [engine_layout_candidate] (["UndefinedBehavior", "verihook::engine::layout::hole",
    "verihook::engine::maps::rank"] ++ branches) ++
  same [engine_layout_hole] (["Assert", "UndefinedBehavior", "core::intrinsics::sub_with_overflow",
    "core::num::checked_add", "core::num::checked_sub", "core::option::branch",
    "core::option::from_residual", "verihook::engine::layout::larger",
    "verihook::engine::layout::reachable", "verihook::engine::layout::smaller",
    "verihook::engine::layout::valid_page"] ++ branches) ++
  same [engine_layout_pages] (["Assert", "core::intrinsics::sub_with_overflow", "core::num::checked_add",
    "core::option::and_then", "core::option::ok_or", "verihook::engine::layout::valid_page"] ++ fallible) ++
  same [engine_layout_pages_call_once] ("core::num::checked_add" :: exits) ++
  same [engine_layout_reachable] (["Assert", "UndefinedBehavior", "core::intrinsics::sub_with_overflow",
    "core::ops::range::contains"] ++ branches) ++
  same [engine_layout_search] (["Assert", "core::num::saturating_add", "core::num::saturating_sub"] ++
    branches) ++
  same [engine_lifecycle_fmt] (["UndefinedBehavior", "core::fmt::write_str"] ++ branches) ++
  same [engine_lifecycle_plan] (["Assert", "core::intrinsics::add_with_overflow", "core::num::checked_sub",
    "core::option::ok_or", "verihook::engine::lifecycle::permitted", "verihook::engine::thunk::mode"] ++
    fallible) ++
  same [engine_lifecycle_retry] ("verihook::engine::lifecycle::can_overwrite_landing" :: branches) ++
  same [engine_lifecycle_slot_parked_outside] ("verihook::engine::lifecycle::pc_disjoint" :: branches) ++
  same [engine_lifecycle_snapshot, engine_registry_ticket, engine_return_stack_reserve_step,
    engine_stack_args_arm_pair_info, engine_x86_finish] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow"] ++ branches) ++
  same [engine_lifecycle_toggle] (["UndefinedBehavior", "verihook::engine::lifecycle::decode",
    "verihook::engine::lifecycle::transition"] ++ branches) ++
  same [engine_maps_bti_token, engine_maps_line_end] (["Assert", "core::slice::len"] ++ branches) ++
  same [engine_maps_call_mut, engine_maps_call_once] ("verihook::engine::maps::ibt_line" :: closure) ++
  same [engine_maps_call_mut_2, engine_maps_call_once_2] ("verihook::engine::maps::bti_token" :: closure) ++
  same [engine_maps_call_once_3] ("verihook::engine::maps::parse_stat_starttime" :: closure) ++
  same [engine_maps_cover] ("verihook::engine::layout::smaller" :: branches) ++
  same [engine_maps_format_proc_status, engine_patch_length] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow"] ++ branches) ++
  same [engine_maps_hex] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::num::checked_add", "core::num::checked_mul",
    "core::option::branch", "core::option::from_residual", "core::slice::len"] ++ branches) ++
  same [engine_maps_ibt_active] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::slice::len", "core::slice::starts_with", "verihook::engine::maps::ibt_token"] ++ branches) ++
  same [engine_maps_ibt_line] (["core::slice::starts_with", "verihook::engine::maps::ibt_active"] ++
    branches) ++
  same [engine_maps_ibt_token] (["Assert", "UndefinedBehavior", "core::intrinsics::sub_with_overflow",
    "core::result::eq", "verihook::engine::window"] ++ branches) ++
  same [engine_maps_lookup, engine_maps_lookup_2] (["core::num::checked_add", "core::option::ok_or",
    "verihook::engine::maps::region"] ++ fallible) ++
  same [engine_maps_parse_dirent64] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::option::branch", "core::option::from_residual", "core::slice::get", "core::slice::len"] ++
    branches) ++
  same [engine_maps_parse_line, engine_maps_parse_line_2] ("verihook::engine::maps::region" :: exits) ++
  same [engine_maps_parse_stat_starttime] (["UndefinedBehavior", "core::option::branch",
    "core::option::from_residual", "core::result::ok", "verihook::engine::maps::parse_uint",
    "verihook::engine::maps::stat_field"] ++ branches) ++
  same [engine_maps_parse_uint] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::num::checked_add", "core::num::checked_mul",
    "core::slice::is_empty", "core::slice::len"] ++ branches) ++
  same [engine_maps_permissions] (["Assert", "UndefinedBehavior", "core::convert::try_into",
    "core::intrinsics::mul_with_overflow", "core::option::branch", "core::option::from_residual",
    "core::result::ok", "verihook::engine::window"] ++ branches) ++
  same [engine_maps_rank] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "verihook::engine::layout::smaller",
    "verihook::engine::maps::distance"] ++ branches) ++
  same [engine_maps_region] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::option::branch", "core::option::from_residual",
    "core::slice::len", "verihook::engine::maps::hex", "verihook::engine::maps::permissions"] ++ branches) ++
  same [engine_maps_single_threaded] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::slice::len", "verihook::engine::maps::line_end",
    "verihook::engine::maps::threads_header", "verihook::engine::maps::threads_value"] ++ branches) ++
  same [engine_maps_stat_field] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::slice::get", "core::slice::len"] ++ branches) ++
  same [engine_maps_threads_header] (["core::result::eq", "verihook::engine::window"] ++ exits) ++
  same [engine_patch_arm64] (["Assert", "core::intrinsics::mul_with_overflow", "core::num::checked_add",
    "core::num::to_le_bytes", "core::option::ok_or", "core::slice::get",
    "verihook::engine::aarch64::branch", "verihook::engine::aarch64::landing",
    "verihook::engine::patch::arm_body", "verihook::engine::patch::length", "verihook::engine::write"] ++
    fallible) ++
  same [engine_patch_arm_body] (["core::num::saturating_add", "core::option::eq", "core::option::ok_or",
    "verihook::engine::aarch64::relocate", "verihook::engine::aarch64::target",
    "verihook::engine::aarch64::validate", "verihook::engine::patch::branch_class",
    "verihook::engine::patch::emit_word"] ++ fallible) ++
  same [engine_patch_atomic_qword] (["Assert", "core::convert::num::from",
    "verihook::engine::patch::mask_qword"] ++ exits) ++
  same [engine_patch_continuation] (["core::array::equality::ne", "verihook::engine::window",
    "verihook::engine::write"] ++ fallible) ++
  same [engine_patch_emit] (["core::num::checked_add", "core::option::ok_or", "verihook::engine::delta",
    "verihook::engine::patch::finish", "verihook::engine::window", "verihook::engine::write"] ++ fallible) ++
  same [engine_patch_emit_word] (["core::cmp::PartialEq::ne", "core::num::checked_add",
    "core::num::to_le_bytes", "core::option::ok_or", "verihook::engine::aarch64::branch",
    "verihook::engine::aarch64::target", "verihook::engine::elf::u32at", "verihook::engine::write"] ++
    fallible) ++
  same [engine_patch_entry] (["verihook::engine::patch::continuation", "verihook::engine::thunk::build",
    "verihook::engine::thunk::validate", "verihook::engine::write"] ++ fallible) ++
  same [engine_patch_finish] (["Assert", "core::intrinsics::add_with_overflow", "core::num::to_le_bytes",
    "verihook::engine::validator::x86", "verihook::engine::window", "verihook::engine::write",
    "verihook::engine::x86::decode", "verihook::engine::x86::target"] ++ fallible) ++
  same [engine_patch_has_endbr64] (["core::option::eq", "core::slice::get"] ++ exits) ++
  same [engine_patch_indirect] (["core::array::equality::ne", "core::num::to_le_bytes",
    "verihook::engine::window", "verihook::engine::write"] ++ fallible) ++
  same [engine_patch_intel] ("verihook::engine::patch::intel_with" :: exits) ++
  same [engine_patch_intel_skip] (["core::slice::is_empty", "verihook::engine::patch::landing"] ++ branches) ++
  same [engine_patch_intel_with] (["Assert", "core::intrinsics::add_with_overflow",
    "core::num::checked_add", "core::num::checked_sub", "core::option::ok_or", "core::slice::len",
    "verihook::engine::delta", "verihook::engine::layout::reachable", "verihook::engine::patch::emit",
    "verihook::engine::patch::intel_skip", "verihook::engine::patch::length",
    "verihook::engine::patch::minimum", "verihook::engine::validator::x86", "verihook::engine::window",
    "verihook::engine::write", "verihook::engine::x86::relocate"] ++ fallible) ++
  same [engine_patch_landing] (["core::array::equality::eq", "verihook::engine::window"] ++ fallible) ++
  same [engine_patch_mask_qword] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::intrinsics::mul_with_overflow", "core::intrinsics::sub_with_overflow"] ++ branches) ++
  same [engine_patch_minimum] (["Assert", "core::intrinsics::add_with_overflow", "core::slice::len",
    "verihook::engine::hotpatch::validate", "verihook::engine::x86::decode"] ++ fallible) ++
  same [engine_patch_qword] (["core::array::index", "core::convert::try_into", "core::num::from_le_bytes",
    "core::result::map_err", "verihook::engine::patch::atomic_qword", "verihook::engine::patch::mask_qword"]
    ++ fallible) ++
  same [engine_patch_replacement] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::num::to_le_bytes"] ++ branches) ++
  same [engine_patch_synthesize] (["core::num::checked_add", "core::option::ok_or", "core::slice::get_mut",
    "core::slice::len", "verihook::engine::elf::u32at", "verihook::engine::layout::slot",
    "verihook::engine::patch::arm64", "verihook::engine::patch::entry", "verihook::engine::patch::indirect",
    "verihook::engine::patch::intel_with", "verihook::engine::thunk::fast", "verihook::engine::window",
    "verihook::engine::write"] ++ fallible) ++
  same [engine_registry_find, engine_x86_byte, engine_x86_read_disp] (["Assert",
    "core::intrinsics::add_with_overflow", "core::option::ok_or", "core::slice::get"] ++ fallible) ++
  same [engine_registry_plan] (["Assert", "core::intrinsics::add_with_overflow",
    "verihook::engine::registry::conflicts", "verihook::engine::registry::ticket"] ++ fallible) ++
  same [engine_registry_reserve] (["core::slice::get_mut", "verihook::engine::registry::plan"] ++ fallible) ++
  same [engine_registry_take] (["core::slice::get_mut", "verihook::engine::registry::find"] ++ fallible) ++
  same [engine_return_stack_action] ("verihook::engine::return_stack::bypassed" :: branches) ++
  same [engine_return_stack_call, engine_return_stack_call_mut, engine_return_stack_call_once]
    ("verihook::engine::return_stack::release_step" :: closure) ++
  same [engine_return_stack_peek] (["Assert", "UndefinedBehavior"] ++ branches) ++
  same [engine_return_stack_pop_destination] (["UndefinedBehavior", "core::num::wrapping_add"] ++ branches) ++
  same [engine_return_stack_pop_mode] (["Goto", "Switch"] ++ closure) ++
  same [engine_return_stack_resolve] ("core::num::wrapping_add" :: branches) ++
  same [engine_return_stack_save] (["Assert", "core::num::wrapping_sub"] ++ branches) ++
  same [engine_return_stack_stub] (["core::num::wrapping_add", "verihook::engine::return_stack::bias"] ++
    branches) ++
  same [engine_return_stack_top] (["Assert", "UndefinedBehavior", "core::intrinsics::sub_with_overflow",
    "verihook::engine::return_stack::action"] ++ branches) ++
  same [engine_stack_args_arm_add_imm] (["Assert", "UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::from_residual", "verihook::engine::stack_args::with_fp",
    "verihook::engine::stack_args::with_sp"] ++ branches) ++
  same [engine_stack_args_arm_alu_op] (["Assert", "verihook::engine::stack_args::arm_single_info",
    "verihook::engine::stack_args::is_arm_reg_alu", "verihook::engine::stack_args::with_fp"] ++ branches) ++
  same [engine_stack_args_arm_apply_wb] (["UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::from_residual", "verihook::engine::stack_args::with_fp",
    "verihook::engine::stack_args::with_sp"] ++ branches) ++
  same [engine_stack_args_arm_pair_mem] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow", "core::option::branch", "core::option::from_residual",
    "verihook::engine::stack_args::mem_load", "verihook::engine::stack_args::mem_store",
    "verihook::engine::stack_args::with_fp"] ++ branches) ++
  same [engine_stack_args_arm_pair_op] (["Assert", "UndefinedBehavior", "core::option::branch",
    "core::option::from_residual", "verihook::engine::stack_args::arm_apply_wb",
    "verihook::engine::stack_args::arm_pair_info", "verihook::engine::stack_args::arm_pair_mem",
    "verihook::engine::stack_args::arm_wb"] ++ branches) ++
  same [engine_stack_args_arm_single_info, engine_stack_args_x86_sib, engine_sync_darwin_wait_micros,
    engine_sync_encode_mutex, engine_sync_encode_owner] ("Assert" :: branches) ++
  same [engine_stack_args_arm_single_op] (["Assert", "UndefinedBehavior", "core::option::branch",
    "core::option::from_residual", "verihook::engine::stack_args::arm_apply_wb",
    "verihook::engine::stack_args::arm_single_info", "verihook::engine::stack_args::arm_wb",
    "verihook::engine::stack_args::mem_load", "verihook::engine::stack_args::mem_store"] ++ branches) ++
  same [engine_stack_args_arm_wb] (["UndefinedBehavior", "core::num::checked_add", "core::option::branch",
    "core::option::from_residual", "verihook::engine::stack_args::mem_access"] ++ branches) ++
  same [engine_stack_args_entry_start] (["UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::eq", "core::option::from_residual", "core::slice::get",
    "core::slice::is_empty", "verihook::engine::stack_args::read_u32"] ++ branches) ++
  same [engine_stack_args_hits_saved] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow", "verihook::engine::stack_args::overlap"] ++ branches) ++
  same [engine_stack_args_mem_access] (["UndefinedBehavior", "core::option::eq",
    "verihook::engine::stack_args::range_ok"] ++ branches) ++
  same [engine_stack_args_mem_load] (["core::cmp::PartialEq::ne", "core::num::checked_add",
    "verihook::engine::stack_args::hits_saved", "verihook::engine::stack_args::with_fp"] ++ branches) ++
  same [engine_stack_args_mem_store] (["Assert", "UndefinedBehavior", "core::intrinsics::add_with_overflow",
    "core::num::checked_add", "core::option::eq", "verihook::engine::stack_args::hits_saved"] ++ branches) ++
  same [engine_stack_args_push_target] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow", "core::slice::get_mut"] ++ branches) ++
  same [engine_stack_args_read_u32] (["Assert", "UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::from_residual", "core::slice::get"] ++ branches) ++
  same [engine_stack_args_register_only] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow", "core::slice::get",
    "core::slice::is_empty", "core::slice::len", "verihook::engine::stack_args::entry_start",
    "verihook::engine::stack_args::push_target", "verihook::engine::stack_args::step_one"] ++ branches) ++
  same [engine_stack_args_step_arm] (["Assert", "UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::from_residual", "verihook::engine::aarch64::target",
    "verihook::engine::stack_args::arm_add_imm", "verihook::engine::stack_args::arm_alu_op",
    "verihook::engine::stack_args::arm_pair_op", "verihook::engine::stack_args::arm_single_op",
    "verihook::engine::stack_args::read_u32"] ++ branches) ++
  same [engine_stack_args_step_one] (["verihook::engine::stack_args::step_arm",
    "verihook::engine::stack_args::step_x86"] ++ branches) ++
  same [engine_stack_args_step_x86] (["Assert", "UndefinedBehavior", "core::num::checked_add",
    "core::option::branch", "core::option::from_residual", "core::result::ok",
    "verihook::engine::stack_args::mem_access", "verihook::engine::stack_args::x86_access_width",
    "verihook::engine::stack_args::x86_ext_modrm", "verihook::engine::stack_args::x86_is_trap",
    "verihook::engine::stack_args::x86_lea", "verihook::engine::stack_args::x86_min_off",
    "verihook::engine::stack_args::x86_nomodrm", "verihook::engine::stack_args::x86_plain_modrm",
    "verihook::engine::stack_args::x86_sib", "verihook::engine::x86::decode_meta",
    "verihook::engine::x86::eq", "verihook::engine::x86::target"] ++ branches) ++
  same [engine_stack_args_x86_access_width] ("verihook::engine::stack_args::is_x86_byte_op" :: branches) ++
  same [engine_stack_args_x86_ext_modrm] (["verihook::engine::stack_args::hits_saved",
    "verihook::engine::stack_args::is_x86_vec", "verihook::engine::stack_args::with_fp"] ++ branches) ++
  same [engine_stack_args_x86_is_trap] (["UndefinedBehavior", "core::option::branch",
    "core::option::from_residual", "core::slice::first", "core::slice::get"] ++ branches) ++
  same [engine_stack_args_x86_lea] (["UndefinedBehavior", "core::num::checked_add", "core::option::branch",
    "core::option::eq", "core::option::from_residual", "verihook::engine::stack_args::with_fp",
    "verihook::engine::stack_args::with_sp"] ++ branches) ++
  same [engine_stack_args_x86_mov_rr] (["verihook::engine::stack_args::with_fp",
    "verihook::engine::stack_args::with_sp"] ++ branches) ++
  same [engine_stack_args_x86_nomodrm] (["Assert", "UndefinedBehavior",
    "core::intrinsics::add_with_overflow", "core::num::checked_add", "core::option::branch",
    "core::option::from_residual", "verihook::engine::stack_args::is_x86_noop",
    "verihook::engine::stack_args::mem_load", "verihook::engine::stack_args::mem_store",
    "verihook::engine::stack_args::with_fp", "verihook::engine::stack_args::with_sp"] ++ branches) ++
  same [engine_stack_args_x86_plain_modrm] (["Assert", "UndefinedBehavior", "core::num::checked_add",
    "core::num::checked_sub", "core::option::branch", "core::option::from_residual", "core::slice::get",
    "verihook::engine::stack_args::hits_saved", "verihook::engine::stack_args::is_x86_grp",
    "verihook::engine::stack_args::mem_load", "verihook::engine::stack_args::mem_store",
    "verihook::engine::stack_args::read_u32", "verihook::engine::stack_args::with_fp",
    "verihook::engine::stack_args::with_sp", "verihook::engine::stack_args::x86_mov_rr"] ++ branches) ++
  same [engine_sync_gate_acquire] (["Assert", "verihook::engine::sync::encode_owner"] ++ branches) ++
  same [engine_sync_gate_release, engine_sync_gate_release_2] (["core::option::unwrap_or",
    "verihook::engine::sync::encode_owner"] ++ branches) ++
  same [engine_sync_mutex_step] (["Assert", "UndefinedBehavior", "core::intrinsics::sub_with_overflow",
    "verihook::engine::sync::encode_mutex"] ++ branches) ++
  same [engine_thunk_build] (["core::num::to_le_bytes", "core::num::wrapping_add",
    "verihook::engine::aarch64::branch", "verihook::engine::thunk::validate", "verihook::engine::write"] ++
    fallible) ++
  same [engine_thunk_check_fast] (["core::array::equality::ne", "core::num::to_le_bytes",
    "core::num::wrapping_add", "verihook::engine::aarch64::branch", "verihook::engine::window"] ++ fallible) ++
  same [engine_thunk_fast] (["core::num::to_le_bytes", "core::num::wrapping_add",
    "verihook::engine::aarch64::branch", "verihook::engine::thunk::check_fast", "verihook::engine::write"]
    ++ fallible) ++
  same [engine_thunk_instructions] (["Assert", "Drop(core::array::iter::IntoIter::DropGlue)",
    "UnwindTerminate", "core::array::iter::into_iter", "core::array::iter::next",
    "core::intrinsics::add_with_overflow", "core::option::ok_or", "core::slice::get",
    "verihook::engine::x86::decode"] ++ fallible) ++
  same [engine_thunk_validate] (["core::array::equality::ne", "core::cmp::PartialEq::ne",
    "core::num::to_le_bytes", "core::num::wrapping_add", "verihook::engine::aarch64::target",
    "verihook::engine::elf::u32at", "verihook::engine::thunk::instructions", "verihook::engine::window"] ++
    fallible) ++
  same [engine_validator_check_target] (["core::result::is_err", "verihook::engine::delta"] ++ branches) ++
  same [engine_validator_compare] (["Assert", "core::cmp::PartialEq::ne",
    "core::intrinsics::add_with_overflow", "core::slice::get", "verihook::engine::window"] ++ fallible) ++
  same [engine_validator_remap] (["Assert", "core::intrinsics::add_with_overflow",
    "core::num::wrapping_add", "core::option::ok_or", "core::slice::get", "verihook::engine::x86::decode"]
    ++ fallible) ++
  same [engine_validator_stream] (["Assert", "core::cmp::PartialEq::ne",
    "core::intrinsics::add_with_overflow", "core::num::wrapping_add", "core::option::ok_or",
    "core::slice::get", "verihook::engine::validator::check_target", "verihook::engine::validator::compare",
    "verihook::engine::validator::remap", "verihook::engine::x86::decode", "verihook::engine::x86::eq",
    "verihook::engine::x86::target"] ++ fallible) ++
  same [engine_validator_x86] (["core::cmp::impls::ne", "core::num::checked_add", "core::option::is_none",
    "core::slice::len", "verihook::engine::validator::stream", "verihook::engine::window",
    "verihook::engine::x86::relocate"] ++ fallible) ++
  same [engine_window] (["core::num::checked_add", "core::option::ok_or", "core::slice::get"] ++ fallible) ++
  same [engine_write] (["core::num::checked_add", "core::option::ok_or", "core::slice::copy_from_slice",
    "core::slice::get_mut", "core::slice::len"] ++ fallible) ++
  same [engine_x86_addressing] (["Assert", "core::intrinsics::add_with_overflow",
    "verihook::engine::x86::byte"] ++ fallible) ++
  same [engine_x86_boundary, engine_x86_boundary_2] (["UndefinedBehavior", "core::slice::iter::into_iter",
    "core::slice::iter::next"] ++ branches) ++
  same [engine_x86_clone_5] (["core::array::clone", "core::clone::impls::clone"] ++ exits) ++
  same [engine_x86_decode] ("verihook::engine::x86::decode_meta" :: fallible) ++
  same [engine_x86_decode_meta] (["Assert", "core::slice::len", "verihook::engine::x86::addressing",
    "verihook::engine::x86::byte", "verihook::engine::x86::finish", "verihook::engine::x86::operands",
    "verihook::engine::x86::prefixes", "verihook::engine::x86::read_disp"] ++ fallible) ++
  same [engine_x86_emit] (["Assert", "core::cmp::PartialEq::ne", "core::intrinsics::add_with_overflow",
    "core::intrinsics::sub_with_overflow", "core::num::to_le_bytes", "core::num::wrapping_add",
    "core::option::ok_or", "core::slice::get", "verihook::engine::delta", "verihook::engine::window",
    "verihook::engine::write", "verihook::engine::x86::boundary", "verihook::engine::x86::decode",
    "verihook::engine::x86::expanded", "verihook::engine::x86::target"] ++ fallible) ++
  same [engine_x86_eq] (["core::cmp::impls::eq", "core::intrinsics::discriminant_value"] ++ branches) ++
  same [engine_x86_fmt] (["UndefinedBehavior", "core::fmt::debug_struct_field1_finish",
    "core::fmt::write_str"] ++ branches) ++
  same [engine_x86_fmt_2] ("core::fmt::debug_struct_field5_finish" :: exits) ++
  same [engine_x86_layout] (["Assert", "core::intrinsics::add_with_overflow", "core::option::ok_or",
    "core::slice::get", "verihook::engine::x86::decode", "verihook::engine::x86::expanded"] ++ fallible) ++
  same [engine_x86_operands] (["verihook::engine::x86::extended", "verihook::engine::x86::plain"] ++
    branches) ++
  same [engine_x86_prefixes] ("verihook::engine::x86::byte" :: fallible) ++
  same [engine_x86_relocate] (["Assert", "core::intrinsics::add_with_overflow", "core::option::ok_or",
    "core::slice::get", "verihook::engine::x86::emit", "verihook::engine::x86::layout"] ++ fallible) ++
  same [engine_x86_target] (["core::convert::try_into", "core::num::checked_add",
    "core::num::from_le_bytes", "core::num::wrapping_add", "core::option::ok_or", "core::result::map_err",
    "core::slice::first", "core::slice::get"] ++ fallible)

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
