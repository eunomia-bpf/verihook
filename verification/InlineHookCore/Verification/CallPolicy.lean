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
  "verihook::sys::os::".toByteArray.data.toList.isPrefixOf e.toByteArray.data.toList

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

def supportEvents : EventTable :=
  same [«ARM», «ARM_2», «GotSlot», «Handler_on_entry», «Handler_on_leave»,
      «Handler_on_replace», «RETURN_SITES», «assert_fields_are_eq», «clone_2»,
      «ops_assert_fields_are_eq», «ops_clone_2»]
    ["Return"] ++
  same [«CONTROL»]
    ["Return", "UnwindResume", "verihook::sys::atomic::new"] ++
  same [«MACHINE», «ops_eq»]
    ["Goto", "Return", "Switch"] ++
  same [«_», «__2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::mem::size_of", "core::panicking::panic"] ++
  same [«atomic__»]
    ["Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::panicking::panic"] ++
  same [«eq_2»]
    ["Return", "UnwindResume", "core::num::nonzero::eq"] ++
  same [«fmt_2»]
    ["Return", "UnwindResume", "core::fmt::debug_struct_field1_finish"] ++
  same [«ops_clone»]
    ["Drop", "Drop(core::option::Option::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::clone::Clone::clone", "core::clone::impls::clone",
      "core::option::clone"] ++
  same [«ops_default»]
    ["Return", "UnwindResume", "core::default::default"] ++
  same [«ops_fmt»]
    ["Return", "UnwindResume", "core::fmt::debug_struct_field4_finish"] ++
  same [«panic»]
    ["UndefinedBehavior", "UnwindResume", "verihook::sys::ih_unreachable_panic"]

def pureEvents : EventTable :=
  same [«ops_drain_ops»]
    ["Assert", "Drop", "Drop(DropGlue)", "Goto", "Return", "Switch", "UndefinedBehavior",
      "UnwindResume", "UnwindTerminate", "core::intrinsics::sub_with_overflow",
      "core::option::branch", "core::option::from_residual", "verihook::ops::PopOs::finish",
      "verihook::ops::PopOs::pending", "verihook::ops::pop_ops",
      "verihook::return_stack::bias", "verihook::return_stack::carrier_address",
      "verihook::return_stack::peek_top", "verihook::return_stack::pop_destination"] ++
  same [«ops_from», «ops_pointer_perms_call_once», «ops_synthesize_ops_call_once»]
    ["Return"] ++
  same [«ops_needs_auth»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::is_none",
      "verihook::abi::is_return"] ++
  same [«ops_pointer_perms»]
    ["Drop", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::ops::function::FnOnce::call_once", "core::result::branch",
      "core::result::from_residual", "core::result::map_err", "verihook::abi::slot_write",
      "verihook::got::valid_slot"] ++
  same [«ops_preflight_ops»]
    ["Drop", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::ops::function::FnOnce::call_once", "core::result::branch",
      "core::result::from_residual", "verihook::ops::pointer_perms",
      "verihook::ops::protection", "verihook::os_ops::page_size"] ++
  same [«ops_route_decision»]
    ["Drop", "Goto", "Return", "Switch", "UnwindResume", "UnwindTerminate",
      "core::ops::function::FnOnce::call_once", "core::option::is_some",
      "verihook::abi::original"] ++
  same [«ops_synthesize_ops»]
    ["Drop", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::ops::function::FnMut::call_mut",
      "core::result::map_err", "verihook::lifecycle::retry", "verihook::patch::has_endbr64",
      "verihook::patch::synthesize"] ++
  same [«ops_target_ops»]
    ["Drop", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::ops::function::FnOnce::call_once", "core::result::branch",
      "core::result::from_residual", "verihook::lifecycle::plan",
      "verihook::ops::pointer_perms"] ++
  same [«os_ops_action_ops»]
    ["Drop", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::ops::function::FnMut::call_mut"] ++
  same [«os_ops_alloc_site_pages»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "verihook::abi::accepted_address",
      "verihook::os_ops::AllocOs::map", "verihook::os_ops::AllocOs::unmap"] ++
  same [«os_ops_clock_ops»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "verihook::abi::clock_ns"] ++
  same [«os_ops_page_size»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::layout::valid_page"] ++
  same [«os_ops_read_fd»]
    ["Drop", "Return", "Switch", "UnwindResume", "UnwindTerminate",
      "core::ops::function::FnOnce::call_once"] ++
  same [«os_ops_thread_id», «os_ops_wait_result»]
    ["Goto", "Return", "Switch"] ++
  same [«aarch64_branch»]
    ["Return", "UnwindResume", "verihook::aarch64::relocate"] ++
  same [«aarch64_class», «abi_accepted_address», «abi_check_leave», «abi_fast_frame»,
      «abi_fast_gpr», «abi_linux_flags», «abi_mach_protection», «abi_map_flags»,
      «abi_revert», «abi_select», «abi_sigprocmask», «abi_slot_write»,
      «abi_text_write», «elf_metadata», «elf_pointer_kind», «got_exchange»,
      «got_exchange_result», «got_slot_action», «got_valid_slot»,
      «hotpatch_validate_call_mut», «layout_larger», «layout_slot», «layout_smaller»,
      «lifecycle_can_overwrite_landing», «lifecycle_decode», «lifecycle_drained»,
      «lifecycle_finish», «lifecycle_live_quiescent», «lifecycle_pc_disjoint»,
      «lifecycle_permitted», «lifecycle_published», «lifecycle_slot_invite_action»,
      «lifecycle_transition», «maps_next_vma», «maps_unique_field»,
      «patch_branch_class», «registry_conflicts», «return_stack_bypassed»,
      «return_stack_enter», «return_stack_owns_frame», «stack_args_eq»,
      «stack_args_with_sp», «sync_event_should_wait», «sync_needs_wake»,
      «sync_poll_should_continue», «thunk_mode», «x86_expanded», «x86_extended»,
      «x86_plain»]
    ["Goto", "Return", "Switch"] ++
  same [«aarch64_landing»]
    ["Drop(core::array::iter::IntoIter::DropGlue)",
      "Drop(core::iter::adapters::enumerate::Enumerate::DropGlue)", "Goto", "Return",
      "Switch", "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::array::iter::into_iter", "core::iter::adapters::enumerate::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate"] ++
  same [«aarch64_relocate»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "verihook::aarch64::class", "verihook::aarch64::target", "verihook::delta"] ++
  same [«aarch64_signed»]
    ["Assert", "Return", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow"] ++
  same [«aarch64_target»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add",
      "core::option::map", "verihook::aarch64::class", "verihook::aarch64::signed"] ++
  same [«aarch64_target_call_once»]
    ["Assert", "Return", "UnwindResume", "core::num::wrapping_add",
      "verihook::aarch64::signed"] ++
  same [«aarch64_validate»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cmp::PartialEq::ne",
      "core::option::map", "core::option::unwrap_or", "verihook::aarch64::class",
      "verihook::aarch64::target"] ++
  same [«aarch64_validate_call_once», «abi_ALL_SIGNALS», «abi_ARCH_PRCTL», «abi_ARM_ARGS»,
      «abi_ARM_CARRIER», «abi_ARM_LINK», «abi_ARM_NR», «abi_ARM_SIGPROCMASK»,
      «abi_AT_FDCWD», «abi_AT_HWCAP», «abi_AT_HWCAP2», «abi_AT_PAGESZ», «abi_CLOCK_GETTIME»,
      «abi_CLOEXEC», «abi_DARWIN_MAP_PRIVATE_ANON», «abi_EACCES», «abi_EBADF», «abi_EBUSY»,
      «abi_EEXIST», «abi_EINTR», «abi_EINVAL», «abi_EIO», «abi_EM_AARCH64», «abi_EM_X86_64»,
      «abi_ENOMEM», «abi_ENOSPC», «abi_ENOSYS», «abi_EOPNOTSUPP», «abi_ERANGE», «abi_ESRCH»,
      «abi_FAST_LINK», «abi_FRAME_ARM», «abi_FRAME_X86», «abi_FUTEX»,
      «abi_FUTEX_WAIT_PRIVATE», «abi_FUTEX_WAKE_PRIVATE», «abi_GETDENTS64», «abi_GETPID»,
      «abi_GETTID», «abi_INTEL_ARGS», «abi_INTEL_NR», «abi_INTEL_SIGPROCMASK»,
      «abi_PROT_BTI», «abi_PT_DYNAMIC», «abi_PT_GNU_RELRO», «abi_PT_LOAD», «abi_READ»,
      «abi_RETURN_PC», «abi_RT_SIGACTION», «abi_RW», «abi_RWX», «abi_RX», «abi_SA_RESTART»,
      «abi_SA_RESTORER», «abi_SA_SIGINFO», «abi_SCHED_YIELD», «abi_SHSTK_STATUS»,
      «abi_SIGNAL_PC», «abi_SIGSET_SIZE», «abi_SIG_BLOCK», «abi_SIG_SETMASK»,
      «abi_SITE_ORIGINAL_OFFSET», «abi_STACK_FRAME_BYTES», «abi_STACK_RETURN»,
      «abi_STDIO_FD_END», «abi_SYS_CLOSE», «abi_SYS_MMAP», «abi_SYS_MPROTECT»,
      «abi_SYS_MUNMAP», «abi_SYS_OPENAT», «abi_SYS_READ», «abi_TGKILL», «abi_VM_PROT_COPY»,
      «abi_X86_CARRIER», «abi_X86_RESULT», «abi_addr», «abi_clone», «abi_flags»,
      «abi_is_return», «abi_is_stack_return», «abi_open_args», «abi_osxsave»,
      «abi_signal_args», «abi_size», «clone», «elf_EMPTY_SEGMENT»,
      «elf_EMPTY_SEGMENT_PromotedConst», «elf_clone», «elf_clone_2»,
      «elf_headers_PromotedConst», «elf_headers_PromotedConst1», «elf_headers_call_once»,
      «elf_headers_call_once_2», «elf_segment_call_once», «elf_u32at_call_once»,
      «elf_u64at_call_once», «got_DARWIN_FIND», «got_HEADER_SIZE», «got_PHDR_LIMIT»,
      «got_WALK_LIMIT», «hotpatch_validate_PromotedConst», «layout_reachable_PromotedConst»,
      «layout_reachable_PromotedConst1», «lifecycle_IH_FAST_ABI», «lifecycle_IH_HOTPATCH»,
      «lifecycle_IH_INT_ONLY», «lifecycle_IH_LIVE», «lifecycle_IH_QUIESCENT»,
      «lifecycle_IH_STACK_FRAME», «lifecycle_clone», «lifecycle_clone_2»,
      «lifecycle_clone_3», «maps_ibt_token_PromotedConst»,
      «maps_threads_header_PromotedConst», «ops_emission», «ops_patch_text_ops_call_once»,
      «patch_finish_PromotedConst», «patch_has_endbr64_PromotedConst»,
      «patch_landing_PromotedConst», «patch_qword_call_once», «registry_CAPACITY»,
      «registry_EMPTY», «registry_INITIAL», «registry_clone», «return_stack_CAPACITY»,
      «return_stack_ENTRY_GUARD», «return_stack_PREVIOUS», «return_stack_SAVE_GUARD»,
      «return_stack_TLS_SIZE», «return_stack_clone», «stack_args_assert_fields_are_eq»,
      «stack_args_clone», «stack_args_entry_start_PromotedConst»,
      «stack_args_is_x86_byte_op», «stack_args_is_x86_grp», «stack_args_is_x86_noop»,
      «stack_args_is_x86_vec», «stack_args_overlap», «stack_args_step_x86_PromotedConst»,
      «stack_args_with_fp», «stack_args_x86_lea_PromotedConst»,
      «stack_args_x86_lea_PromotedConst1», «stack_args_x86_lea_PromotedConst2»,
      «stack_args_x86_lea_PromotedConst3», «stack_args_x86_lea_PromotedConst4»,
      «stack_args_x86_lea_PromotedConst5», «sync_CONTROL_SLICE_NS»,
      «sync_CONTROL_TIMEOUT_NS», «sync_DEPTH_MAX_RETRIES», «sync_DIRTY»,
      «sync_FALLBACK_ITERS», «sync_GATE_MAX_RETRIES», «sync_MAX_CONTROL_ATTEMPTS»,
      «sync_MAX_EINTR_RETRIES», «sync_MAX_PID», «sync_MAX_PROC_READS»,
      «sync_MAX_RT_SIGNALS», «sync_MAX_VMA_STEPS», «sync_PARK_MAX_WAITS»,
      «sync_PARK_SLICE_NS», «sync_POISONED», «sync_POISONED_U64», «sync_POLL_MAX_ITERS»,
      «sync_WAITERS», «sync_YIELD_LIMIT», «sync_clone», «sync_clone_2», «thunk_ARM»,
      «thunk_FAST_A», «thunk_FAST_X», «thunk_TAIL», «thunk_X86»,
      «thunk_build_PromotedConst», «thunk_build_PromotedConst1»,
      «thunk_build_PromotedConst2», «thunk_build_PromotedConst3»,
      «thunk_check_fast_PromotedConst», «thunk_check_fast_PromotedConst1»,
      «thunk_check_fast_PromotedConst2», «thunk_check_fast_PromotedConst3»,
      «thunk_fast_PromotedConst», «thunk_fast_PromotedConst1», «thunk_fast_PromotedConst2»,
      «thunk_validate_PromotedConst», «thunk_validate_PromotedConst1»,
      «thunk_validate_PromotedConst2», «thunk_validate_PromotedConst3»,
      «validator_trailing_PromotedConst», «validator_trailing_PromotedConst1»,
      «validator_stream_PromotedConst», «validator_stream_PromotedConst1»,
      «x86_assert_fields_are_eq», «x86_clone», «x86_clone_2», «x86_clone_3», «x86_clone_4»,
      «x86_clone_6», «x86_emit_PromotedConst», «x86_emit_PromotedConst1»,
      «x86_emit_PromotedConst2», «x86_target_call_once»]
    ["Return"] ++
  same [«return_stack_bias»]
    ["Goto", "Return", "Switch"] ++
  same [«abi_HWCAP2_BTI», «abi_HWCAP_PACA», «abi_cache_lines», «lifecycle_LEAVING_BIT»,
      «stack_args_is_arm_reg_alu»]
    ["Assert", "Return", "UnwindResume"] ++
  same [«abi_fast_sp_offset»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::fast_frame"] ++
  same [«abi_intel_context»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::array::index_mut",
      "core::num::wrapping_sub", "core::slice::copy_from_slice"] ++
  same [«abi_new»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "verihook::layout::pages"] ++
  same [«abi_page_disjoint»]
    ["Return", "UnwindResume", "core::option::is_some", "verihook::abi::new"] ++
  same [«abi_read_step», «got_contains»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::checked_add"] ++
  same [«abi_xsave_mask»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::osxsave"] ++
  same [«delta», «layout_valid_page», «maps_distance», «maps_signal_is_blocked»,
      «return_stack_peek_top», «return_stack_pending_depth»,
      «return_stack_release_step», «stack_args_x86_min_off»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow"] ++
  same [«elf_address», «stack_args_range_ok»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual"] ++
  same [«elf_headers»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::ne", "core::cmp::PartialEq::ne",
      "core::convert::num::ptr_try_from_impls::try_from", "core::convert::try_into",
      "core::num::from_le_bytes", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "core::slice::get", "verihook::elf::u64at",
      "verihook::window"] ++
  same [«elf_loaded_find»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::mul_with_overflow",
      "core::result::branch", "core::result::from_residual",
      "verihook::elf::loaded::lookup", "verihook::elf::loaded::pointer",
      "verihook::elf::u64at", "verihook::window"] ++
  same [«elf_loaded_lookup»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::elf::loaded::read", "verihook::elf::loaded::search",
      "verihook::elf::u32at"] ++
  same [«elf_loaded_part»]
    ["Assert", "Return", "UnwindResume", "verihook::elf::segment"] ++
  same [«elf_loaded_pointer»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::checked_add",
      "core::option::ok_or", "core::result::is_ok", "verihook::elf::loaded::read"] ++
  same [«elf_loaded_read»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "verihook::elf::loaded::part"] ++
  same [«elf_loaded_search»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::result::branch",
      "core::result::from_residual", "verihook::elf::loaded::read",
      "verihook::elf::pointer_kind", "verihook::elf::table_size", "verihook::elf::u32at",
      "verihook::elf::u64at", "verihook::got::matches", "verihook::got::slot",
      "verihook::got::symbol", "verihook::window"] ++
  same [«elf_loaded_slot»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::slice::len",
      "verihook::elf::readable_slot"] ++
  same [«elf_readable_slot»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "verihook::got::contains"] ++
  same [«elf_segment»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::convert::num::ptr_try_from_impls::try_from", "core::num::checked_sub",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "verihook::window"] ++
  same [«elf_table_size»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::mul_with_overflow"] ++
  same [«elf_u32at», «elf_u64at»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::convert::try_into", "core::num::from_le_bytes", "core::result::branch",
      "core::result::from_residual", "core::result::map_err", "verihook::window"] ++
  same [«eq», «lifecycle_eq»]
    ["Return", "UnwindResume", "core::intrinsics::discriminant_value"] ++
  same [«fmt»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::fmt::debug_c_like_enum_write_str"] ++
  same [«got_header_address»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::mul_with_overflow", "core::num::checked_add",
      "core::option::branch", "core::option::from_residual"] ++
  same [«got_matches»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::impls::eq", "core::intrinsics::add_with_overflow",
      "core::intrinsics::sub_with_overflow", "core::result::branch",
      "core::result::from_residual", "core::slice::len", "verihook::window"] ++
  same [«got_module_matches»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cmp::impls::eq"] ++
  same [«got_slot»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual"] ++
  same [«got_symbol»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::num::checked_mul", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual"] ++
  same [«hotpatch_JUMP»]
    ["Return", "UnwindResume", "core::num::from_le_bytes"] ++
  same [«hotpatch_validate»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::PartialEq::ne", "core::result::branch", "core::result::from_residual",
      "core::slice::iter", "core::slice::iter::all",
      "core::slice::len", "verihook::x86::decode"] ++
  same [«hotpatch_validate_call_once»]
    ["Return", "UndefinedBehavior", "verihook::hotpatch::validate::call_mut"] ++
  same [«layout_aux», «maps_push_line», «maps_threads_value»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::slice::len"] ++
  same [«layout_candidate»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "verihook::layout::hole", "verihook::maps::rank"] ++
  same [«layout_hole»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::num::checked_add",
      "core::num::checked_sub", "core::option::branch", "core::option::from_residual",
      "verihook::layout::larger", "verihook::layout::reachable",
      "verihook::layout::smaller", "verihook::layout::valid_page"] ++
  same [«layout_pages»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::num::checked_add",
      "core::option::and_then", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "verihook::layout::valid_page"] ++
  same [«layout_pages_call_once»]
    ["Return", "UnwindResume", "core::num::checked_add"] ++
  same [«layout_reachable»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::ops::range::contains"] ++
  same [«layout_search»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::num::saturating_add",
      "core::num::saturating_sub"] ++
  same [«lifecycle_fmt»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::fmt::write_str"] ++
  same [«lifecycle_plan»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::checked_sub",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "verihook::lifecycle::permitted", "verihook::thunk::mode"] ++
  same [«lifecycle_slot_parked_outside»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::lifecycle::pc_disjoint"] ++
  same [«lifecycle_snapshot», «registry_ticket», «return_stack_reserve_step»,
      «stack_args_arm_pair_info», «x86_finish»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow"] ++
  same [«lifecycle_toggle»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "verihook::lifecycle::decode", "verihook::lifecycle::transition"] ++
  same [«maps_bti_token», «maps_line_end»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::slice::len"] ++
  same [«maps_call_mut», «maps_call_once»]
    ["Return", "UndefinedBehavior", "verihook::maps::ibt_line"] ++
  same [«maps_cover»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::layout::smaller"] ++
  same [«maps_format_proc_status», «patch_length»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow"] ++
  same [«maps_hex»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::num::checked_add", "core::num::checked_mul", "core::option::branch",
      "core::option::from_residual", "core::slice::len"] ++
  same [«maps_ibt_active»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::slice::len",
      "core::slice::starts_with", "verihook::maps::ibt_token"] ++
  same [«maps_ibt_line»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::slice::starts_with",
      "verihook::maps::ibt_active"] ++
  same [«maps_ibt_token»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::result::eq", "verihook::window"] ++
  same [«maps_lookup», «maps_lookup_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "verihook::maps::region"] ++
  same [«maps_parse_dirent64»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::option::branch",
      "core::option::from_residual", "core::slice::get", "core::slice::len"] ++
  same [«maps_parse_line», «maps_parse_line_2»]
    ["Return", "UnwindResume", "verihook::maps::region"] ++
  same [«maps_parse_stat_starttime»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::result::ok", "verihook::maps::parse_uint",
      "verihook::maps::stat_field"] ++
  same [«maps_parse_uint»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::num::checked_add", "core::num::checked_mul", "core::slice::is_empty",
      "core::slice::len"] ++
  same [«maps_permissions»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::convert::try_into", "core::intrinsics::mul_with_overflow",
      "core::option::branch", "core::option::from_residual", "core::result::ok",
      "verihook::window"] ++
  same [«maps_rank»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "verihook::layout::smaller", "verihook::maps::distance"] ++
  same [«maps_region»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::option::branch", "core::option::from_residual", "core::slice::len",
      "verihook::maps::hex", "verihook::maps::permissions"] ++
  same [«maps_single_threaded»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::slice::len", "verihook::maps::line_end", "verihook::maps::threads_header",
      "verihook::maps::threads_value"] ++
  same [«maps_stat_field»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::slice::get", "core::slice::len"] ++
  same [«maps_threads_header»]
    ["Return", "UnwindResume", "core::result::eq", "verihook::window"] ++
  same [«ops_callbacks»]
    ["Drop", "Drop(core::option::Option::DropGlue)", "Goto", "Return", "Switch",
      "UnwindResume", "UnwindTerminate"] ++
  same [«ops_frame_window»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::saturating_add",
      "core::num::saturating_sub", "verihook::layout::larger",
      "verihook::layout::smaller"] ++
  same [«patch_arm64»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::mul_with_overflow", "core::num::checked_add",
      "core::num::to_le_bytes", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get", "verihook::aarch64::branch",
      "verihook::aarch64::landing", "verihook::patch::arm_body",
      "verihook::patch::length", "verihook::write"] ++
  same [«patch_arm_body»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::saturating_add", "core::option::eq", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::aarch64::relocate", "verihook::aarch64::target",
      "verihook::aarch64::validate", "verihook::patch::branch_class",
      "verihook::patch::emit_word"] ++
  same [«patch_atomic_qword»]
    ["Assert", "Return", "UnwindResume", "core::convert::num::from",
      "verihook::patch::mask_qword"] ++
  same [«patch_continuation»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::eq", "core::result::branch", "core::result::from_residual",
      "verihook::window", "verihook::write"] ++
  same [«patch_emit»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "verihook::delta", "verihook::patch::finish",
      "verihook::window", "verihook::write"] ++
  same [«patch_emit_word»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::PartialEq::ne", "core::num::checked_add", "core::num::to_le_bytes",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "verihook::aarch64::branch", "verihook::aarch64::target", "verihook::elf::u32at",
      "verihook::write"] ++
  same [«patch_entry»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::patch::continuation",
      "verihook::thunk::build", "verihook::thunk::validate", "verihook::write"] ++
  same [«patch_finish»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::to_le_bytes",
      "core::result::branch", "core::result::from_residual", "verihook::validator::x86",
      "verihook::window", "verihook::write", "verihook::x86::decode",
      "verihook::x86::target"] ++
  same [«patch_has_endbr64»]
    ["Return", "UnwindResume", "core::option::eq", "core::slice::get"] ++
  same [«patch_indirect»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::ne", "core::num::to_le_bytes", "core::result::branch",
      "core::result::from_residual", "verihook::window", "verihook::write"] ++
  same [«patch_intel»]
    ["Return", "UnwindResume", "verihook::patch::intel_with"] ++
  same [«patch_intel_skip»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::slice::is_empty",
      "verihook::patch::landing"] ++
  same [«patch_intel_with»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::checked_add",
      "core::num::checked_sub", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::len", "verihook::delta",
      "verihook::layout::reachable", "verihook::patch::emit",
      "verihook::patch::intel_skip", "verihook::patch::length",
      "verihook::patch::minimum", "verihook::validator::x86", "verihook::window",
      "verihook::write", "verihook::x86::relocate"] ++
  same [«patch_landing»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::eq", "core::result::branch", "core::result::from_residual",
      "verihook::window"] ++
  same [«patch_mask_qword»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::mul_with_overflow",
      "core::intrinsics::sub_with_overflow"] ++
  same [«patch_minimum»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::result::branch",
      "core::result::from_residual", "core::slice::len", "verihook::hotpatch::validate",
      "verihook::x86::decode"] ++
  same [«patch_qword»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::array::index",
      "core::convert::try_into", "core::num::from_le_bytes", "core::result::branch",
      "core::result::from_residual", "core::result::map_err",
      "verihook::patch::atomic_qword", "verihook::patch::mask_qword"] ++
  same [«patch_replacement»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::to_le_bytes"] ++
  same [«patch_synthesize»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get_mut", "core::slice::len",
      "verihook::elf::u32at", "verihook::layout::slot", "verihook::patch::arm64",
      "verihook::patch::entry", "verihook::patch::indirect",
      "verihook::patch::intel_with", "verihook::thunk::fast", "verihook::window",
      "verihook::write"] ++
  same [«registry_find», «x86_byte», «x86_read_disp»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get"] ++
  same [«registry_plan»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::result::branch",
      "core::result::from_residual", "verihook::registry::conflicts",
      "verihook::registry::ticket"] ++
  same [«registry_reserve»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "core::slice::get_mut", "verihook::registry::plan"] ++
  same [«registry_take»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "core::slice::get_mut", "verihook::registry::find"] ++
  same [«return_stack_action»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::return_stack::bypassed"] ++
  same [«return_stack_peek»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume"] ++
  same [«stack_args_arm_single_info», «stack_args_x86_sib», «sync_darwin_wait_micros»,
      «sync_encode_mutex», «sync_encode_owner»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume"] ++
  same [«return_stack_pop_destination»]
    ["Return", "UnwindResume", "core::num::wrapping_add", "core::option::unwrap_or"] ++
  same [«return_stack_pop_mode»]
    ["Return", "UnwindResume", "core::option::unwrap_or"] ++
  same [«return_stack_save»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_sub"] ++
  same [«return_stack_top»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "verihook::return_stack::action"] ++
  same [«stack_args_arm_add_imm»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual",
      "verihook::stack_args::with_fp", "verihook::stack_args::with_sp"] ++
  same [«stack_args_arm_alu_op»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume",
      "verihook::stack_args::arm_single_info", "verihook::stack_args::is_arm_reg_alu",
      "verihook::stack_args::with_fp"] ++
  same [«stack_args_arm_apply_wb»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual",
      "verihook::stack_args::with_fp", "verihook::stack_args::with_sp"] ++
  same [«stack_args_arm_pair_mem»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::option::branch",
      "core::option::from_residual", "verihook::stack_args::mem_load",
      "verihook::stack_args::mem_store", "verihook::stack_args::with_fp"] ++
  same [«stack_args_arm_pair_op»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::branch", "core::option::from_residual",
      "verihook::stack_args::arm_apply_wb", "verihook::stack_args::arm_pair_info",
      "verihook::stack_args::arm_pair_mem", "verihook::stack_args::arm_wb"] ++
  same [«stack_args_arm_single_op»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::branch", "core::option::from_residual",
      "verihook::stack_args::arm_apply_wb", "verihook::stack_args::arm_single_info",
      "verihook::stack_args::arm_wb", "verihook::stack_args::mem_load",
      "verihook::stack_args::mem_store"] ++
  same [«stack_args_arm_wb»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual",
      "verihook::stack_args::mem_access"] ++
  same [«stack_args_entry_start»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::eq",
      "core::option::from_residual", "core::slice::get", "core::slice::is_empty",
      "verihook::stack_args::read_u32"] ++
  same [«stack_args_hits_saved»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "verihook::stack_args::overlap"] ++
  same [«stack_args_mem_access»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::eq",
      "verihook::stack_args::range_ok"] ++
  same [«stack_args_mem_load»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cmp::PartialEq::ne",
      "core::num::checked_add", "verihook::stack_args::hits_saved",
      "verihook::stack_args::with_fp"] ++
  same [«stack_args_mem_store»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::checked_add",
      "core::option::eq", "verihook::stack_args::hits_saved"] ++
  same [«stack_args_push_target»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::slice::get_mut"] ++
  same [«stack_args_read_u32»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual",
      "core::slice::get"] ++
  same [«stack_args_register_only»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::slice::get", "core::slice::is_empty", "core::slice::len",
      "verihook::stack_args::entry_start", "verihook::stack_args::push_target",
      "verihook::stack_args::step_one"] ++
  same [«stack_args_step_arm»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual",
      "verihook::aarch64::target", "verihook::stack_args::arm_add_imm",
      "verihook::stack_args::arm_alu_op", "verihook::stack_args::arm_pair_op",
      "verihook::stack_args::arm_single_op", "verihook::stack_args::read_u32"] ++
  same [«stack_args_step_one»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::stack_args::step_arm",
      "verihook::stack_args::step_x86"] ++
  same [«stack_args_step_x86»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::from_residual",
      "core::result::ok", "verihook::stack_args::mem_access",
      "verihook::stack_args::x86_access_width", "verihook::stack_args::x86_ext_modrm",
      "verihook::stack_args::x86_is_trap", "verihook::stack_args::x86_lea",
      "verihook::stack_args::x86_min_off", "verihook::stack_args::x86_nomodrm",
      "verihook::stack_args::x86_plain_modrm", "verihook::stack_args::x86_sib",
      "verihook::x86::decode_meta", "verihook::x86::eq", "verihook::x86::target"] ++
  same [«stack_args_x86_access_width»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::stack_args::is_x86_byte_op"] ++
  same [«stack_args_x86_ext_modrm»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::stack_args::hits_saved",
      "verihook::stack_args::is_x86_vec", "verihook::stack_args::with_fp"] ++
  same [«stack_args_x86_is_trap»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::slice::first", "core::slice::get"] ++
  same [«stack_args_x86_lea»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::branch", "core::option::eq",
      "core::option::from_residual", "verihook::stack_args::with_fp",
      "verihook::stack_args::with_sp"] ++
  same [«stack_args_x86_mov_rr»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::stack_args::with_fp",
      "verihook::stack_args::with_sp"] ++
  same [«stack_args_x86_nomodrm»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::checked_add",
      "core::option::branch", "core::option::from_residual",
      "verihook::stack_args::is_x86_noop", "verihook::stack_args::mem_load",
      "verihook::stack_args::mem_store", "verihook::stack_args::with_fp",
      "verihook::stack_args::with_sp"] ++
  same [«stack_args_x86_plain_modrm»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::num::checked_sub", "core::option::branch",
      "core::option::from_residual", "core::slice::get",
      "verihook::stack_args::hits_saved", "verihook::stack_args::is_x86_grp",
      "verihook::stack_args::mem_load", "verihook::stack_args::mem_store",
      "verihook::stack_args::read_u32", "verihook::stack_args::with_fp",
      "verihook::stack_args::with_sp", "verihook::stack_args::x86_mov_rr"] ++
  same [«sync_gate_acquire»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "verihook::sync::encode_owner"] ++
  same [«sync_gate_release»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::unwrap_or",
      "verihook::sync::encode_owner"] ++
  same [«sync_mutex_step»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "verihook::sync::encode_mutex"] ++
  same [«thunk_build»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::to_le_bytes", "core::num::wrapping_add", "core::result::branch",
      "core::result::from_residual", "verihook::aarch64::branch",
      "verihook::thunk::validate", "verihook::write"] ++
  same [«thunk_check_fast»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::ne", "core::num::to_le_bytes", "core::num::wrapping_add",
      "core::result::branch", "core::result::from_residual", "verihook::aarch64::branch",
      "verihook::window"] ++
  same [«thunk_fast»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::to_le_bytes", "core::num::wrapping_add", "core::result::branch",
      "core::result::from_residual", "verihook::aarch64::branch",
      "verihook::thunk::check_fast", "verihook::write"] ++
  same [«thunk_instructions»]
    ["Assert", "Drop(core::array::iter::IntoIter::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::array::iter::into_iter", "core::array::iter::next",
      "core::intrinsics::add_with_overflow", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "verihook::x86::decode"] ++
  same [«thunk_validate»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::ne", "core::cmp::PartialEq::ne", "core::num::to_le_bytes",
      "core::num::wrapping_add", "core::result::branch", "core::result::from_residual",
      "verihook::aarch64::target", "verihook::elf::u32at",
      "verihook::thunk::instructions", "verihook::window"] ++
  same [«validator_check_target»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::is_err", "verihook::delta"] ++
  same [«validator_compare»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::PartialEq::ne", "core::intrinsics::add_with_overflow",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "verihook::window"] ++
  same [«validator_remap»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::num::wrapping_add",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "verihook::x86::decode"] ++
  same [«validator_stream»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::PartialEq::ne", "core::intrinsics::add_with_overflow",
      "core::num::wrapping_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get",
      "verihook::validator::check_target", "verihook::validator::compare",
      "verihook::validator::remap", "verihook::x86::decode", "verihook::x86::eq",
      "verihook::x86::target"] ++
  same [«validator_trailing»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::PartialEq::ne", "core::intrinsics::add_with_overflow",
      "core::num::wrapping_add", "core::num::wrapping_sub", "core::result::branch",
      "core::result::from_residual", "core::slice::get", "verihook::x86::decode",
      "verihook::x86::eq", "verihook::x86::target"] ++
  same [«validator_x86»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::cmp::impls::ne",
      "core::num::checked_add", "core::option::is_none", "core::result::branch",
      "core::result::from_residual", "core::slice::len", "verihook::validator::stream",
      "verihook::window", "verihook::x86::relocate"] ++
  same [«window»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get"] ++
  same [«write»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::copy_from_slice",
      "core::slice::get_mut", "core::slice::len"] ++
  same [«x86_addressing»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::result::branch",
      "core::result::from_residual", "verihook::x86::byte"] ++
  same [«x86_boundary»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::slice::iter::into_iter", "core::slice::iter::next"] ++
  same [«x86_clone_5»]
    ["Return", "UnwindResume", "core::array::clone", "core::clone::impls::clone"] ++
  same [«x86_decode»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::x86::decode_meta"] ++
  same [«x86_decode_meta»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual", "core::slice::len",
      "verihook::x86::addressing", "verihook::x86::byte", "verihook::x86::finish",
      "verihook::x86::operands", "verihook::x86::prefixes", "verihook::x86::read_disp"] ++
  same [«x86_emit»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::PartialEq::ne", "core::intrinsics::add_with_overflow",
      "core::intrinsics::sub_with_overflow", "core::num::to_le_bytes",
      "core::num::wrapping_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get", "verihook::delta",
      "verihook::window", "verihook::write", "verihook::x86::boundary",
      "verihook::x86::decode", "verihook::x86::expanded", "verihook::x86::target"] ++
  same [«x86_eq»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cmp::impls::eq",
      "core::intrinsics::discriminant_value"] ++
  same [«x86_fmt»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::fmt::debug_struct_field1_finish", "core::fmt::write_str"] ++
  same [«x86_fmt_2»]
    ["Return", "UnwindResume", "core::fmt::debug_struct_field5_finish"] ++
  same [«x86_layout»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "verihook::x86::decode", "verihook::x86::expanded"] ++
  same [«x86_operands»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::x86::extended",
      "verihook::x86::plain"] ++
  same [«x86_prefixes»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::x86::byte"] ++
  same [«x86_relocate»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "verihook::validator::trailing", "verihook::x86::emit", "verihook::x86::layout"] ++
  same [«x86_target»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::convert::try_into", "core::num::checked_add", "core::num::from_le_bytes",
      "core::num::wrapping_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::result::map_err", "core::slice::first",
      "core::slice::get"]

def atomicEvents : EventTable :=
  same [«atomic_load_acquire», «atomic_load_acquire_2»]
    ["Return", "UnwindResume", "core::sync::atomic::load"] ++
  same [«atomic_store_release», «atomic_store_release_2»]
    ["Return", "UnwindResume", "core::sync::atomic::store"]

def hotEvents : EventTable :=
  same [«finish»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cmp::impls::max",
      "core::intrinsics::transmute", "core::option::take",
      "verihook::sys::atomic::decrement_bounded",
      "verihook::sys::atomic::fetch_sub_release", "verihook::sys::atomic::load_acquire",
      "verihook::sys::invoke"] ++
  same [«ih_dispatch_fast_call_once_2», «ih_dispatch_fast_call_once_3»]
    ["Return"] ++
  same [«ih_dispatch_fast_call_once_4»]
    ["Assert", "Return", "UnwindResume"] ++
  same [«pending»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "verihook::sys::return_site", "verihook::sys::tls_offset"] ++
  same [«route_call»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::is_null",
      "verihook::sys::atomic::load_acquire"] ++
  same [«route_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::route::call"] ++
  same [«route_call_once_3»]
    ["Return", "UndefinedBehavior", "verihook::sys::route::call_mut"] ++
  same [«abi_original», «return_stack_saved_pc»]
    ["Goto", "Return", "Switch"] ++
  same [«abi_return_mode»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::is_return",
      "verihook::abi::is_stack_return"] ++
  same [«abi_sign_sp»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_sub"] ++
  same [«atomic_ReentrantLease_DropGlue»]
    ["Return", "UnwindResume", "verihook::sys::atomic::drop"] ++
  same [«atomic_cas_depth»]
    ["Return", "UnwindResume", "core::sync::atomic::compare_exchange"] ++
  same [«atomic_decrement_bounded»]
    ["Return", "UnwindResume", "verihook::sync::decrement_ops",
      "verihook::sys::atomic::load_acquire"] ++
  same [«atomic_drop»]
    ["Return", "UnwindResume", "verihook::sys::atomic::store_release"] ++
  same [«atomic_enter»]
    ["Drop(verihook::sys::atomic::ReentrantLease::DropGlue)", "Return", "UnwindResume",
      "core::sync::atomic::swap"] ++
  same [«atomic_fetch_add_acq_rel»]
    ["Return", "UnwindResume", "core::sync::atomic::fetch_add"] ++
  same [«atomic_fetch_sub_release»]
    ["Return", "UnwindResume", "core::sync::atomic::fetch_sub"] ++
  same [«authenticate», «sign», «strip_pac»]
    ["InlineAsm", "Return", "UndefinedBehavior"] ++
  same [«callback»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::ptr::mut_ptr::cast",
      "verihook::sys::Handler::on_entry", "verihook::sys::Handler::on_leave",
      "verihook::sys::Handler::on_replace"] ++
  same [«context»]
    ["Assert", "Return", "UnwindResume", "core::iter::traits::iterator::Iterator::for_each",
      "core::mem::maybe_uninit::as_mut_ptr", "core::mem::maybe_uninit::assume_init_mut",
      "core::mem::size_of", "core::ptr::mut_ptr::cast"] ++
  same [«context_call_mut»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::add", "core::ptr::write_volatile"] ++
  same [«context_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::context::call_mut"] ++
  same [«ih_dispatch»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::mem::maybe_uninit::uninit", "core::ptr::from_mut",
      "core::ptr::mut_ptr::is_null", "core::ptr::mut_ptr::write",
      "verihook::abi::intel_context", "verihook::abi::is_stack_return",
      "verihook::sys::context", "verihook::sys::route"] ++
  same [«ih_dispatch_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::iter::traits::iterator::Iterator::for_each", "core::mem::maybe_uninit::uninit",
      "core::ptr::const_ptr::sub", "core::ptr::from_mut", "core::ptr::mut_ptr::cast",
      "core::ptr::mut_ptr::wrapping_add", "core::ptr::mut_ptr::write",
      "core::slice::as_mut_ptr", "verihook::abi::is_return", "verihook::ops::needs_auth",
      "verihook::sys::authenticate", "verihook::sys::context", "verihook::sys::route"] ++
  same [«ih_dispatch_call_mut», «ih_dispatch_call_mut_2»]
    ["Assert", "Return", "UnwindResume", "verihook::sys::snapshot"] ++
  same [«ih_dispatch_call_once», «ih_dispatch_call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::ih_dispatch::call_mut"] ++
  same [«ih_dispatch_fast»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::bool::then", "core::cmp::impls::max", "core::intrinsics::add_with_overflow",
      "core::intrinsics::sub_with_overflow", "core::iter::adapters::zip::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::take",
      "core::iter::traits::iterator::Iterator::zip", "core::mem::maybe_uninit::uninit",
      "core::option::map_or", "core::option::unwrap_or_else", "core::ptr::mut_ptr::cast",
      "core::ptr::mut_ptr::wrapping_add", "core::ptr::mut_ptr::write", "core::slice::iter",
      "core::slice::iter_mut", "core::slice::raw::from_raw_parts_mut",
      "verihook::abi::fast_frame", "verihook::abi::fast_gpr",
      "verihook::abi::fast_sp_offset", "verihook::abi::is_return",
      "verihook::abi::is_stack_return", "verihook::abi::select", "verihook::sys::context",
      "verihook::sys::route", "verihook::sys::snapshot"] ++
  same [«ih_dispatch_fast_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::bool::then", "core::cmp::impls::max", "core::intrinsics::add_with_overflow",
      "core::iter::adapters::zip::next", "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::take",
      "core::iter::traits::iterator::Iterator::zip", "core::mem::maybe_uninit::uninit",
      "core::option::is_some_and", "core::option::map_or", "core::option::unwrap_or_else",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::wrapping_add",
      "core::ptr::mut_ptr::write", "core::slice::iter", "core::slice::iter_mut",
      "core::slice::raw::from_raw_parts_mut", "verihook::abi::fast_frame",
      "verihook::abi::fast_gpr", "verihook::abi::fast_sp_offset",
      "verihook::abi::is_return", "verihook::abi::is_stack_return",
      "verihook::ops::needs_auth", "verihook::sys::authenticate", "verihook::sys::context",
      "verihook::sys::route", "verihook::sys::snapshot"] ++
  same [«ih_dispatch_fast_call_once», «ops_set_override», «route_call_once», «signed_link»,
      «strip_pac_2», «tls_offset»]
    ["Return"] ++
  same [«ih_resolve_return_pc»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::ptr::mut_ptr::is_aligned",
      "core::ptr::mut_ptr::is_null", "verihook::sys::resolve_return_pc"] ++
  same [«ih_saved_return_pc»]
    ["Return", "UnwindResume", "verihook::sys::saved_return_pc"] ++
  same [«invoke»]
    ["Goto", "Indirect", "Return", "Switch", "UnwindResume",
      "verihook::sys::atomic::store_release"] ++
  same [«link»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::branch", "core::option::from_residual",
      "verihook::sys::return_site", "verihook::sys::signed_link"] ++
  same [«ops_pop_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::option::is_some",
      "verihook::return_stack::owns_frame", "verihook::return_stack::pop_mode",
      "verihook::return_stack::top"] ++
  same [«ops_reserve_leave_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "verihook::return_stack::reserve_step",
      "verihook::return_stack::save"] ++
  same [«ops_resolve_return_pc_ops»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::option::is_some",
      "verihook::ops::ReturnOs::link", "verihook::return_stack::peek",
      "verihook::return_stack::resolve"] ++
  same [«pop»]
    ["Return", "UnwindResume", "core::cell::get", "core::slice::as_ptr",
      "verihook::ops::drain_ops"] ++
  same [«reserve_leave»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cell::get", "core::option::branch", "core::option::from_residual",
      "core::slice::as_ptr", "verihook::ops::reserve_leave_ops",
      "verihook::return_stack::carrier_address",
      "verihook::sys::atomic::store_release", "verihook::sys::signed_link"] ++
  same [«reserve_leave_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cell::get", "core::option::branch", "core::option::from_residual",
      "core::slice::as_ptr", "verihook::ops::reserve_leave_ops",
      "verihook::return_stack::carrier_address",
      "verihook::sys::atomic::store_release", "verihook::sys::authenticate",
      "verihook::sys::signed_link"] ++
  same [«resolve_return_pc»]
    ["Return", "UnwindResume", "core::cell::get", "core::ptr::mut_ptr::cast",
      "verihook::ops::resolve_return_pc_ops", "verihook::return_stack::pending_depth",
      "verihook::sys::atomic::load_acquire", "verihook::sys::ih_tls_address"] ++
  same [«return_site», «return_site_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::ptr::mut_ptr::as_ref", "core::slice::get",
      "verihook::sys::atomic::load_acquire"] ++
  same [«return_stack_carrier_address»]
    ["Return", "UnwindResume", "core::num::wrapping_add", "core::num::wrapping_mul"] ++
  same [«return_stack_resolve»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add"] ++
  same [«return_stack_top_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "verihook::return_stack::action"] ++
  same [«route»]
    ["Drop(DropGlue)", "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)", "Goto",
      "Return", "Switch", "UnwindResume", "UnwindTerminate", "core::bool::then",
      "core::option::filter", "core::option::is_none", "core::option::is_some",
      "core::ptr::mut_ptr::cast", "verihook::abi::return_mode",
      "verihook::ops::route_decision", "verihook::sys::atomic::enter",
      "verihook::sys::atomic::fetch_add_acq_rel",
      "verihook::sys::atomic::fetch_sub_release", "verihook::sys::atomic::load_acquire",
      "verihook::sys::ih_tls_address", "verihook::sys::invoke", "verihook::sys::pop",
      "verihook::sys::reserve_leave"] ++
  same [«route_call_once_2»]
    ["Return", "UnwindResume", "verihook::return_stack::enter",
      "verihook::sys::atomic::load_acquire"] ++
  same [«saved_return_pc»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast", "verihook::return_stack::saved_pc",
      "verihook::sys::atomic::load_acquire", "verihook::sys::ih_tls_address"] ++
  same [«signed_link_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::sign_sp",
      "verihook::sys::sign"] ++
  same [«snapshot»]
    ["Return", "UnwindResume", "core::ptr::write_volatile"] ++
  same [«sync_decrement_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::return_stack::release_step", "verihook::sync::DepthOs::cas_depth"] ++
  same [«tls_offset_2»]
    ["Return", "UnwindResume", "verihook::sys::ih_return_offset"]

def parkAuxEvents : EventTable :=
  same [«atomic_call_mut», «atomic_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::atomic::load_acquire"]

def parkWrapperEvents : EventTable :=
  same [«os_futex_wait_2»]
    ["Assert", "Return", "UnwindResume", "core::slice::as_ptr",
      "verihook::os_ops::wait_result", "verihook::sys::os::sys"] ++
  same [«os_tgkill», «os_yield_now_2»]
    ["Return", "UnwindResume", "verihook::sys::os::sys"] ++
  same [«os_tid_2»]
    ["Return", "UnwindResume", "verihook::os_ops::thread_id", "verihook::sys::os::sys"]

def rawEvents : EventTable :=
  same [«os_sys»]
    ["Return", "UnwindResume", "verihook::sys::os::syscall"] ++
  same [«os_syscall», «os_syscall_2»]
    ["Assert", "Goto", "InlineAsm", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "verihook::abi::addr", "verihook::abi::flags", "verihook::abi::linux_flags",
      "verihook::abi::size"]

def lockEvents : EventTable :=
  same [«abi_clock_ns»]
    ["Return", "UnwindResume", "core::num::wrapping_add", "core::num::wrapping_mul"] ++
  same [«abi_owner_pid»]
    ["Return", "UnwindResume", "verihook::os_ops::thread_id"] ++
  same [«atomic_IH_XSAVE_MASK»]
    ["Return", "UnwindResume", "core::sync::atomic::new"] ++
  same [«atomic_MutexGuard_DropGlue»]
    ["Return", "UnwindResume", "verihook::sys::atomic::drop"] ++
  same [«atomic_cas_u32»]
    ["Return", "UnwindResume", "core::result::is_ok", "core::sync::atomic::compare_exchange"] ++
  same [«atomic_cas_u64»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::is_ok",
      "core::sync::atomic::compare_exchange"] ++
  same [«atomic_check»]
    ["Return", "UnwindResume", "core::ops::function::FnMut::call_mut"] ++
  same [«atomic_drop_3»]
    ["Return", "UnwindResume", "verihook::sync::unlock_ops"] ++
  same [«atomic_elapsed», «atomic_elapsed_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::wrapping_sub", "core::option::branch", "core::option::from_residual",
      "core::option::get_or_insert", "core::result::ok", "verihook::sys::os::now"] ++
  same [«atomic_futex_wait»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast", "core::sync::atomic::as_ptr",
      "verihook::sys::os::futex_wait"] ++
  same [«atomic_futex_wake»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast", "core::sync::atomic::as_ptr",
      "verihook::sys::os::futex_wake"] ++
  same [«atomic_load», «atomic_load_2»]
    ["Return", "UnwindResume", "core::sync::atomic::load"] ++
  same [«atomic_lock», «atomic_lock_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::sys::atomic::lock_inner",
      "verihook::sys::os::pid", "verihook::sys::os::tid"] ++
  same [«atomic_lock_inner»]
    ["Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::sync::lock_ops"] ++
  same [«atomic_now»]
    ["Return", "UnwindResume", "verihook::sys::os::now"] ++
  same [«atomic_store»]
    ["Return", "UnwindResume", "core::sync::atomic::store"] ++
  same [«atomic_swap»]
    ["Return", "UnwindResume", "core::sync::atomic::swap"] ++
  same [«atomic_yield_now», «atomic_yield_now_2»]
    ["Return", "UnwindResume", "verihook::sys::os::yield_now"] ++
  same [«slots»]
    ["Return", "UnwindResume", "verihook::sys::atomic::lock"] ++
  same [«sync_gate_acquire_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::sync::GateOs::cas_u32", "verihook::sync::GateOs::load",
      "verihook::sync::gate_acquire"] ++
  same [«sync_gate_finish_ops»]
    ["Return", "UnwindResume", "verihook::sync::GateOs::store",
      "verihook::sync::gate_release"] ++
  same [«sync_lock_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::sync::MutexOs::cas_u64", "verihook::sync::MutexOs::elapsed",
      "verihook::sync::MutexOs::futex_wait", "verihook::sync::MutexOs::load",
      "verihook::sync::MutexOs::yield_now", "verihook::sync::mutex_step"] ++
  same [«sync_unlock_ops»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sync::MutexOs::futex_wake",
      "verihook::sync::MutexOs::swap", "verihook::sync::needs_wake"] ++
  same [«sync_wait_until_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::result::branch", "core::result::from_residual",
      "verihook::sync::PollOs::check", "verihook::sync::PollOs::now",
      "verihook::sync::PollOs::yield_now", "verihook::sync::poll_should_continue"]

def leaveEvents : EventTable :=
  same [«callback_ptr»]
    ["Return", "UnwindResume", "core::option::map_or", "core::ptr::null_mut"] ++
  same [«callback_ptr_call_once», «set_return_call_once»]
    ["Return"] ++
  same [«lookup»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual", "verihook::registry::find",
      "verihook::sys::atomic::read"] ++
  same [«atomic_read»]
    ["Return", "UnwindResume", "core::cell::get"] ++
  same [«check_leave»]
    ["Return"] ++
  same [«check_leave_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::is_some",
      "verihook::sys::os::check_leave"] ++
  same [«ih_set_leave»]
    ["Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate", "verihook::ops::check_leave",
      "verihook::sys::atomic::store_release", "verihook::sys::callback_ptr",
      "verihook::sys::lookup", "verihook::sys::pinned", "verihook::sys::slots"] ++
  same [«ops_check_leave»]
    ["Drop", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::result::branch", "core::result::from_residual",
      "verihook::ops::HookOs::check_leave"] ++
  same [«ops_set_leave_ops»]
    ["Drop", "Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::result::Result::DropGlue)", "Return", "Switch", "UndefinedBehavior",
      "UnwindResume", "UnwindTerminate", "core::result::branch", "core::result::from_residual",
      "verihook::ops::HookOs::set_leave", "verihook::ops::check_leave"] ++
  same [«set_leave_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::atomic::store_release",
      "verihook::sys::callback_ptr", "verihook::sys::pinned"] ++
  same [«set_leave»]
    ["Return", "UnwindResume", "core::bool::then_some", "core::num::nonzero::get",
      "verihook::ops::checked", "verihook::sys::ih_set_leave"]

def toggleEvents : EventTable :=
  same [«detach», «enable»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::nonzero::get", "core::result::branch", "core::result::from_residual",
      "verihook::ops::checked", "verihook::sys::toggle"] ++
  same [«ih_detach», «ih_enable»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else", "verihook::sys::toggle"] ++
  same [«ih_detach_call_once», «ih_enable_call_once», «ops_toggle_ops_PromotedConst»]
    ["Return"] ++
  same [«ops_toggle_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::lifecycle::eq",
      "verihook::lifecycle::toggle", "verihook::ops::HookOs::change",
      "verihook::ops::HookOs::dirty", "verihook::ops::HookOs::enable",
      "verihook::ops::HookOs::release", "verihook::ops::HookOs::set_return",
      "verihook::ops::HookOs::take", "verihook::ops::checked"] ++
  same [«toggle»]
    ["Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate", "core::result::branch",
      "core::result::from_residual", "verihook::ops::toggle_ops",
      "verihook::sys::atomic::load_acquire", "verihook::sys::lookup",
      "verihook::sys::pinned", "verihook::sys::slots"]

def pointerEvents : EventTable :=
  same [«exchange»]
    ["Return", "UnwindResume", "verihook::sys::atomic::exchange"] ++
  same [«ih_pointer_replace»]
    ["Drop(core::result::Result::DropGlue)", "Return", "UnwindResume", "UnwindTerminate",
      "core::result::and_then", "core::result::unwrap_or_else", "verihook::sys::slots"] ++
  same [«ih_pointer_replace_call»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast", "verihook::sys::replace"] ++
  same [«ih_pointer_replace_call_mut», «ih_pointer_replace_call_mut_2»]
    ["Return", "UnwindResume", "verihook::sys::ih_pointer_replace::call"] ++
  same [«ih_pointer_replace_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::ih_pointer_replace::call_mut"] ++
  same [«ih_pointer_replace_call_once_2»]
    ["Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::result::and_then", "verihook::ops::pointer_perms"] ++
  same [«ih_pointer_replace_call_once_3»]
    ["Return"] ++
  same [«load»]
    ["Return", "UnwindResume", "verihook::sys::atomic::load_acquire"] ++
  same [«ops_replace_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::got::exchange_result",
      "verihook::got::slot_action", "verihook::ops::SlotOs::exchange",
      "verihook::ops::SlotOs::load", "verihook::ops::SlotOs::protect",
      "verihook::ops::checked", "verihook::ops::protection"] ++
  same [«protect»]
    ["Return", "UnwindResume", "verihook::sys::os::protect"] ++
  same [«replace»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::ptr::from_ref",
      "core::result::branch", "core::result::from_residual", "verihook::ops::replace_ops",
      "verihook::os_ops::page_size", "verihook::sys::bounds",
      "verihook::sys::os::page_size", "verihook::sys::os::vm"]

def gotEvents : EventTable :=
  same [«got_find», «got_find_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::ffi::c_str::from_ptr", "core::ffi::c_str::to_bytes",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::ptr::const_ptr::as_ref", "core::ptr::read_volatile",
      "core::slice::raw::from_raw_parts", "verihook::elf::headers",
      "verihook::got::header_address", "verihook::got::module_matches",
      "verihook::sys::got::visit"] ++
  same [«got_find_3»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::ffi::c_str::as_ptr", "core::num::nonzero::new", "core::option::map",
      "core::option::ok_or", "core::ptr::null_mut", "core::result::branch",
      "core::result::from_residual", "verihook::ops::checked",
      "verihook::sys::ih_got_find"] ++
  same [«got_visit»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::array::index",
      "core::iter::adapters::zip::next", "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::zip", "core::option::branch",
      "core::option::from_residual", "core::result::ok", "core::slice::iter",
      "core::slice::raw::from_raw_parts", "verihook::elf::address",
      "verihook::elf::loaded::find", "verihook::elf::loaded_slot",
      "verihook::elf::metadata"] ++
  same [«got_visit_PromotedConst»]
    ["Return"] ++
  same [«ih_got_find»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::ptr::const_ptr::is_null",
      "core::ptr::mut_ptr::is_null", "core::ptr::null_mut"] ++
  same [«ih_got_find_2», «ih_got_find_3»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::ptr::const_ptr::is_null",
      "core::ptr::mut_ptr::is_null", "core::ptr::null_mut", "verihook::sys::got::find"]

def heavyEvents : EventTable :=
  same [«map»]
    ["Return", "UnwindResume", "verihook::sys::os::map"] ++
  same [«unmap»]
    ["Return", "UnwindResume", "verihook::sys::os::unmap"] ++
  same [«atomic_publish_xsave_call_once»]
    ["Return", "UnwindResume", "core::core_arch::x86::xsave::_xgetbv"] ++
  same [«attach_call»]
    ["Return", "UnwindResume", "verihook::sys::atomic::load_acquire"] ++
  same [«attach_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::attach::call"] ++
  same [«attach_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::attach::call_mut"] ++
  same [«os_call_mut», «os_call_mut_2», «os_call_once_3», «os_call_once_6»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::ibt"] ++
  same [«os_call_once», «os_call_once_5»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::page_size"] ++
  same [«os_call_once_2», «os_call_once_4»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::perms"] ++
  same [«atomic_DirtyGuard_DropGlue»]
    ["Return", "UnwindResume", "verihook::sys::atomic::drop"] ++
  same [«atomic_QUIESCE_LOCK», «atomic_new», «atomic_new_4»]
    ["Return", "UnwindResume", "core::sync::atomic::new"] ++
  same [«atomic_commit_text»]
    ["Goto", "Return", "Switch", "UnwindResume",
      "verihook::sys::atomic::commit_text::call"] ++
  same [«atomic_commit_text_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::result::branch",
      "core::result::from_residual", "verihook::lifecycle::live_quiescent",
      "verihook::quiesce::recover_if_pending",
      "verihook::quiesce::with_quiesced_threads",
      "verihook::sys::atomic::commit_text::call",
      "verihook::sys::os::single_threaded"] ++
  same [«atomic_commit_text_3»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::adapters::enumerate::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate", "core::ptr::write_volatile",
      "core::result::branch", "core::result::from_residual", "core::slice::iter",
      "core::sync::atomic::fence", "core::sync::atomic::store",
      "verihook::abi::text_write", "verihook::ops::checked", "verihook::ops::protection",
      "verihook::sys::bounds", "verihook::sys::os::flush", "verihook::sys::os::protect"] ++
  same [«atomic_commit_text_4»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::adapters::enumerate::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate", "core::ptr::write_volatile",
      "core::result::branch", "core::result::from_residual", "core::slice::iter",
      "core::sync::atomic::fence", "core::sync::atomic::store",
      "verihook::abi::text_write", "verihook::ops::checked", "verihook::ops::protection",
      "verihook::sys::bounds", "verihook::sys::os::flush", "verihook::sys::os::protect",
      "verihook::sys::os::vm"] ++
  same [«atomic_commit_text_call»]
    ["Return", "UnwindResume", "verihook::sys::atomic::commit_text"] ++
  same [«atomic_commit_text_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::atomic::commit_text::call"] ++
  same [«atomic_commit_text_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::atomic::commit_text::call_mut"] ++
  same [«atomic_drop_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::sync::atomic::fetch_and"] ++
  same [«atomic_exchange»]
    ["Return", "UnwindResume", "core::result::is_ok", "core::sync::atomic::compare_exchange"] ++
  same [«atomic_load_word»]
    ["Return", "UnwindResume", "core::sync::atomic::load"] ++
  same [«atomic_mark_dirty»]
    ["Return", "UnwindResume", "core::sync::atomic::fetch_or"] ++
  same [«atomic_mask»]
    ["Return", "UnwindResume", "verihook::sys::os::mask_signals"] ++
  same [«atomic_mutate»]
    ["Drop", "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::cell::get", "core::ops::function::FnOnce::call_once",
      "core::sync::atomic::fetch_or"] ++
  same [«atomic_new_2»]
    ["Return", "UndefinedBehavior", "core::sync::atomic::new"] ++
  same [«atomic_new_3»]
    ["Drop", "Drop(core::cell::UnsafeCell::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::cell::new", "core::sync::atomic::new"] ++
  same [«atomic_publish_xsave»]
    ["Return", "UnwindResume", "core::bool::then", "core::core_arch::x86::cpuid::__cpuid",
      "core::option::unwrap_or", "core::sync::atomic::store", "verihook::abi::osxsave",
      "verihook::abi::xsave_mask"] ++
  same [«atomic_reset»]
    ["Return", "UnwindResume", "core::sync::atomic::store"] ++
  same [«atomic_restore_mask»]
    ["Return", "UnwindResume", "verihook::sys::os::restore_signals"] ++
  same [«atomic_signal_all»]
    ["Return", "UnwindResume", "core::sync::atomic::as_ptr", "core::sync::atomic::store",
      "verihook::sys::os::futex_wake"] ++
  same [«attach»]
    ["Return", "UnwindResume", "verihook::sys::open"] ++
  same [«attach_2»]
    ["Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::mem::maybe_uninit::write", "core::ptr::const_ptr::is_null",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::is_null", "core::ptr::null_mut",
      "core::result::branch", "core::result::from_residual", "verihook::ops::attach_ops",
      "verihook::ops::target_ops", "verihook::registry::plan",
      "verihook::sys::atomic::read", "verihook::sys::slots"] ++
  same [«attach_got»]
    ["Return", "UnwindResume", "core::num::nonzero::get", "verihook::sys::open"] ++
  same [«bounds», «ih_attach_call_once», «ih_got_attach_call_once»,
      «ih_reclaim_quiescent_call_once», «open_call_once», «open_call_once_2»,
      «reclaim_quiescent_call_once»]
    ["Return"] ++
  same [«prepare_call_once»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual", "verihook::ops::checked",
      "verihook::ops::protection", "verihook::sys::bounds", "verihook::sys::os::protect"] ++
  same [«pinned», «pinned_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::ok_or",
      "core::ptr::mut_ptr::as_ref"] ++
  same [«call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::GotSlot"] ++
  same [«change»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual", "verihook::sys::change",
      "verihook::sys::pinned"] ++
  same [«change_2», «change_3»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::got::exchange",
      "verihook::ops::patch_text_ops", "verihook::sys::bounds", "verihook::sys::replace"] ++
  same [«dirty»]
    ["Return", "UnwindResume", "verihook::sys::atomic::mark_dirty"] ++
  same [«enable_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::atomic::store_release",
      "verihook::sys::pinned"] ++
  same [«ih_attach», «ih_got_attach»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else", "verihook::sys::attach"] ++
  same [«ih_pointer_replace_call_2»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast", "verihook::sys::replace"] ++
  same [«ih_reclaim_quiescent»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else", "verihook::sys::toggle"] ++
  same [«lifecycle_retry»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::lifecycle::can_overwrite_landing"] ++
  same [«open»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::nonzero::new",
      "core::option::map", "core::option::ok_or", "core::ptr::const_ptr::cast_mut",
      "core::ptr::from_ref", "core::ptr::mut_ptr::cast", "core::ptr::null_mut",
      "core::result::unwrap_or_else", "verihook::ops::callbacks",
      "verihook::sys::attach"] ++
  same [«ops_attach_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::unwrap_or", "core::result::branch", "core::result::err",
      "core::result::from_residual", "core::result::is_ok", "core::result::unwrap_or",
      "verihook::lifecycle::published", "verihook::ops::HookOs::change",
      "verihook::ops::HookOs::dirty", "verihook::ops::HookOs::enable",
      "verihook::ops::HookOs::prepare", "verihook::ops::HookOs::release",
      "verihook::ops::HookOs::reserve", "verihook::ops::HookOs::set_return",
      "verihook::ops::HookOs::take"] ++
  same [«ops_checked»]
    ["Goto", "Return", "Switch"] ++
  same [«ops_patch_text_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "core::slice::get",
      "verihook::ops::TextOs::commit_text", "verihook::ops::TextOs::load_word",
      "verihook::ops::TextOs::mask", "verihook::ops::TextOs::restore_mask",
      "verihook::ops::protection", "verihook::patch::publication",
      "verihook::patch::qword", "verihook::patch::replacement"] ++
  same [«ops_prepare_ops»]
    ["Assert", "Drop", "Drop(DropGlue)", "Return", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::intrinsics::add_with_overflow"] ++
  same [«ops_protection»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::os_ops::validate"] ++
  same [«patch_publication»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow"] ++
  same [«prepare»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::mem::maybe_uninit::write", "core::ptr::mut_ptr::is_null",
      "core::result::and_then", "core::result::branch", "core::result::from_residual",
      "core::result::inspect_err", "core::slice::raw::from_raw_parts",
      "verihook::abi::select", "verihook::ops::frame_window",
      "verihook::ops::preflight_ops", "verihook::ops::prepare_ops",
      "verihook::os_ops::alloc_site_pages", "verihook::return_stack::stub",
      "verihook::stack_args::register_only", "verihook::sys::atomic::new",
      "verihook::sys::bounds", "verihook::sys::callback_ptr", "verihook::sys::check_leave",
      "verihook::sys::os::candidates", "verihook::sys::os::flush", "verihook::sys::os::vm",
      "verihook::sys::synthesize", "verihook::sys::tls_offset"] ++
  same [«prepare_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::mem::maybe_uninit::write", "core::ptr::mut_ptr::is_null",
      "core::result::and_then", "core::result::branch", "core::result::from_residual",
      "core::result::inspect_err", "core::slice::raw::from_raw_parts",
      "verihook::abi::select", "verihook::ops::frame_window",
      "verihook::ops::preflight_ops", "verihook::ops::prepare_ops",
      "verihook::os_ops::alloc_site_pages", "verihook::return_stack::stub",
      "verihook::stack_args::register_only", "verihook::sys::atomic::new",
      "verihook::sys::atomic::publish_xsave", "verihook::sys::bounds",
      "verihook::sys::callback_ptr", "verihook::sys::check_leave",
      "verihook::sys::os::candidates", "verihook::sys::os::flush", "verihook::sys::os::vm",
      "verihook::sys::synthesize", "verihook::sys::tls_offset"] ++
  same [«prepare_call_once_2»]
    ["Return", "UnwindResume", "verihook::sys::release"] ++
  same [«reclaim_quiescent»]
    ["Return", "UnwindResume", "core::num::nonzero::get", "core::result::map_err",
      "verihook::ops::checked", "verihook::sys::ih_reclaim_quiescent"] ++
  same [«release»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::ptr::null_mut",
      "verihook::sys::os::unmap", "verihook::sys::pinned"] ++
  same [«reserve»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::is_none", "core::result::branch", "core::result::from_residual",
      "core::tuple::eq", "verihook::sys::atomic::mutate", "verihook::sys::pinned"] ++
  same [«take»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::eq",
      "core::result::branch", "core::result::from_residual",
      "verihook::sys::atomic::mutate"] ++
  same [«reserve_call_once»]
    ["Return", "UnwindResume", "verihook::registry::reserve"] ++
  same [«return_stack_stub»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add",
      "verihook::return_stack::bias"] ++
  same [«set_return»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::map_or",
      "core::ptr::null_mut", "core::slice::get", "verihook::sys::atomic::store_release",
      "verihook::sys::pinned"] ++
  same [«synthesize», «synthesize_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual",
      "core::slice::raw::from_raw_parts", "core::slice::raw::from_raw_parts_mut",
      "verihook::abi::select", "verihook::ops::emission", "verihook::ops::synthesize_ops"] ++
  same [«synthesize_3»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual",
      "core::slice::raw::from_raw_parts", "core::slice::raw::from_raw_parts_mut",
      "verihook::abi::select", "verihook::ops::emission", "verihook::ops::synthesize_ops",
      "verihook::sys::os::pac"] ++
  same [«synthesize_4»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual",
      "core::slice::raw::from_raw_parts", "core::slice::raw::from_raw_parts_mut",
      "verihook::abi::select", "verihook::ops::emission", "verihook::ops::synthesize_ops",
      "verihook::sys::os::bti", "verihook::sys::os::pac"] ++
  same [«take_call_once»]
    ["Return", "UnwindResume", "verihook::registry::take"]

def linuxEvents : EventTable :=
  same [«os_sigaction_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::os::sys"] ++
  same [«os_sigaction_call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::sigaction::call_mut"] ++
  same [«os_with_proc_Closure_DropGlue»]
    ["Drop", "Return", "UnwindResume"] ++
  same [«os_with_proc_call_once»]
    ["Drop", "Drop(verihook::sys::os::with_proc::Closure::DropGlue)", "Return",
      "UnwindResume", "UnwindTerminate", "core::ops::function::FnOnce::call_once"] ++
  same [«os_NR»]
    ["Goto", "Return", "Switch"] ++
  same [«os_apply_2»]
    ["Return", "UnwindResume", "verihook::sys::os::syscall"] ++
  same [«os_aux_value»]
    ["Return", "UnwindResume", "verihook::sys::os::with_proc"] ++
  same [«os_aux_value_call_once»]
    ["Return", "UnwindResume", "verihook::os_ops::aux_value_ops"] ++
  same [«os_bti»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual",
      "verihook::sys::os::aux_value", "verihook::sys::os::find_line"] ++
  same [«os_bti_call_mut»]
    ["Return", "UnwindResume", "verihook::os_ops::guarded_ops"] ++
  same [«os_bti_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::bti::call_mut"] ++
  same [«os_candidates_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "verihook::sys::os::each_line"] ++
  same [«os_candidates_call_mut»]
    ["Return", "UnwindResume", "verihook::os_ops::candidates_ops"] ++
  same [«os_check_leave»]
    ["Return", "UnwindResume", "verihook::abi::check_leave", "verihook::sys::os::sys"] ++
  same [«os_each_line»]
    ["Drop", "Return", "UnwindResume", "UnwindTerminate", "verihook::sys::os::with_proc"] ++
  same [«os_each_line_call_once»]
    ["Return", "UnwindResume", "verihook::os_ops::each_line_read_ops"] ++
  same [«os_find_line»]
    ["Drop", "Drop(core::option::Option::DropGlue)", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::sys::os::each_line"] ++
  same [«os_find_line_call_mut»]
    ["Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::option::Option::DropGlue)", "Drop(core::result::Result::DropGlue)",
      "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "UnwindTerminate", "core::ops::function::FnMut::call_mut",
      "core::option::is_some", "core::result::branch", "core::result::from_residual"] ++
  same [«os_find_line_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::find_line::call_mut"] ++
  same [«os_flush_2»]
    ["InlineAsm", "Return", "UndefinedBehavior"] ++
  same [«os_flush_3»]
    ["Assert", "Goto", "InlineAsm", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::iter::adapters::step_by::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::step_by", "verihook::abi::cache_lines"] ++
  same [«os_futex_wake_2», «os_unmap_2»]
    ["Return", "UnwindResume", "verihook::sys::os::sys"] ++
  same [«os_ibt_2»]
    ["Return", "UnwindResume", "core::result::is_err", "verihook::sys::os::each_line"] ++
  same [«os_map_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::map_flags",
      "verihook::sys::os::sys"] ++
  same [«os_mask_signals_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual",
      "verihook::abi::signal_args", "verihook::ops::checked",
      "verihook::sys::os::sys"] ++
  same [«os_mask_signals_PromotedConst», «os_ops_aux_value_ops_call_once»,
      «os_park_sigaction», «os_park_sigaction_2», «os_vm_2»]
    ["Return"] ++
  same [«os_now_2»]
    ["Return", "UnwindResume", "core::slice::as_mut_ptr", "verihook::os_ops::clock_ops",
      "verihook::sys::os::sys"] ++
  same [«os_ops_aux_value_ops»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "core::slice::get", "verihook::abi::read_step",
      "verihook::layout::aux", "verihook::os_ops::LinuxOs::read"] ++
  same [«os_ops_bti_ops»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::slice::get", "core::slice::len",
      "verihook::maps::bti_token"] ++
  same [«os_ops_candidates_ops»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::layout::candidate",
      "verihook::layout::larger", "verihook::maps::cover", "verihook::maps::parse_line"] ++
  same [«os_ops_each_line_read_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "verihook::os_ops::Lines::visit",
      "verihook::os_ops::LinuxOs::read", "verihook::os_ops::feed"] ++
  same [«os_ops_feed»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "verihook::maps::push_line", "verihook::os_ops::Lines::visit"] ++
  same [«os_ops_guarded_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::is_some",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "core::slice::starts_with", "verihook::maps::next_vma",
      "verihook::maps::parse_line", "verihook::os_ops::bti_ops",
      "verihook::os_ops::perms_ops"] ++
  same [«os_ops_linux_protect_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "verihook::os_ops::Protect::apply", "verihook::os_ops::validate"] ++
  same [«os_ops_perms_ops»]
    ["Return", "UnwindResume", "core::result::ok", "verihook::maps::lookup"] ++
  same [«os_ops_read_proc_once_ops»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::branch", "core::option::from_residual", "core::slice::get",
      "core::slice::get_mut", "verihook::maps::parse_stat_starttime",
      "verihook::os_ops::LinuxOs::read"] ++
  same [«os_ops_single_threaded_ops», «os_ops_single_threaded_ops_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::slice::starts_with",
      "verihook::maps::single_threaded"] ++
  same [«os_ops_validate»]
    ["Return", "UnwindResume", "verihook::abi::new"] ++
  same [«os_pac_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::sys::os::aux_value"] ++
  same [«os_page_size_2»]
    ["Return", "UnwindResume", "verihook::sys::os::aux_value"] ++
  same [«os_perms_2»]
    ["Return", "UnwindResume", "verihook::sys::os::find_line"] ++
  same [«os_perms_call_mut»]
    ["Return", "UnwindResume", "verihook::os_ops::perms_ops"] ++
  same [«os_perms_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::perms::call_mut"] ++
  same [«os_pid_2»]
    ["Return", "UnwindResume", "verihook::abi::owner_pid", "verihook::sys::os::sys"] ++
  same [«os_protect_2»]
    ["Return", "UnwindResume", "verihook::os_ops::linux_protect_ops"] ++
  same [«os_read»]
    ["Return", "UnwindResume", "core::mem::size_of_val", "core::slice::as_mut_ptr",
      "verihook::sys::os::sys"] ++
  same [«os_restore_rt»]
    ["InlineAsm", "UndefinedBehavior"] ++
  same [«os_restore_signals_2»]
    ["Return", "UnwindResume", "verihook::abi::signal_args", "verihook::ops::checked",
      "verihook::sys::os::sys"] ++
  same [«os_sigaction»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::map_or", "core::result::branch", "core::result::from_residual",
      "core::slice::as_mut_ptr", "verihook::os_ops::action_ops"] ++
  same [«os_sigaction_call_once»]
    ["Return", "UnwindResume", "core::slice::as_ptr"] ++
  same [«os_single_threaded»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::is_ok",
      "verihook::sys::os::each_line"] ++
  same [«os_single_threaded_call_mut»]
    ["Return", "UnwindResume", "verihook::os_ops::single_threaded_ops"] ++
  same [«os_single_threaded_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::single_threaded::call_mut"] ++
  same [«os_visit»]
    ["Return", "UnwindResume", "core::ops::function::FnMut::call_mut"] ++
  same [«os_with_proc»]
    ["Drop", "Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::os::with_proc::Closure::DropGlue)", "Return", "Switch",
      "UnwindResume", "UnwindTerminate", "core::ffi::c_str::as_ptr",
      "verihook::abi::open_args", "verihook::os_ops::read_fd", "verihook::sys::os::sys"]

def darwinEvents : EventTable :=
  same [«os_apply»]
    ["Indirect", "Return", "UnwindResume", "verihook::abi::addr", "verihook::abi::flags",
      "verihook::abi::mach_protection", "verihook::abi::size"] ++
  same [«os_candidates»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::os_ops::darwin_candidates_ops",
      "verihook::sys::os::vm"] ++
  same [«os_candidates_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::candidates::call_mut"] ++
  same [«os_flush»]
    ["Assert", "Indirect", "Return", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow"] ++
  same [«os_futex_wait»]
    ["Return", "UnwindResume", "verihook::os_ops::wait_result",
      "verihook::sync::darwin_wait_micros", "verihook::sys::os::__ulock_wait"] ++
  same [«os_futex_wait_ULOCK_WAIT_NO_ERRNO», «os_futex_wake_ULOCK_WAKE_ALL», «os_ibt»,
      «os_mask_signals», «os_now_CLOCK_MONOTONIC», «os_pac», «os_restore_signals»,
      «os_vm_RTLD_DEFAULT»]
    ["Return"] ++
  same [«os_futex_wake»]
    ["Return", "UnwindResume", "verihook::sys::os::__ulock_wake"] ++
  same [«os_map»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::os::mmap"] ++
  same [«os_now»]
    ["Return", "UnwindResume", "verihook::os_ops::clock_ops",
      "verihook::sys::os::clock_gettime"] ++
  same [«os_ops_darwin_candidates_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::result::branch", "core::result::from_residual",
      "verihook::layout::candidate", "verihook::layout::search",
      "verihook::os_ops::DarwinOs::region", "verihook::os_ops::darwin_perms_ops"] ++
  same [«os_ops_darwin_perms_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "verihook::os_ops::darwin_walk"] ++
  same [«os_ops_darwin_protect_ops»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::unwrap_or",
      "verihook::abi::addr", "verihook::abi::flags", "verihook::abi::new",
      "verihook::abi::revert", "verihook::abi::size",
      "verihook::os_ops::DarwinOs::spares_callees", "verihook::os_ops::Protect::apply",
      "verihook::os_ops::darwin_perms_ops", "verihook::os_ops::validate"] ++
  same [«os_ops_darwin_walk»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::unwrap_or", "core::result::branch", "core::result::from_residual",
      "verihook::maps::cover", "verihook::os_ops::DarwinOs::region"] ++
  same [«os_page_size»]
    ["Return", "UnwindResume", "verihook::sys::os::getpagesize"] ++
  same [«os_perms»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::os_ops::darwin_perms_ops",
      "verihook::sys::os::vm"] ++
  same [«os_pid»]
    ["Return", "UnwindResume", "verihook::abi::owner_pid", "verihook::sys::os::getpid"] ++
  same [«os_protect»]
    ["Return", "UnwindResume", "verihook::os_ops::darwin_protect_ops"] ++
  same [«os_region»]
    ["Assert", "Goto", "Indirect", "Return", "Switch", "UndefinedBehavior",
      "UnwindResume", "core::num::checked_add", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "core::slice::as_mut_ptr", "core::slice::len"] ++
  same [«os_spares_callees»]
    ["Drop(core::array::iter::IntoIter::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::array::iter::into_iter",
      "core::iter::traits::iterator::Iterator::all"] ++
  same [«os_spares_callees_Closure_call_once»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::addr",
      "verihook::abi::page_disjoint", "verihook::abi::size"] ++
  same [«os_spares_callees_call_mut»]
    ["Return", "UnwindResume", "core::result::is_ok_and", "verihook::sys::os::region"] ++
  same [«os_spares_callees_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::spares_callees::call_mut"] ++
  same [«os_tid»]
    ["Return", "UnwindResume", "verihook::os_ops::thread_id",
      "verihook::sys::os::pthread_mach_thread_np", "verihook::sys::os::pthread_self"] ++
  same [«os_unmap»]
    ["Return", "UnwindResume", "verihook::sys::os::munmap"] ++
  same [«os_vm»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::transmute", "core::result::branch",
      "core::result::from_residual", "verihook::sys::os::page_size",
      "verihook::sys::os::vm::call"] ++
  same [«os_vm_call»]
    ["Return", "UnwindResume", "core::bool::then_some", "core::ffi::c_str::as_ptr",
      "core::option::ok_or", "core::ptr::mut_ptr::is_null", "verihook::sys::os::dlsym"] ++
  same [«os_vm_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::os::vm::call"] ++
  same [«os_vm_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::vm::call_mut"] ++
  same [«os_yield_now»]
    ["Return", "UnwindResume", "verihook::sys::os::sched_yield"]

def quiesceEvents : EventTable :=
  same [«os_poll_wait»]
    ["Return", "UnwindResume", "verihook::sync::wait_until_ops"] ++
  same [«os_check»]
    ["Return", "UnwindResume", "verihook::quiesce::check"] ++
  same [«os_now_4»]
    ["Return", "UnwindResume", "verihook::sys::os::now"] ++
  same [«os_futex_ready»]
    ["Return", "UnwindResume", "verihook::sys::os::futex_wait"] ++
  same [«os_PENDING_OLD», «os_SLOTS», «os_read_field_call_once»,
      «os_read_field_call_once_3», «quiesce_LEAVING», «quiesce_SLOTS_MAX»]
    ["Return"] ++
  same [«os_PENDING_SIG», «os_PENDING_USED», «os_WAKE», «os_WRITER_PID», «os_WRITER_TID»]
    ["Return", "UnwindResume", "verihook::sys::atomic::new"] ++
  same [«os_acquire»]
    ["Return", "UnwindResume", "verihook::sync::gate_acquire_ops"] ++
  same [«os_action»]
    ["Return", "UnwindResume", "verihook::sys::os::sigaction"] ++
  same [«os_busy»]
    ["Return", "UnwindResume", "verihook::sys::atomic::load"] ++
  same [«os_commit»]
    ["Drop", "Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::option::Option::DropGlue)", "Drop(core::result::Result::DropGlue)",
      "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::ops::function::FnOnce::call_once", "core::option::ok_or",
      "core::option::take", "core::result::branch", "core::result::from_residual"] ++
  same [«os_finish»]
    ["Return", "UnwindResume", "verihook::sync::gate_finish_ops"] ++
  same [«os_getdents»]
    ["Return", "UnwindResume", "core::slice::as_mut_ptr", "core::slice::len",
      "verihook::sys::os::sys"] ++
  same [«os_handler»]
    ["Return", "UnwindResume", "verihook::sys::os::park_sigaction"] ++
  same [«os_now_3»]
    ["Return", "UnwindResume", "verihook::sys::os::now"] ++
  same [«os_pending», «os_used»]
    ["Return", "UnwindResume", "verihook::sys::atomic::load_acquire"] ++
  same [«os_pid_3»]
    ["Return", "UnwindResume", "verihook::sys::os::pid"] ++
  same [«os_previous»]
    ["Return", "UnwindResume", "core::array::each_ref", "core::array::map"] ++
  same [«os_read_field»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::ffi::c_str::from_bytes_with_nul", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::result::map_err",
      "verihook::sys::os::each_line"] ++
  same [«os_read_field_call_mut»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::is_some",
      "core::option::map", "core::option::ok_or", "core::option::replace",
      "core::result::branch", "core::result::from_residual",
      "core::slice::copy_from_slice", "core::slice::get_mut", "core::slice::len",
      "core::slice::strip_prefix"] ++
  same [«os_read_field_call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::read_field::call_mut"] ++
  same [«os_reset»]
    ["Return", "UnwindResume", "verihook::sys::atomic::reset"] ++
  same [«os_save_old»]
    ["Assert", "Return", "UnwindResume", "verihook::sys::atomic::store_release"] ++
  same [«os_save_signal», «os_save_used», «os_writer_pid», «os_writer_tid»]
    ["Return", "UnwindResume", "verihook::sys::atomic::store_release"] ++
  same [«os_signal»]
    ["Return", "UnwindResume", "verihook::sys::os::tgkill"] ++
  same [«os_task_starttime»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::ffi::c_str::from_bytes_with_nul", "core::option::branch",
      "core::option::from_residual", "core::result::ok", "core::slice::get",
      "verihook::maps::format_proc_status", "verihook::sys::os::with_proc"] ++
  same [«os_task_starttime_call_once»]
    ["Return", "UnwindResume", "verihook::os_ops::read_proc_once_ops"] ++
  same [«os_tasks»]
    ["Return", "UnwindResume", "verihook::sys::os::with_proc"] ++
  same [«os_tasks_call_once»]
    ["Return", "UnwindResume", "verihook::quiesce::scan"] ++
  same [«os_tid_3»]
    ["Return", "UnwindResume", "verihook::sys::os::tid"] ++
  same [«os_wake»]
    ["Return", "UnwindResume", "verihook::sys::atomic::signal_all"] ++
  same [«os_yield_now_3»]
    ["Return", "UnwindResume", "verihook::sys::os::yield_now"] ++
  same [«quiesce_acquire_round»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::saturating_add", "core::result::branch", "core::result::from_residual",
      "verihook::quiesce::QuiesceOs::acquire", "verihook::quiesce::QuiesceOs::now",
      "verihook::quiesce::QuiesceOs::pid", "verihook::quiesce::QuiesceOs::tid",
      "verihook::quiesce::recover_pending"] ++
  same [«quiesce_all_still_parked»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::quiesce::QuiesceOs::load"] ++
  same [«quiesce_await_slots»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::result::branch", "core::result::from_residual",
      "verihook::quiesce::QuiesceOs::poll_wait"] ++
  same [«quiesce_blocked»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "verihook::maps::format_proc_status", "verihook::maps::signal_is_blocked",
      "verihook::quiesce::status_field"] ++
  same [«quiesce_check»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "verihook::lifecycle::drained", "verihook::quiesce::QuiesceOs::load",
      "verihook::quiesce::QuiesceOs::signal",
      "verihook::quiesce::QuiesceOs::task_starttime", "verihook::quiesce::blocked"] ++
  same [«quiesce_clear_pending»]
    ["Return", "UnwindResume", "verihook::quiesce::QuiesceOs::save_signal",
      "verihook::quiesce::QuiesceOs::save_used"] ++
  same [«quiesce_commit_if_parked»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::branch", "core::result::from_residual",
      "verihook::quiesce::Commit::commit", "verihook::quiesce::QuiesceOs::now",
      "verihook::quiesce::all_still_parked"] ++
  same [«quiesce_drain_slots»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::quiesce::QuiesceOs::load", "verihook::quiesce::QuiesceOs::poll_wait",
      "verihook::quiesce::retire"] ++
  same [«quiesce_entries»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::result::branch",
      "core::result::from_residual", "core::slice::len", "verihook::quiesce::entry",
      "verihook::quiesce::invite"] ++
  same [«quiesce_entry»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::slice::get",
      "core::slice::len", "verihook::maps::parse_dirent64", "verihook::maps::parse_uint"] ++
  same [«quiesce_finish»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::is_ok",
      "verihook::lifecycle::finish", "verihook::quiesce::QuiesceOs::finish",
      "verihook::quiesce::QuiesceOs::save_used",
      "verihook::quiesce::QuiesceOs::writer_pid",
      "verihook::quiesce::QuiesceOs::writer_tid", "verihook::quiesce::clear_pending",
      "verihook::quiesce::release", "verihook::quiesce::restore_disposition"] ++
  same [«quiesce_install»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::ne", "core::intrinsics::sub_with_overflow",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::num::saturating_sub", "core::result::branch",
      "core::result::from_residual", "verihook::quiesce::QuiesceOs::action",
      "verihook::quiesce::QuiesceOs::handler", "verihook::quiesce::clear_pending",
      "verihook::quiesce::restore_disposition", "verihook::quiesce::save_pending"] ++
  same [«quiesce_invite»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::option::eq",
      "core::option::unwrap_or", "core::result::branch",
      "core::result::from_residual", "verihook::lifecycle::slot_invite_action",
      "verihook::quiesce::QuiesceOs::load", "verihook::quiesce::QuiesceOs::signal",
      "verihook::quiesce::QuiesceOs::store",
      "verihook::quiesce::QuiesceOs::task_starttime", "verihook::quiesce::blocked",
      "verihook::quiesce::retire"] ++
  same [«quiesce_lower_free»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::num::saturating_sub",
      "verihook::quiesce::QuiesceOs::action"] ++
  same [«quiesce_outside»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::lifecycle::slot_parked_outside",
      "verihook::quiesce::QuiesceOs::load"] ++
  same [«quiesce_park_all»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::result::branch", "core::result::from_residual",
      "verihook::lifecycle::snapshot", "verihook::quiesce::QuiesceOs::now",
      "verihook::quiesce::QuiesceOs::tasks", "verihook::quiesce::await_slots",
      "verihook::quiesce::outside", "verihook::quiesce::status_field"] ++
  same [«quiesce_recover_if_pending»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::quiesce::QuiesceOs::busy",
      "verihook::quiesce::QuiesceOs::finish", "verihook::quiesce::acquire_round"] ++
  same [«quiesce_recover_pending»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::result::is_ok", "verihook::quiesce::QuiesceOs::finish",
      "verihook::quiesce::QuiesceOs::pending",
      "verihook::quiesce::QuiesceOs::previous",
      "verihook::quiesce::QuiesceOs::save_used",
      "verihook::quiesce::QuiesceOs::store", "verihook::quiesce::QuiesceOs::used",
      "verihook::quiesce::QuiesceOs::wake",
      "verihook::quiesce::QuiesceOs::writer_pid",
      "verihook::quiesce::QuiesceOs::writer_tid", "verihook::quiesce::clear_pending",
      "verihook::quiesce::drain_slots", "verihook::quiesce::restore_disposition",
      "verihook::quiesce::retire"] ++
  same [«quiesce_release»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::saturating_add", "core::result::branch", "core::result::from_residual",
      "verihook::quiesce::QuiesceOs::now", "verihook::quiesce::QuiesceOs::wake",
      "verihook::quiesce::drain_slots"] ++
  same [«quiesce_restore_disposition»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::result::is_ok", "verihook::quiesce::QuiesceOs::action",
      "verihook::quiesce::QuiesceOs::handler"] ++
  same [«quiesce_retire»]
    ["Return", "UnwindResume", "verihook::quiesce::QuiesceOs::store"] ++
  same [«quiesce_save_pending»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter",
      "verihook::quiesce::QuiesceOs::save_old",
      "verihook::quiesce::QuiesceOs::save_signal"] ++
  same [«quiesce_scan»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "verihook::quiesce::QuiesceOs::getdents",
      "verihook::quiesce::QuiesceOs::now", "verihook::quiesce::entries"] ++
  same [«quiesce_settle»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::result::is_err", "verihook::quiesce::QuiesceOs::now",
      "verihook::quiesce::QuiesceOs::poll_wait", "verihook::quiesce::QuiesceOs::reset",
      "verihook::quiesce::QuiesceOs::writer_pid",
      "verihook::quiesce::QuiesceOs::writer_tid", "verihook::quiesce::commit_if_parked",
      "verihook::quiesce::lower_free", "verihook::quiesce::park_all",
      "verihook::quiesce::release"] ++
  same [«quiesce_status_field»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "core::slice::get", "verihook::maps::parse_uint",
      "verihook::maps::unique_field", "verihook::quiesce::QuiesceOs::read_field"] ++
  same [«quiesce_with_quiesced_threads»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::result::branch",
      "core::result::from_residual", "core::result::is_err",
      "verihook::quiesce::QuiesceOs::finish", "verihook::quiesce::QuiesceOs::futex_ready",
      "verihook::quiesce::QuiesceOs::now", "verihook::quiesce::acquire_round",
      "verihook::quiesce::finish", "verihook::quiesce::install",
      "verihook::quiesce::recover_if_pending", "verihook::quiesce::settle"]

def parkEvents : EventTable :=
  same [«atomic_signaled»]
    ["Return", "UnwindResume", "core::sync::atomic::load"] ++
  same [«atomic_wait»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::sync::atomic::as_ptr",
      "verihook::sys::os::futex_wait", "verihook::sys::os::yield_now"] ++
  same [«atomic_wait_bounded»]
    ["Drop", "Drop(DropGlue)", "Return", "UnwindResume", "UnwindTerminate",
      "verihook::sync::event_wait_ops"] ++
  same [«atomic_writer_alive»]
    ["Return", "UnwindResume", "core::ops::function::FnMut::call_mut"] ++
  same [«os_call_mut_3», «os_call_once_7»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::writer_alive"] ++
  same [«os_load»]
    ["Return", "UnwindResume", "core::option::map_or", "core::slice::get"] ++
  same [«os_load_call_once»]
    ["Assert", "Return", "UnwindResume", "verihook::sys::atomic::load_acquire"] ++
  same [«os_park_trampoline»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::ptr::mut_ptr::add",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::read",
      "verihook::quiesce::on_park", "verihook::sys::os::tid"] ++
  same [«os_store»]
    ["Assert", "Return", "UnwindResume", "verihook::sys::atomic::store_release"] ++
  same [«os_wait»]
    ["Return", "UnwindResume", "verihook::sys::atomic::wait_bounded"] ++
  same [«os_writer_alive»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::atomic::load_acquire",
      "verihook::sys::os::tgkill"] ++
  same [«quiesce_on_park»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::quiesce::QuiesceOs::load", "verihook::quiesce::QuiesceOs::store",
      "verihook::quiesce::QuiesceOs::wait"] ++
  same [«sync_event_wait_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "verihook::sync::EventOs::signaled", "verihook::sync::EventOs::wait",
      "verihook::sync::EventOs::writer_alive", "verihook::sync::event_should_wait"]

-- Locations of aggregate construction and dispatch can differ (e.g. Read).
-- Each row gives the caller, body, constructor PC, variant, byte offset and call PC.
abbrev Site := String × Body × Nat × String × Nat × Nat

def linuxSites : List Site := [
  ("verihook::sys::os::apply", os_apply_2, 0, "Call::Protect", 136, 0),
  ("verihook::sys::os::check_leave", os_check_leave, 0, "Sys::Shadow", 381, 0),
  ("verihook::sys::os::futex_wait", os_futex_wait_2, 3, "Sys::Futex", 708, 3),
  ("verihook::sys::os::futex_wake", os_futex_wake_2, 0, "Sys::Futex", 445, 0),
  ("verihook::sys::os::getdents", os_getdents, 2, "Sys::Tasks", 193, 2),
  ("verihook::sys::os::map", os_map_2, 1, "Sys::Map", 222, 1),
  ("verihook::sys::os::mask_signals", os_mask_signals_2, 1, "Sys::Mask", 227, 1),
  ("verihook::sys::os::now", os_now_2, 1, "Sys::Clock", 234, 1),
  ("verihook::sys::os::pid", os_pid_2, 0, "Sys::Pid", 59, 0),
  ("verihook::sys::os::read", os_read, 1, "Sys::Read", 57, 2),
  ("verihook::sys::os::restore_signals", os_restore_signals_2, 1, "Sys::Mask", 186, 1),
  ("verihook::sys::os::sigaction::call_mut", os_sigaction_call_mut, 0, "Sys::Action", 41, 0),
  ("verihook::sys::os::sys", os_sys, 0, "Call::Sys", 111, 0),
  ("verihook::sys::os::tgkill", os_tgkill, 0, "Sys::Signal", 41, 0),
  ("verihook::sys::os::tid", os_tid_2, 0, "Sys::Tid", 59, 0),
  ("verihook::sys::os::unmap", os_unmap_2, 0, "Sys::Unmap", 59, 0),
  ("verihook::sys::os::with_proc", os_with_proc, 0, "Sys::Open", 59, 2),
  ("verihook::sys::os::with_proc", os_with_proc, 5, "Sys::Close", 98, 5),
  ("verihook::sys::os::yield_now", os_yield_now_2, 0, "Sys::Yield", 59, 0)]

def operationAt (f : Body) (pc offset : Nat) (fragment : String) : Bool :=
  match f.code[pc]? with
  | none => false
  | some b => fragment.toByteArray.data.toList.isPrefixOf
      (b.operations.toByteArray.data.toList.drop offset)

def checkSite : Site → Bool
  | (name, f, pc, tag, offset, call) =>
    operationAt f pc offset (tag ++ " {") &&
    (f.code.zipIdx.filter (fun (b, _) => b.event == "verihook::sys::os::sys" ||
      b.event == "verihook::sys::os::syscall")).map Prod.snd ==
      (if name == "verihook::sys::os::with_proc" then [2, 5] else [call]) &&
    (f.code[call]?).map Block.event == some
      (if tag == "Call::Protect" || tag == "Call::Sys" then "verihook::sys::os::syscall"
       else "verihook::sys::os::sys")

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
  (os_vm.code.zipIdx.filter (fun (b, _) => b.event == "verihook::sys::os::vm::call")).map Prod.snd =
    [0, 3, 6] ∧
  operationAt os_vm 0 337 "verihook::sys::os::vm::{promoted_const}" = true ∧
  operationAt os_vm 3 337 "verihook::sys::os::vm::{promoted_const#1}" = true ∧
  operationAt os_vm 6 341 "verihook::sys::os::vm::{promoted_const#2}" = true ∧
  operationAt os_apply 2 81 "(*(*self)).protect_fn; storage_live(_9); _9 = copy mach_task_self_;" = true ∧
  operationAt os_region 2 138 "mach_task_self_;" = true ∧
  operationAt os_region 2 70 "(*(*self)).query;" = true ∧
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
    "_46 = copy args_3[copy _47]; asm!(\"svc 0\", in(\"x8\") move _30, inlateout(\"x0\") move _31 => ret, in(\"x1\") move _34, in(\"x2\") move _37, in(\"x3\") move _40, in(\"x4\") move _43, in(\"x5\") move _46, options(nostack)) -> fallthrough: bb15, unwind: bb16;"] ∧
  asmOperations os_syscall_2 = [
    "_46 = copy args_3[copy _47]; asm!(\"syscall\", inlateout(\"ax\") move _30 => ret, in(\"di\") move _31, in(\"si\") move _34, in(\"dx\") move _37, in(\"r10\") move _40, in(\"r8\") move _43, in(\"r9\") move _46, lateout(\"cx\") _, lateout(\"r11\") _, options(nostack)) -> fallthrough: bb15, unwind: bb16;"] ∧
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

-- Bind both successor lists and operands at the selected MIR blocks.
-- For a CAS this includes the success/failure argument positions.
def atomicSite (body : Body) (pc : Nat) (name : String) (edges : List Nat)
    (args : List (Nat × String)) : Bool :=
  match body.code[pc]? with
  | none => false
  | some b => b.event == name && b.next == edges &&
      args.all fun (offset,text) => operationAt body pc offset text

def ControlOrders : Prop :=
  atomicSite slots 0 "verihook::sys::atomic::lock" [1, 2]
    [(54, "_2 = &CONTROL; _1 = &(*_2)"), (142, "(move _1, read CONTROL_TIMEOUT_NS)")] ∧
  atomicSite atomic_lock_inner 0 "verihook::sync::lock_ops" [1, 9]
    [(146, "_10 = &(*self).state"), (212, "_9 = (move _10, move _11)"), (733, "impl_MutexOs_for_tuple")] ∧
  atomicSite atomic_drop_3 0 "verihook::sync::unlock_ops" [1, 2]
    [(108, "_6 = &(*(*self)._0).state"), (587, "impl_MutexOs_for_tuple")] ∧
  atomicSite atomic_load 0 "core::sync::atomic::load" [1, 2]
    [(36, "_2 = &(*(*self)._0); storage_live(_3); _3 = core::sync::atomic::Ordering::Acquire {  }; _0 = core::sync::atomic::{Atomic<u64>[{built_in impl Sized for u64}, impl_AtomicPrimitive_for_u64]}::load<'27>(move _2, move _3)")] ∧
  atomicSite sync_lock_ops 14 "verihook::sync::MutexOs::cas_u64" [15, 37]
    [(62, "MutexStep::TryClaim"), (387, "move _36, const true)")] ∧
  atomicSite sync_lock_ops 18 "verihook::sync::MutexOs::cas_u64" [19, 37]
    [(62, "MutexStep::TryPoison"), (256, "read POISONED_U64, const false)")] ∧
  atomicSite sync_lock_ops 22 "verihook::sync::MutexOs::cas_u64" [23, 37]
    [(62, "MutexStep::MarkWaiters"), (393, "move _47, const false)")] ∧
  atomicSite atomic_cas_u64 0 "Switch" [1, 2]
    [(57, "_6 = copy claim; if move _6 -> bb1 else -> bb2")] ∧
  atomicSite atomic_cas_u64 1 "Goto" [3]
    [(0, "order = core::sync::atomic::Ordering::Acquire {  }; goto bb3")] ∧
  atomicSite atomic_cas_u64 2 "Goto" [3]
    [(0, "order = core::sync::atomic::Ordering::AcqRel {  }; goto bb3")] ∧
  atomicSite atomic_cas_u64 3 "core::sync::atomic::compare_exchange" [4, 6]
    [(90, "_9 = &(*(*self)._0); storage_live(_10); _10 = copy old; storage_live(_11); _11 = copy new; storage_live(_12); _12 = copy order; storage_live(_13); _13 = core::sync::atomic::Ordering::Relaxed {  }; _8 = core::sync::atomic::{Atomic<u64>[{built_in impl Sized for u64}, impl_AtomicPrimitive_for_u64]}::compare_exchange<'29>(move _9, move _10, move _11, move _12, move _13)")] ∧
  atomicSite atomic_mark_dirty 0 "core::sync::atomic::fetch_or" [1, 2]
    [(54, "_3 = &(*(*self)._0).state; storage_live(_4); _4 = cast<u64>(read DIRTY); storage_live(_5); _5 = core::sync::atomic::Ordering::AcqRel {  }; _2 = fetch_or<'13>(move _3, move _4, move _5)")] ∧
  atomicSite atomic_mutate 0 "core::sync::atomic::fetch_or" [1, 10]
    [(56, "_4 = &(*(*self)._0).state; storage_live(_5); _5 = cast<u64>(read DIRTY); storage_live(_6); _6 = core::sync::atomic::Ordering::AcqRel {  }; prev = fetch_or<'25>(move _4, move _5, move _6)")] ∧
  atomicSite atomic_mutate 1 "core::cell::get" [2, 6]
    [(226, "_12 = copy prev"), (262, "_13 = cast<u64>(read DIRTY); _11 = move _12 & move _13"), (356, "_10 = move _11 == const 0u64"), (414, "DirtyGuard { _0: move _8, _1: move _10 }")] ∧
  atomicSite atomic_drop_2 0 "Switch" [1, 4]
    [(36, "_2 = copy (*self)._1; if move _2 -> bb1 else -> bb4")] ∧
  atomicSite atomic_drop_2 1 "core::sync::atomic::fetch_and" [2, 3]
    [(36, "_4 = &(*(*self)._0); storage_live(_5); storage_live(_6); _6 = cast<u64>(read DIRTY); _5 = ~(move _6); storage_dead(_6); storage_live(_7); _7 = core::sync::atomic::Ordering::Release {  }; _3 = fetch_and<'13>(move _4, move _5, move _7)")] ∧
  atomicSite sync_unlock_ops 0 "verihook::sync::MutexOs::swap" [1, 7]
    [(144, "(move _5, const 0u64)")] ∧
  atomicSite atomic_swap 0 "core::sync::atomic::swap" [1, 2]
    [(36, "_3 = &(*(*self)._0); storage_live(_4); _4 = copy word; storage_live(_5); _5 = core::sync::atomic::Ordering::Release {  }; _0 = core::sync::atomic::{Atomic<u64>[{built_in impl Sized for u64}, impl_AtomicPrimitive_for_u64]}::swap<'27>(move _3, move _4, move _5)")]

def GateOrders : Prop :=
  atomicSite os_busy 0 "verihook::sys::atomic::load" [1, 2]
    [(113, "&QUIESCE_LOCK"), (187, "impl_GateOs_for_ref")] ∧
  atomicSite os_acquire 0 "verihook::sync::gate_acquire_ops" [1, 2]
    [(95, "&QUIESCE_LOCK"), (408, "impl_GateOs_for_ref")] ∧
  atomicSite os_finish 0 "verihook::sync::gate_finish_ops" [1, 2]
    [(95, "&QUIESCE_LOCK"), (480, "impl_GateOs_for_ref")] ∧
  atomicSite atomic_load_2 0 "core::sync::atomic::load" [1, 2]
    [(36, "_2 = &(*(*self)); storage_live(_3); _3 = core::sync::atomic::Ordering::Acquire {  }; _0 = core::sync::atomic::{Atomic<u32>[{built_in impl Sized for u32}, impl_AtomicPrimitive_for_u32]}::load<'10>(move _2, move _3)")] ∧
  atomicSite atomic_cas_u32 0 "core::sync::atomic::compare_exchange" [1, 3]
    [(72, "_6 = &(*(*self)); storage_live(_7); _7 = copy old; storage_live(_8); _8 = copy new; storage_live(_9); _9 = core::sync::atomic::Ordering::Acquire {  }; storage_live(_10); _10 = core::sync::atomic::Ordering::Relaxed {  }; _5 = core::sync::atomic::{Atomic<u32>[{built_in impl Sized for u32}, impl_AtomicPrimitive_for_u32]}::compare_exchange<'12>(move _6, move _7, move _8, move _9, move _10)")] ∧
  atomicSite atomic_store 0 "core::sync::atomic::store" [1, 2]
    [(36, "_3 = &(*(*self)); storage_live(_4); _4 = copy word; storage_live(_5); _5 = core::sync::atomic::Ordering::Release {  }; _0 = core::sync::atomic::{Atomic<u32>[{built_in impl Sized for u32}, impl_AtomicPrimitive_for_u32]}::store<'10>(move _3, move _4, move _5)")]

def WakeOrders : Prop :=
  atomicSite os_reset 0 "verihook::sys::atomic::reset" [1, 2]
    [(59, "&WAKE")] ∧
  atomicSite os_wait 0 "verihook::sys::atomic::wait_bounded" [1, 2]
    [(59, "&WAKE"), (256, "read PARK_SLICE_NS, read PARK_MAX_WAITS")] ∧
  atomicSite os_wake 0 "verihook::sys::atomic::signal_all" [1, 2]
    [(59, "&WAKE")] ∧
  atomicSite atomic_wait_bounded 0 "Drop" [1, 5]
    [(108, "_9 = &(*self)._0"), (163, "_8 = (move _9, move _10)")] ∧
  atomicSite atomic_wait_bounded 1 "verihook::sync::event_wait_ops" [2, 5]
    [(374, "impl_EventOs_for_tuple_ref")] ∧
  atomicSite atomic_signaled 0 "core::sync::atomic::load" [1, 2]
    [(36, "_2 = &(*(*self)._0); storage_live(_3); _3 = core::sync::atomic::Ordering::Acquire {  }; _0 = core::sync::atomic::{Atomic<u32>[{built_in impl Sized for u32}, impl_AtomicPrimitive_for_u32]}::load<'27>(move _2, move _3)")] ∧
  atomicSite atomic_reset 0 "core::sync::atomic::store" [1, 2]
    [(54, "_3 = &(*self)._0; storage_live(_4); _4 = core::sync::atomic::Ordering::Release {  }; _2 = core::sync::atomic::{Atomic<u32>[{built_in impl Sized for u32}, impl_AtomicPrimitive_for_u32]}::store<'7>(move _3, const 0u32, move _4)")] ∧
  atomicSite atomic_signal_all 0 "core::sync::atomic::store" [1, 4]
    [(54, "_3 = &(*self)._0; storage_live(_4); _4 = core::sync::atomic::Ordering::Release {  }; _2 = core::sync::atomic::{Atomic<u32>[{built_in impl Sized for u32}, impl_AtomicPrimitive_for_u32]}::store<'8>(move _3, const 1u32, move _4)")]

def SlotOrders : Prop :=
  atomicSite atomic_load_acquire 0 "core::sync::atomic::load" [1, 2]
    [(36, "_2 = &(*self)._0; storage_live(_3); _3 = core::sync::atomic::Ordering::Acquire {  }; _0 = core::sync::atomic::{Atomic<usize>[{built_in impl Sized for usize}, impl_AtomicPrimitive_for_usize]}::load<'7>(move _2, move _3)")] ∧
  atomicSite atomic_store_release 0 "core::sync::atomic::store" [1, 2]
    [(54, "_4 = &(*self)._0; storage_live(_5); _5 = copy value; storage_live(_6); _6 = core::sync::atomic::Ordering::Release {  }; _3 = core::sync::atomic::{Atomic<usize>[{built_in impl Sized for usize}, impl_AtomicPrimitive_for_usize]}::store<'7>(move _4, move _5, move _6)")] ∧
  atomicSite os_writer_alive 0 "verihook::sys::atomic::load_acquire" [1, 10]
    [(78, "&WRITER_PID"), (133, "{AtomicWord}::load_acquire")] ∧
  atomicSite os_writer_alive 1 "verihook::sys::atomic::load_acquire" [2, 10]
    [(112, "&WRITER_TID"), (167, "{AtomicWord}::load_acquire")] ∧
  atomicSite os_writer_pid 0 "verihook::sys::atomic::store_release" [1, 2]
    [(59, "&WRITER_PID"), (146, "{AtomicWord}::store_release")] ∧
  atomicSite os_writer_tid 0 "verihook::sys::atomic::store_release" [1, 2]
    [(59, "&WRITER_TID"), (146, "{AtomicWord}::store_release")] ∧
  atomicSite os_pending 0 "verihook::sys::atomic::load_acquire" [1, 2]
    [(59, "&PENDING_SIG"), (114, "{AtomicWord}::load_acquire")] ∧
  atomicSite os_save_signal 0 "verihook::sys::atomic::store_release" [1, 2]
    [(59, "&PENDING_SIG"), (147, "{AtomicWord}::store_release")] ∧
  atomicSite os_used 0 "verihook::sys::atomic::load_acquire" [1, 2]
    [(54, "_3 = &PENDING_USED; _2 = &(*_3)"), (145, "(move _2)")] ∧
  atomicSite os_save_used 0 "verihook::sys::atomic::store_release" [1, 2]
    [(54, "_4 = &PENDING_USED; _3 = &(*_4)"), (177, "(move _3, move _5)")] ∧
  atomicSite os_previous 0 "core::array::each_ref" [1, 3]
    [(72, "_4 = &PENDING_OLD; _3 = &(*_4); _2 = each_ref"), (180, "(move _3)")] ∧
  atomicSite os_previous 1 "core::array::map" [2, 3]
    [(612, "(move _2, const verihook::sys::atomic::{AtomicWord}::load_acquire")] ∧
  atomicSite os_save_old 0 "Assert" [1, 3]
    [(72, "_5 = &PENDING_OLD"), (109, "_6 = copy i")] ∧
  atomicSite os_save_old 1 "verihook::sys::atomic::store_release" [2, 3]
    [(0, "_4 = &(*_5)[copy _6]"), (116, "(move _4, move _8)")] ∧
  atomicSite os_load 0 "core::slice::get" [1, 3]
    [(95, "&SLOTS"), (219, "_8 = copy i"), (478, "(move _5, move _8)")] ∧
  atomicSite os_load 1 "core::option::map_or" [2, 3]
    [(85, "load::{closure} { _0: move field }")] ∧
  atomicSite os_load_call_once 0 "Assert" [1, 3]
    [(164, "_6 = move _1._0; _7 = @discriminant(_6); _5 = cast<usize>(move _7)")] ∧
  atomicSite os_load_call_once 1 "verihook::sys::atomic::load_acquire" [2, 3]
    [(0, "_4 = &(*slot)[copy _5]"), (82, "(move _4)")] ∧
  atomicSite os_store 0 "Assert" [1, 4]
    [(110, "_6 = &SLOTS"), (141, "_7 = copy i")] ∧
  atomicSite os_store 1 "Assert" [2, 4]
    [(37, "_10 = move field; _11 = @discriminant(_10); _9 = cast<usize>(move _11)")] ∧
  atomicSite os_store 2 "verihook::sys::atomic::store_release" [3, 4]
    [(0, "_5 = &(*_6)[copy _7][copy _9]"), (50, "_13 = copy value"), (128, "(move _5, move _13)")] ∧
  atomicSite quiesce_check 2 "verihook::quiesce::QuiesceOs::load" [3, 40]
    [(19, "i_4 = copy ((*self) as variant Wait::Pc)._0"), (231, "_9 = copy i_4"),
     (265, "_10 = Field::SavedPc"), (320, "(move _8, move _9, move _10)")]

end Flow.Runtime
