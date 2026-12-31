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
  same [«ARM», «ARM_2», «GotSlot», «Handler_on_entry», «Handler_on_leave», «Handler_on_replace»,
      «RETURN_SITES», «assert_fields_are_eq», «assert_fields_are_eq_2», «clone»,
      «clone_2», «clone_3», «clone_4», «set_override»]
    ["Return"] ++
  same [«CONTROL»]
    ["Return", "UnwindResume", "verihook::sys::atomic::new"] ++
  same [«MACHINE», «eq_2»]
    ["Goto", "Return", "Switch"] ++
  same [«_», «__2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::mem::size_of", "core::panicking::panic"] ++
  same [«atomic__»]
    ["Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::panicking::panic"] ++
  same [«default»]
    ["Return", "UnwindResume", "core::default::default"] ++
  same [«eq»]
    ["Return", "UnwindResume", "core::intrinsics::discriminant_value"] ++
  same [«eq_3»]
    ["Return", "UnwindResume", "core::num::nonzero::eq"] ++
  same [«fmt»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::fmt::debug_c_like_enum_write_str"] ++
  same [«fmt_2»]
    ["Return", "UnwindResume", "core::fmt::debug_struct_field4_finish"] ++
  same [«fmt_3»]
    ["Return", "UnwindResume", "core::fmt::debug_struct_field1_finish"] ++
  same [«panic»]
    ["UndefinedBehavior", "UnwindResume", "verihook::sys::ih_unreachable_panic"]

def pureEvents : EventTable :=
  same [«aarch64_branch»]
    ["Return", "UnwindResume", "verihook::aarch64::relocate"] ++
  same [«aarch64_class», «abi_accepted_address», «abi_check_leave», «abi_fast_frame»,
      «abi_fast_gpr», «abi_linux_flags», «abi_mach_protection», «abi_map_flags»,
      «abi_original», «abi_owner_pid», «abi_revert», «abi_select», «abi_sigprocmask»,
      «abi_slot_write», «abi_text_write», «elf_metadata», «elf_pointer_kind»,
      «got_exchange», «got_exchange_result», «got_slot_action», «got_valid_slot»,
      «hotpatch_validate_call_mut», «layout_larger», «layout_slot», «layout_smaller»,
      «lifecycle_can_overwrite_landing», «lifecycle_decode», «lifecycle_drained»,
      «lifecycle_finish», «lifecycle_live_quiescent», «lifecycle_pc_disjoint»,
      «lifecycle_permitted», «lifecycle_published», «lifecycle_slot_invite_action»,
      «lifecycle_transition», «maps_next_vma», «maps_unique_field», «patch_branch_class»,
      «registry_conflicts», «return_stack_bias», «return_stack_bypassed»,
      «return_stack_enter», «return_stack_owns_frame», «return_stack_saved_pc»,
      «stack_args_eq», «stack_args_with_sp», «sync_event_should_wait», «sync_needs_wake»,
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
      «abi_AT_FDCWD», «abi_AT_HWCAP», «abi_AT_HWCAP2», «abi_AT_PAGESZ»,
      «abi_CLOCK_GETTIME», «abi_CLOEXEC», «abi_DARWIN_MAP_PRIVATE_ANON», «abi_EACCES»,
      «abi_EBADF», «abi_EBUSY», «abi_EEXIST», «abi_EINTR», «abi_EINVAL», «abi_EIO»,
      «abi_EM_AARCH64», «abi_EM_X86_64», «abi_ENOMEM», «abi_ENOSPC», «abi_ENOSYS»,
      «abi_EOPNOTSUPP», «abi_ERANGE», «abi_ESRCH», «abi_FAST_LINK», «abi_FRAME_ARM»,
      «abi_FRAME_X86», «abi_FUTEX», «abi_FUTEX_WAIT_PRIVATE», «abi_FUTEX_WAKE_PRIVATE»,
      «abi_GETDENTS64», «abi_GETPID», «abi_GETTID», «abi_INTEL_ARGS», «abi_INTEL_NR»,
      «abi_INTEL_SIGPROCMASK», «abi_PROT_BTI», «abi_PT_DYNAMIC», «abi_PT_GNU_RELRO»,
      «abi_PT_LOAD», «abi_READ», «abi_RETURN_PC», «abi_RT_SIGACTION», «abi_RW»,
      «abi_RWX», «abi_RX», «abi_SA_RESTART», «abi_SA_RESTORER», «abi_SA_SIGINFO»,
      «abi_SCHED_YIELD», «abi_SHSTK_STATUS», «abi_SIGNAL_PC», «abi_SIGSET_SIZE»,
      «abi_SIG_BLOCK», «abi_SIG_SETMASK», «abi_SITE_ORIGINAL_OFFSET»,
      «abi_STACK_FRAME_BYTES», «abi_STACK_RETURN», «abi_STDIO_FD_END», «abi_SYS_CLOSE»,
      «abi_SYS_MMAP», «abi_SYS_MPROTECT», «abi_SYS_MUNMAP», «abi_SYS_OPENAT»,
      «abi_SYS_READ», «abi_TGKILL», «abi_VM_PROT_COPY», «abi_X86_CARRIER»,
      «abi_X86_RESULT», «abi_addr», «abi_clone», «abi_flags», «abi_is_return»,
      «abi_is_stack_return», «abi_open_args», «abi_osxsave», «abi_signal_args»,
      «abi_size», «clone», «elf_EMPTY_SEGMENT», «elf_EMPTY_SEGMENT_PromotedConst»,
      «elf_clone», «elf_clone_2», «elf_headers_PromotedConst»,
      «elf_headers_PromotedConst1», «elf_headers_call_once», «elf_headers_call_once_2»,
      «elf_segment_call_once», «elf_u32at_call_once», «elf_u64at_call_once»,
      «got_DARWIN_FIND», «got_HEADER_SIZE», «got_PHDR_LIMIT», «got_WALK_LIMIT»,
      «hotpatch_validate_PromotedConst», «layout_reachable_PromotedConst»,
      «layout_reachable_PromotedConst1», «lifecycle_IH_FAST_ABI»,
      «lifecycle_IH_HOTPATCH», «lifecycle_IH_INT_ONLY», «lifecycle_IH_LIVE»,
      «lifecycle_IH_QUIESCENT», «lifecycle_IH_STACK_FRAME», «lifecycle_clone»,
      «lifecycle_clone_2», «lifecycle_clone_3», «maps_ibt_token_PromotedConst»,
      «maps_threads_header_PromotedConst», «patch_finish_PromotedConst»,
      «patch_has_endbr64_PromotedConst», «patch_landing_PromotedConst»,
      «patch_qword_call_once», «registry_CAPACITY», «registry_EMPTY», «registry_INITIAL»,
      «registry_clone», «return_stack_CAPACITY», «return_stack_ENTRY_GUARD»,
      «return_stack_PREVIOUS», «return_stack_SAVE_GUARD», «return_stack_TLS_SIZE»,
      «return_stack_clone», «stack_args_assert_fields_are_eq», «stack_args_clone»,
      «stack_args_entry_start_PromotedConst», «stack_args_is_x86_byte_op»,
      «stack_args_is_x86_grp», «stack_args_is_x86_noop», «stack_args_is_x86_vec»,
      «stack_args_overlap», «stack_args_step_x86_PromotedConst», «stack_args_with_fp»,
      «stack_args_x86_lea_PromotedConst», «stack_args_x86_lea_PromotedConst1»,
      «stack_args_x86_lea_PromotedConst2», «stack_args_x86_lea_PromotedConst3»,
      «stack_args_x86_lea_PromotedConst4», «stack_args_x86_lea_PromotedConst5»,
      «sync_CONTROL_SLICE_NS», «sync_CONTROL_TIMEOUT_NS», «sync_DEPTH_MAX_RETRIES»,
      «sync_DIRTY», «sync_FALLBACK_ITERS», «sync_GATE_MAX_RETRIES»,
      «sync_MAX_CONTROL_ATTEMPTS», «sync_MAX_EINTR_RETRIES», «sync_MAX_PID»,
      «sync_MAX_PROC_READS», «sync_MAX_RT_SIGNALS», «sync_MAX_VMA_STEPS»,
      «sync_PARK_MAX_WAITS», «sync_PARK_SLICE_NS», «sync_POISONED», «sync_POISONED_U64»,
      «sync_POLL_MAX_ITERS», «sync_WAITERS», «sync_YIELD_LIMIT», «sync_clone»,
      «sync_clone_2», «thunk_ARM», «thunk_FAST_A», «thunk_FAST_X», «thunk_TAIL»,
      «thunk_X86», «thunk_build_PromotedConst», «thunk_build_PromotedConst1»,
      «thunk_build_PromotedConst2», «thunk_build_PromotedConst3»,
      «thunk_check_fast_PromotedConst», «thunk_check_fast_PromotedConst1»,
      «thunk_check_fast_PromotedConst2», «thunk_check_fast_PromotedConst3»,
      «thunk_fast_PromotedConst», «thunk_fast_PromotedConst1»,
      «thunk_fast_PromotedConst2», «thunk_validate_PromotedConst»,
      «thunk_validate_PromotedConst1», «thunk_validate_PromotedConst2»,
      «thunk_validate_PromotedConst3», «validator_stream_PromotedConst»,
      «validator_stream_PromotedConst1», «x86_assert_fields_are_eq», «x86_clone»,
      «x86_clone_2», «x86_clone_3», «x86_clone_4», «x86_clone_6»,
      «x86_emit_PromotedConst», «x86_emit_PromotedConst1», «x86_emit_PromotedConst2»,
      «x86_target_call_once»]
    ["Return"] ++
  same [«abi_HWCAP2_BTI», «abi_HWCAP_PACA», «abi_cache_lines», «lifecycle_LEAVING_BIT»,
      «stack_args_is_arm_reg_alu»]
    ["Assert", "Return", "UnwindResume"] ++
  same [«abi_clock_ns», «return_stack_carrier_address»]
    ["Return", "UnwindResume", "core::num::wrapping_add", "core::num::wrapping_mul"] ++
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
  same [«abi_return_mode»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::is_return",
      "verihook::abi::is_stack_return"] ++
  same [«abi_sign_sp»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_sub"] ++
  same [«abi_xsave_mask»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::osxsave"] ++
  same [«delta», «layout_valid_page», «maps_distance», «maps_signal_is_blocked»,
      «patch_publication», «return_stack_peek_top», «return_stack_pending_depth»,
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
      "core::slice::get", "core::slice::iter", "core::slice::iter::all",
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
  same [«lifecycle_retry»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::lifecycle::can_overwrite_landing"] ++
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
      "core::array::equality::ne", "core::result::branch", "core::result::from_residual",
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
  same [«return_stack_pop_destination»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::wrapping_add"] ++
  same [«return_stack_pop_mode»]
    ["Goto", "Return", "Switch", "UndefinedBehavior"] ++
  same [«return_stack_resolve»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add"] ++
  same [«return_stack_save»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_sub"] ++
  same [«return_stack_stub»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add",
      "verihook::return_stack::bias"] ++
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
  same [«stack_args_arm_single_info», «stack_args_x86_sib», «sync_darwin_wait_micros»,
      «sync_encode_mutex», «sync_encode_owner»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume"] ++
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
  same [«x86_boundary», «x86_boundary_2»]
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
      "verihook::x86::emit", "verihook::x86::layout"] ++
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
  same [«callback_trampoline»]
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
      "core::mem::maybe_uninit::uninit", "core::ptr::mut_ptr::is_null",
      "core::ptr::mut_ptr::write", "verihook::abi::intel_context",
      "verihook::abi::is_stack_return", "verihook::sys::context", "verihook::sys::route"] ++
  same [«ih_dispatch_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::iter::traits::iterator::Iterator::for_each",
      "core::mem::maybe_uninit::uninit", "core::option::is_none",
      "core::ptr::const_ptr::sub", "core::ptr::mut_ptr::cast",
      "core::ptr::mut_ptr::wrapping_add", "core::ptr::mut_ptr::write",
      "core::slice::as_mut_ptr", "verihook::abi::is_return",
      "verihook::sys::authenticate", "verihook::sys::context", "verihook::sys::route"] ++
  same [«ih_dispatch_call_mut», «ih_dispatch_call_mut_2»]
    ["Assert", "Return", "UnwindResume", "verihook::sys::snapshot"] ++
  same [«ih_dispatch_call_once», «ih_dispatch_call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::ih_dispatch::call_mut"] ++
  same [«ih_dispatch_fast»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::intrinsics::sub_with_overflow",
      "core::iter::adapters::enumerate::next", "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate",
      "core::iter::traits::iterator::Iterator::take", "core::mem::maybe_uninit::uninit",
      "core::option::unwrap_or_else", "core::ptr::mut_ptr::add",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::wrapping_add",
      "core::ptr::mut_ptr::write", "core::slice::iter_mut", "verihook::abi::fast_frame",
      "verihook::abi::fast_gpr", "verihook::abi::fast_sp_offset",
      "verihook::abi::is_return", "verihook::abi::is_stack_return",
      "verihook::abi::select", "verihook::sys::context", "verihook::sys::route",
      "verihook::sys::snapshot"] ++
  same [«ih_dispatch_fast_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::adapters::enumerate::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate",
      "core::iter::traits::iterator::Iterator::take", "core::mem::maybe_uninit::uninit",
      "core::option::is_none", "core::option::unwrap_or_else", "core::ptr::mut_ptr::add",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::wrapping_add",
      "core::ptr::mut_ptr::write", "core::slice::iter_mut", "verihook::abi::fast_frame",
      "verihook::abi::fast_gpr", "verihook::abi::fast_sp_offset",
      "verihook::abi::is_return", "verihook::abi::is_stack_return",
      "verihook::sys::authenticate", "verihook::sys::context", "verihook::sys::route",
      "verihook::sys::snapshot"] ++
  same [«ih_dispatch_fast_call_once», «pop_call_once_3», «pop_call_once_4», «strip_pac_2»,
      «tls_offset»]
    ["Return"] ++
  same [«ih_resolve_return_pc»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::bool::then_some",
      "core::option::map_or", "core::ptr::mut_ptr::is_aligned",
      "core::ptr::mut_ptr::is_null"] ++
  same [«ih_resolve_return_pc_call_once»]
    ["Return", "UnwindResume", "verihook::sys::resolve_return_pc"] ++
  same [«ih_saved_return_pc»]
    ["Return", "UnwindResume", "verihook::sys::saved_return_pc"] ++
  same [«pop»]
    ["Assert", "Goto", "Indirect", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cell::get", "core::cmp::impls::max", "core::intrinsics::sub_with_overflow",
      "core::intrinsics::transmute", "core::option::and_then", "core::option::is_some",
      "core::option::map", "core::slice::as_ptr", "core::slice::get",
      "verihook::return_stack::bias", "verihook::return_stack::carrier_address",
      "verihook::return_stack::owns_frame", "verihook::return_stack::peek_top",
      "verihook::return_stack::pop_destination", "verihook::return_stack::pop_mode",
      "verihook::return_stack::top", "verihook::sys::atomic::decrement_bounded",
      "verihook::sys::atomic::fetch_sub_release", "verihook::sys::atomic::load_acquire",
      "verihook::sys::atomic::store_release", "verihook::sys::tls_offset"] ++
  same [«pop_call_once», «pop_call_once_2»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::as_ref",
      "verihook::sys::atomic::load_acquire"] ++
  same [«reserve_leave»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cell::get", "core::slice::as_ptr",
      "verihook::return_stack::carrier_address", "verihook::return_stack::reserve_step",
      "verihook::return_stack::save", "verihook::sys::atomic::store_release"] ++
  same [«reserve_leave_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::cell::get", "core::slice::as_ptr",
      "verihook::abi::sign_sp", "verihook::return_stack::carrier_address",
      "verihook::return_stack::reserve_step", "verihook::return_stack::save",
      "verihook::sys::atomic::store_release", "verihook::sys::authenticate",
      "verihook::sys::sign"] ++
  same [«resolve_return_pc», «resolve_return_pc_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cell::get", "core::cmp::impls::min", "core::intrinsics::sub_with_overflow",
      "core::option::and_then", "core::option::is_some", "core::ptr::mut_ptr::cast",
      "core::slice::get", "verihook::return_stack::peek",
      "verihook::return_stack::pending_depth", "verihook::sys::atomic::load_acquire",
      "verihook::sys::ih_tls_address"] ++
  same [«resolve_return_pc_call_once», «resolve_return_pc_call_once_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::ptr::mut_ptr::as_ref",
      "verihook::return_stack::resolve", "verihook::sys::atomic::load_acquire"] ++
  same [«resolve_return_pc_call_once_3»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::ptr::mut_ptr::as_ref",
      "verihook::abi::sign_sp", "verihook::return_stack::resolve",
      "verihook::sys::atomic::load_acquire", "verihook::sys::sign"] ++
  same [«return_stack_carrier_address»]
    ["Return", "UnwindResume", "core::num::wrapping_add", "core::num::wrapping_mul"] ++
  same [«return_stack_resolve»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add"] ++
  same [«route»]
    ["Drop(DropGlue)", "Drop(core::array::iter::IntoIter::DropGlue)",
      "Drop(core::iter::adapters::flatten::Flatten::DropGlue)",
      "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)", "Goto", "Indirect",
      "Return", "Switch", "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::array::iter::into_iter", "core::iter::adapters::flatten::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::flatten", "core::option::is_none",
      "core::option::is_some", "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::is_null",
      "verihook::abi::original", "verihook::abi::return_mode",
      "verihook::return_stack::enter", "verihook::sys::atomic::enter",
      "verihook::sys::atomic::fetch_add_acq_rel",
      "verihook::sys::atomic::fetch_sub_release", "verihook::sys::atomic::load_acquire",
      "verihook::sys::atomic::store_release", "verihook::sys::ih_tls_address",
      "verihook::sys::pop", "verihook::sys::reserve_leave"] ++
  same [«saved_return_pc»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast", "verihook::return_stack::saved_pc",
      "verihook::sys::atomic::load_acquire", "verihook::sys::ih_tls_address"] ++
  same [«snapshot»]
    ["Return", "UnwindResume", "core::ptr::write_volatile"] ++
  same [«sync_decrement_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "verihook::return_stack::release_step",
      "verihook::sync::DepthOs::cas_depth"] ++
  same [«tls_offset_2»]
    ["Return", "UnwindResume", "verihook::sys::ih_return_offset"]

def parkAuxEvents : EventTable :=
  same [«atomic_call_mut», «atomic_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::atomic::load_acquire"] ++
  same [«os_quiesce_call_mut», «os_quiesce_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::writer_alive"]

def parkWrapperEvents : EventTable :=
  same [«os_futex_wait_2»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::slice::as_ptr",
      "verihook::sys::os::sys"] ++
  same [«os_tgkill», «os_yield_now_2»]
    ["Return", "UnwindResume", "verihook::sys::os::sys"] ++
  same [«os_tid_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::os::sys"]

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
    ["Goto", "Return", "Switch"] ++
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
  same [«atomic_lock»]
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
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "verihook::sync::GateOs::cas_u32",
      "verihook::sync::GateOs::load", "verihook::sync::gate_acquire"] ++
  same [«sync_gate_finish_ops»]
    ["Return", "UnwindResume", "verihook::sync::GateOs::store", "verihook::sync::gate_release"] ++
  same [«sync_lock_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "verihook::sync::MutexOs::cas_u64",
      "verihook::sync::MutexOs::elapsed", "verihook::sync::MutexOs::futex_wait",
      "verihook::sync::MutexOs::load", "verihook::sync::MutexOs::yield_now",
      "verihook::sync::mutex_step"] ++
  same [«sync_unlock_ops»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sync::MutexOs::futex_wake",
      "verihook::sync::MutexOs::swap", "verihook::sync::needs_wake"] ++
  same [«sync_wait_until_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::result::branch",
      "core::result::from_residual", "verihook::sync::PollOs::check",
      "verihook::sync::PollOs::now", "verihook::sync::PollOs::yield_now",
      "verihook::sync::poll_should_continue"]

def leaveEvents : EventTable :=
  same [«atomic_read»]
    ["Return", "UnwindResume", "core::cell::get"] ++
  same [«check_leave», «ih_set_leave_Closure_call_once», «ih_set_leave_call_once_2»]
    ["Return"] ++
  same [«check_leave_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::is_some",
      "verihook::sys::os::check_leave"] ++
  same [«ih_set_leave»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else",
      "verihook::sys::ih_set_leave::call"] ++
  same [«ih_set_leave_call»]
    ["Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate", "core::option::map_or",
      "core::ptr::null_mut", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "verihook::registry::find", "verihook::sys::atomic::read",
      "verihook::sys::atomic::store_release", "verihook::sys::check_leave",
      "verihook::sys::slots"] ++
  same [«ih_set_leave_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::ih_set_leave::call"] ++
  same [«ih_set_leave_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::ih_set_leave::call_mut"] ++
  same [«set_leave»]
    ["Return", "UnwindResume", "core::bool::then_some", "core::num::nonzero::get",
      "verihook::sys::checked", "verihook::sys::ih_set_leave"]

def toggleEvents : EventTable :=
  same [«detach», «enable»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::nonzero::get", "core::result::branch", "core::result::from_residual",
      "verihook::sys::checked", "verihook::sys::toggle"] ++
  same [«ih_detach», «ih_enable»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else", "verihook::sys::toggle"] ++
  same [«ih_detach_call_once», «ih_enable_call_once», «toggle_PromotedConst»]
    ["Return"] ++
  same [«toggle», «toggle_2»]
    ["Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate", "core::ptr::null_mut",
      "core::result::branch", "core::result::from_residual", "core::result::map_err",
      "verihook::lifecycle::eq", "verihook::lifecycle::toggle",
      "verihook::registry::find", "verihook::sys::atomic::load_acquire",
      "verihook::sys::atomic::mark_dirty", "verihook::sys::atomic::mutate",
      "verihook::sys::atomic::read", "verihook::sys::atomic::store_release",
      "verihook::sys::change", "verihook::sys::checked", "verihook::sys::release",
      "verihook::sys::set_return", "verihook::sys::slots"] ++
  same [«toggle_call_once»]
    ["Return", "UnwindResume", "verihook::registry::take"]

def pointerEvents : EventTable :=
  same [«checked»]
    ["Return", "UnwindResume", "core::bool::then_some", "core::option::ok_or"] ++
  same [«ih_pointer_replace»]
    ["Drop(core::result::Result::DropGlue)", "Return", "UnwindResume", "UnwindTerminate",
      "core::result::and_then", "core::result::unwrap_or_else", "verihook::sys::slots"] ++
  same [«ih_pointer_replace_call»]
    ["Return", "UnwindResume", "verihook::sys::replace"] ++
  same [«ih_pointer_replace_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::ih_pointer_replace::call"] ++
  same [«ih_pointer_replace_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::ih_pointer_replace::call_mut"] ++
  same [«ih_pointer_replace_call_once_2»]
    ["Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::result::and_then", "verihook::sys::pointer_perms"] ++
  same [«ih_pointer_replace_call_once_3»]
    ["Return"] ++
  same [«page_size»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::bool::then_some",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "verihook::layout::valid_page", "verihook::sys::os::page_size"] ++
  same [«pointer_perms»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "core::result::map_err",
      "verihook::abi::slot_write", "verihook::got::valid_slot",
      "verihook::sys::os::perms"] ++
  same [«protection»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::os_ops::validate"] ++
  same [«replace»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::got::exchange_result",
      "verihook::got::slot_action", "verihook::sys::atomic::exchange",
      "verihook::sys::atomic::load_acquire", "verihook::sys::checked",
      "verihook::sys::os::vm", "verihook::sys::page_size", "verihook::sys::protection",
      "verihook::sys::replace::call"] ++
  same [«replace_call»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::os::protect"] ++
  same [«replace_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::replace::call"] ++
  same [«replace_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::replace::call_mut"]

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
      "core::result::from_residual", "verihook::sys::checked",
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
  same [«alloc_site_pages»]
    ["Drop(core::array::iter::IntoIter::DropGlue)",
      "Drop(core::iter::adapters::take::Take::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::array::iter::into_iter", "core::iter::traits::iterator::Iterator::find_map",
      "core::iter::traits::iterator::Iterator::take", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::result::inspect_err",
      "verihook::sys::os::candidates", "verihook::sys::os::map"] ++
  same [«alloc_site_pages_call»]
    ["Return", "UnwindResume", "core::result::ok", "verihook::sys::os::map"] ++
  same [«alloc_site_pages_call_2», «release»]
    ["Return", "UnwindResume", "verihook::sys::os::unmap"] ++
  same [«alloc_site_pages_call_mut», «alloc_site_pages_call_mut_2»]
    ["Return", "UnwindResume", "verihook::sys::alloc_site_pages::call"] ++
  same [«alloc_site_pages_call_once», «alloc_site_pages_call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::alloc_site_pages::call_mut"] ++
  same [«atomic_DirtyGuard_DropGlue»]
    ["Return", "UnwindResume", "verihook::sys::atomic::drop"] ++
  same [«atomic_acquire»]
    ["Return", "UnwindResume", "verihook::sync::gate_acquire_ops"] ++
  same [«atomic_commit_text»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::adapters::enumerate::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate", "core::ptr::write_volatile",
      "core::result::branch", "core::result::from_residual", "core::slice::iter",
      "core::sync::atomic::fence", "core::sync::atomic::store", "verihook::abi::text_write",
      "verihook::sys::checked", "verihook::sys::os::flush", "verihook::sys::os::protect",
      "verihook::sys::protection"] ++
  same [«atomic_commit_text_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::adapters::enumerate::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::enumerate", "core::ptr::write_volatile",
      "core::result::branch", "core::result::from_residual", "core::slice::iter",
      "core::sync::atomic::fence", "core::sync::atomic::store", "verihook::abi::text_write",
      "verihook::sys::checked", "verihook::sys::os::flush", "verihook::sys::os::protect",
      "verihook::sys::os::vm", "verihook::sys::protection"] ++
  same [«atomic_drop_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::sync::atomic::fetch_and"] ++
  same [«atomic_exchange»]
    ["Return", "UnwindResume", "core::result::is_ok", "core::sync::atomic::compare_exchange"] ++
  same [«atomic_finish»]
    ["Return", "UnwindResume", "verihook::sync::gate_finish_ops"] ++
  same [«atomic_is_busy», «atomic_load_relaxed», «atomic_load_u64_seq_cst»]
    ["Return", "UnwindResume", "core::sync::atomic::load"] ++
  same [«atomic_mark_dirty»]
    ["Return", "UnwindResume", "core::sync::atomic::fetch_or"] ++
  same [«atomic_mutate»]
    ["Drop", "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::cell::get", "core::ops::function::FnOnce::call_once",
      "core::sync::atomic::fetch_or"] ++
  same [«atomic_new», «atomic_new_4», «atomic_new_5»]
    ["Return", "UnwindResume", "core::sync::atomic::new"] ++
  same [«atomic_new_2»]
    ["Return", "UndefinedBehavior", "core::sync::atomic::new"] ++
  same [«atomic_new_3»]
    ["Drop", "Drop(core::cell::UnsafeCell::DropGlue)", "Return", "UnwindResume",
      "UnwindTerminate", "core::cell::new", "core::sync::atomic::new"] ++
  same [«atomic_publish_xsave», «atomic_reset», «atomic_store_relaxed»]
    ["Return", "UnwindResume", "core::sync::atomic::store"] ++
  same [«atomic_signal_all»]
    ["Return", "UnwindResume", "core::sync::atomic::as_ptr", "core::sync::atomic::store",
      "verihook::sys::os::futex_wake"] ++
  same [«atomic_wait_until»]
    ["Drop", "Return", "UnwindResume", "UnwindTerminate", "verihook::sync::wait_until_ops"] ++
  same [«attach», «attach_got»]
    ["Return", "UnwindResume", "verihook::sys::open"] ++
  same [«attach_2», «attach_3»]
    ["Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::result::Result::DropGlue)",
      "Drop(verihook::sys::atomic::MutexGuard::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::mem::maybe_uninit::write", "core::ptr::const_ptr::is_null",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::is_null", "core::ptr::null_mut",
      "core::result::branch", "core::result::from_residual", "core::result::inspect_err",
      "core::result::is_ok", "core::result::map_err", "verihook::lifecycle::plan",
      "verihook::lifecycle::published", "verihook::registry::plan",
      "verihook::sys::atomic::mark_dirty", "verihook::sys::atomic::mutate",
      "verihook::sys::atomic::read", "verihook::sys::atomic::store_release",
      "verihook::sys::change", "verihook::sys::prepare", "verihook::sys::release",
      "verihook::sys::set_return", "verihook::sys::slots"] ++
  same [«attach_call», «attach_call_2», «prepare_call_once_4», «prepare_call_once_5»]
    ["Return", "UnwindResume", "verihook::sys::release"] ++
  same [«attach_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::attach::call"] ++
  same [«attach_call_once»]
    ["Return", "UnwindResume", "verihook::sys::ih_attach"] ++
  same [«attach_call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::attach::call_mut"] ++
  same [«attach_call_once_3»]
    ["Return", "UnwindResume", "verihook::registry::reserve"] ++
  same [«attach_call_once_4»]
    ["Return", "UnwindResume", "verihook::registry::take"] ++
  same [«attach_got_call_once»]
    ["Return", "UnwindResume", "core::num::nonzero::get", "verihook::sys::ih_got_attach"] ++
  same [«auto_frame»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::impls::max", "core::cmp::impls::min",
      "core::intrinsics::sub_with_overflow", "core::num::saturating_add",
      "core::num::saturating_sub", "core::slice::raw::from_raw_parts",
      "verihook::stack_args::register_only"] ++
  same [«call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::GotSlot"] ++
  same [«call_once_2»]
    ["Return", "UndefinedBehavior", "verihook::sys::errno"] ++
  same [«change»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::got::exchange",
      "verihook::sys::patch_text", "verihook::sys::replace"] ++
  same [«errno», «ih_attach_call_once», «ih_got_attach_call_once_2»,
      «ih_reclaim_quiescent_call_once», «open_call_once_2», «prepare_call_once_2»,
      «reclaim_quiescent_call_once», «synthesize_call_once»]
    ["Return"] ++
  same [«ih_attach»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else", "verihook::sys::attach"] ++
  same [«ih_got_attach»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::ptr::const_ptr::is_null",
      "core::ptr::mut_ptr::is_null", "core::ptr::null_mut", "core::result::and_then",
      "core::result::unwrap_or_else", "verihook::sys::pointer_perms"] ++
  same [«ih_got_attach_call»]
    ["Return", "UnwindResume", "core::ptr::mut_ptr::cast",
      "verihook::sys::atomic::load_acquire", "verihook::sys::attach"] ++
  same [«ih_got_attach_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::ih_got_attach::call"] ++
  same [«ih_got_attach_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::ih_got_attach::call_mut"] ++
  same [«ih_reclaim_quiescent»]
    ["Return", "UnwindResume", "core::result::unwrap_or_else", "verihook::sys::toggle"] ++
  same [«lifecycle_retry»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::lifecycle::can_overwrite_landing"] ++
  same [«open»]
    ["Drop", "Goto", "Return", "Switch", "UnwindResume", "UnwindTerminate",
      "core::num::nonzero::new", "core::ops::function::FnOnce::call_once", "core::option::map",
      "core::option::ok_or", "core::ptr::const_ptr::cast_mut", "core::ptr::from_ref",
      "core::ptr::mut_ptr::cast", "core::ptr::null_mut", "verihook::sys::open::call"] ++
  same [«open_call»]
    ["Return", "UnwindResume", "core::bool::then_some"] ++
  same [«open_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::open::call"] ++
  same [«open_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::open::call_mut"] ++
  same [«patch_publication»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow"] ++
  same [«patch_text», «patch_text_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::result::map_err",
      "core::slice::get", "verihook::patch::publication", "verihook::patch::qword",
      "verihook::patch::replacement", "verihook::sys::atomic::load_u64_seq_cst",
      "verihook::sys::protection", "verihook::sys::with_signal_guard"] ++
  same [«patch_text_call»]
    ["Return", "UnwindResume", "verihook::sys::atomic::commit_text"] ++
  same [«patch_text_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::patch_text::call"] ++
  same [«patch_text_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::patch_text::call_mut"] ++
  same [«patch_text_call_once_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::lifecycle::live_quiescent",
      "verihook::sys::os::single_threaded", "verihook::sys::patch_text::call"] ++
  same [«patch_text_call_once_3»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::result::branch",
      "core::result::from_residual", "verihook::lifecycle::live_quiescent",
      "verihook::sys::os::quiesce::recover_if_pending",
      "verihook::sys::os::quiesce::with_quiesced_threads",
      "verihook::sys::os::single_threaded", "verihook::sys::patch_text::call"] ++
  same [«prepare»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::bool::then", "core::core_arch::x86::cpuid::__cpuid",
      "core::intrinsics::add_with_overflow", "core::mem::maybe_uninit::write",
      "core::option::map_or", "core::option::unwrap_or", "core::ptr::mut_ptr::cast",
      "core::ptr::null_mut", "core::result::and_then", "core::result::branch",
      "core::result::from_residual", "core::result::inspect_err",
      "verihook::abi::osxsave", "verihook::abi::select", "verihook::abi::xsave_mask",
      "verihook::return_stack::stub", "verihook::sys::alloc_site_pages",
      "verihook::sys::atomic::new", "verihook::sys::atomic::publish_xsave",
      "verihook::sys::auto_frame", "verihook::sys::check_leave",
      "verihook::sys::os::flush", "verihook::sys::os::vm", "verihook::sys::page_size",
      "verihook::sys::pointer_perms", "verihook::sys::protection",
      "verihook::sys::synthesize", "verihook::sys::tls_offset"] ++
  same [«prepare_2»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::mem::maybe_uninit::write",
      "core::option::map_or", "core::ptr::mut_ptr::cast", "core::ptr::null_mut",
      "core::result::and_then", "core::result::branch", "core::result::from_residual",
      "core::result::inspect_err", "verihook::abi::select",
      "verihook::return_stack::stub", "verihook::sys::alloc_site_pages",
      "verihook::sys::atomic::new", "verihook::sys::auto_frame",
      "verihook::sys::check_leave", "verihook::sys::os::flush", "verihook::sys::os::vm",
      "verihook::sys::page_size", "verihook::sys::pointer_perms",
      "verihook::sys::protection", "verihook::sys::synthesize",
      "verihook::sys::tls_offset"] ++
  same [«prepare_call_once»]
    ["Return", "UnwindResume", "core::core_arch::x86::xsave::_xgetbv"] ++
  same [«prepare_call_once_3»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::sys::checked",
      "verihook::sys::os::protect", "verihook::sys::protection"] ++
  same [«reclaim_quiescent»]
    ["Return", "UnwindResume", "core::num::nonzero::get", "core::result::map_err",
      "verihook::sys::checked", "verihook::sys::ih_reclaim_quiescent"] ++
  same [«return_stack_stub»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::num::wrapping_add",
      "verihook::return_stack::bias"] ++
  same [«set_return»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::slice::get",
      "verihook::sys::atomic::store_release"] ++
  same [«synthesize», «synthesize_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "core::result::map_err",
      "core::slice::raw::from_raw_parts", "core::slice::raw::from_raw_parts_mut",
      "verihook::abi::select", "verihook::lifecycle::retry",
      "verihook::patch::has_endbr64", "verihook::patch::synthesize",
      "verihook::sys::os::ibt", "verihook::sys::synthesize"] ++
  same [«synthesize_3»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::as_ref",
      "core::option::is_some_and", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "core::slice::raw::from_raw_parts",
      "core::slice::raw::from_raw_parts_mut", "verihook::abi::select",
      "verihook::lifecycle::retry", "verihook::patch::synthesize",
      "verihook::sys::os::pac", "verihook::sys::synthesize"] ++
  same [«synthesize_4»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::as_ref",
      "core::option::is_some_and", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "core::slice::raw::from_raw_parts",
      "core::slice::raw::from_raw_parts_mut", "verihook::abi::select",
      "verihook::lifecycle::retry", "verihook::patch::synthesize",
      "verihook::sys::os::bti", "verihook::sys::os::pac", "verihook::sys::synthesize"] ++
  same [«with_signal_guard»]
    ["Drop", "Drop(core::result::Result::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::ops::function::FnOnce::call_once", "core::result::branch",
      "core::result::from_residual", "verihook::sys::os::mask_signals",
      "verihook::sys::os::restore_signals"]

def linuxEvents : EventTable :=
  same [«os_NR»]
    ["Goto", "Return", "Switch"] ++
  same [«os_apply_2»]
    ["Return", "UnwindResume", "verihook::sys::os::syscall"] ++
  same [«os_aux_value»]
    ["Return", "UnwindResume", "verihook::sys::os::with_proc"] ++
  same [«os_aux_value_call_once»]
    ["Return", "UnwindResume", "verihook::os_ops::aux_value_ops"] ++
  same [«os_bti»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::sys::os::aux_value", "verihook::sys::os::each_line"] ++
  same [«os_bti_call_mut»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::is_some",
      "core::result::branch", "core::result::from_residual",
      "verihook::os_ops::guarded_ops"] ++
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
  same [«os_flush_2»]
    ["InlineAsm", "Return", "UndefinedBehavior"] ++
  same [«os_flush_3»]
    ["Assert", "Goto", "InlineAsm", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::sub_with_overflow", "core::iter::adapters::step_by::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::step_by", "verihook::abi::cache_lines"] ++
  same [«os_futex_wait_EAGAIN_2», «os_futex_wait_ETIMEDOUT_2»,
      «os_futex_wait_FUTEX_WAIT_PRIVATE», «os_mask_signals_PromotedConst»,
      «os_ops_aux_value_ops_call_once», «os_park_handler_addr», «os_vm_2»]
    ["Return"] ++
  same [«os_futex_wake_2», «os_unmap_2»]
    ["Return", "UnwindResume", "verihook::sys::os::sys"] ++
  same [«os_getdents64», «os_read»]
    ["Return", "UnwindResume", "core::slice::as_mut_ptr", "core::slice::len",
      "verihook::sys::os::sys"] ++
  same [«os_ibt_2»]
    ["Return", "UnwindResume", "core::result::is_err", "verihook::sys::os::each_line"] ++
  same [«os_map_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::accepted_address",
      "verihook::abi::map_flags", "verihook::sys::os::sys", "verihook::sys::os::unmap"] ++
  same [«os_mask_signals_2»]
    ["Return", "UnwindResume", "verihook::abi::signal_args", "verihook::sys::checked",
      "verihook::sys::os::sys"] ++
  same [«os_now_2»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::slice::as_mut_ptr",
      "verihook::abi::clock_ns", "verihook::sys::os::sys"] ++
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
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get", "verihook::os_ops::Lines::visit",
      "verihook::os_ops::LinuxOs::read", "verihook::os_ops::feed"] ++
  same [«os_ops_feed»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::get", "verihook::maps::push_line",
      "verihook::os_ops::Lines::visit"] ++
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
  same [«os_ops_single_threaded_ops»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::slice::starts_with",
      "verihook::maps::single_threaded"] ++
  same [«os_ops_validate»]
    ["Return", "UnwindResume", "verihook::abi::new"] ++
  same [«os_pac_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::sys::os::aux_value"] ++
  same [«os_page_size_2»]
    ["Return", "UnwindResume", "verihook::sys::os::aux_value"] ++
  same [«os_park_sigaction», «os_park_sigaction_2»]
    ["Return", "UnwindResume", "verihook::sys::os::park_handler_addr"] ++
  same [«os_perms_call_mut»]
    ["Return", "UnwindResume", "core::option::is_some", "verihook::os_ops::perms_ops"] ++
  same [«os_perms_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::perms::call_mut"] ++
  same [«os_pid_2»]
    ["Return", "UnwindResume", "verihook::abi::owner_pid", "verihook::sys::os::sys"] ++
  same [«os_protect_2»]
    ["Return", "UnwindResume", "verihook::os_ops::linux_protect_ops"] ++
  same [«os_read_2»]
    ["Return", "UnwindResume", "core::mem::size_of_val", "core::slice::as_mut_ptr",
      "verihook::sys::os::sys"] ++
  same [«os_read_proc_once»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::branch",
      "core::option::from_residual", "core::result::ok", "verihook::sys::os::with_proc"] ++
  same [«os_read_proc_once_call_once»]
    ["Return", "UnwindResume", "verihook::os_ops::read_proc_once_ops"] ++
  same [«os_restore_rt»]
    ["InlineAsm", "UndefinedBehavior"] ++
  same [«os_restore_signals_2»]
    ["Return", "UnwindResume", "verihook::abi::signal_args", "verihook::sys::os::sys"] ++
  same [«os_sigaction»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::map_or", "core::slice::as_mut_ptr", "verihook::sys::os::sys"] ++
  same [«os_sigaction_call_once»]
    ["Return", "UnwindResume", "core::slice::as_ptr"] ++
  same [«os_single_threaded_2»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::is_ok",
      "verihook::sys::os::each_line"] ++
  same [«os_single_threaded_call_mut»]
    ["Return", "UnwindResume", "verihook::os_ops::single_threaded_ops"] ++
  same [«os_single_threaded_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::single_threaded::call_mut"] ++
  same [«os_visit»]
    ["Return", "UnwindResume", "core::ops::function::FnMut::call_mut"] ++
  same [«os_with_proc»]
    ["Drop", "Drop(core::result::Result::DropGlue)", "Goto", "Return", "Switch", "UnwindResume",
      "UnwindTerminate", "core::ffi::c_str::as_ptr", "core::ops::function::FnOnce::call_once",
      "verihook::abi::open_args", "verihook::sys::os::sys"]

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
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sync::darwin_wait_micros",
      "verihook::sys::os::__ulock_wait"] ++
  same [«os_futex_wait_EAGAIN», «os_futex_wait_ETIMEDOUT», «os_futex_wait_ULOCK_WAIT_NO_ERRNO»,
      «os_futex_wake_ULOCK_WAKE_ALL», «os_ibt», «os_mask_signals»,
      «os_now_CLOCK_MONOTONIC», «os_pac», «os_restore_signals», «os_single_threaded»,
      «os_vm_RTLD_DEFAULT»]
    ["Return"] ++
  same [«os_futex_wake»]
    ["Return", "UnwindResume", "verihook::sys::os::__ulock_wake"] ++
  same [«os_map»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::abi::accepted_address",
      "verihook::sys::os::mmap", "verihook::sys::os::unmap"] ++
  same [«os_now»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "verihook::abi::clock_ns",
      "verihook::sys::os::clock_gettime"] ++
  same [«os_ops_darwin_candidates_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::result::branch",
      "core::result::from_residual", "verihook::layout::candidate", "verihook::layout::search",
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
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::option::unwrap_or",
      "core::result::branch", "core::result::from_residual", "verihook::maps::cover",
      "verihook::os_ops::DarwinOs::region"] ++
  same [«os_page_size»]
    ["Return", "UnwindResume", "verihook::sys::os::getpagesize"] ++
  same [«os_perms»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::os_ops::darwin_perms_ops",
      "verihook::sys::os::vm"] ++
  same [«os_perms_2»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual",
      "verihook::sys::os::each_line"] ++
  same [«os_pid»]
    ["Return", "UnwindResume", "verihook::abi::owner_pid", "verihook::sys::os::getpid"] ++
  same [«os_protect»]
    ["Return", "UnwindResume", "verihook::os_ops::darwin_protect_ops"] ++
  same [«os_region»]
    ["Assert", "Goto", "Indirect", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::checked_add", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::as_mut_ptr"] ++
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
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::os::pthread_mach_thread_np",
      "verihook::sys::os::pthread_self"] ++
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
  same [«os_quiesce_LEAVING», «os_quiesce_PENDING_OLD», «os_quiesce_SLOTS»,
      «os_quiesce_blocked_call_once», «os_quiesce_drain_slots_Closure_PromotedConst»,
      «os_quiesce_drain_slots_Closure_call_once», «os_quiesce_invite_call_once»,
      «os_quiesce_scan_PromotedConst», «os_quiesce_scan_PromotedConst1»,
      «os_quiesce_settle_call_mut_2», «os_quiesce_settle_call_once_4»,
      «os_quiesce_status_field_call_once_2»,
      «os_quiesce_with_quiesced_threads_PromotedConst»,
      «os_quiesce_with_quiesced_threads_call_once_3»]
    ["Return"] ++
  same [«os_quiesce_PENDING_SIG», «os_quiesce_PENDING_USED», «os_quiesce_QUIESCE_LOCK»,
      «os_quiesce_WAKE», «os_quiesce_WRITER_PID», «os_quiesce_WRITER_TID»,
      «os_quiesce_new»]
    ["Return", "UnwindResume", "verihook::sys::atomic::new"] ++
  same [«os_quiesce_acquire_round»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::saturating_add", "core::result::branch", "core::result::from_residual",
      "verihook::sys::atomic::acquire", "verihook::sys::os::now",
      "verihook::sys::os::pid", "verihook::sys::os::quiesce::recover_pending",
      "verihook::sys::os::tid"] ++
  same [«os_quiesce_all_still_parked»]
    ["Return", "UnwindResume", "core::iter::traits::iterator::Iterator::all",
      "core::iter::traits::iterator::Iterator::take", "core::slice::iter"] ++
  same [«os_quiesce_all_still_parked_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::atomic::load_acquire"] ++
  same [«os_quiesce_all_still_parked_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::all_still_parked::call_mut"] ++
  same [«os_quiesce_blocked»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::ffi::c_str::from_bytes_with_nul", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::result::map_err",
      "core::slice::get", "verihook::maps::format_proc_status",
      "verihook::maps::signal_is_blocked", "verihook::sys::os::quiesce::status_field"] ++
  same [«os_quiesce_clear_pending», «os_quiesce_retire»]
    ["Return", "UnwindResume", "verihook::sys::atomic::store_release"] ++
  same [«os_quiesce_commit_if_parked»]
    ["Drop", "Drop(core::ops::control_flow::ControlFlow::DropGlue)",
      "Drop(core::option::Option::DropGlue)", "Drop(core::result::Result::DropGlue)", "Goto",
      "Return", "Switch", "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::ops::function::FnOnce::call_once", "core::option::ok_or", "core::option::take",
      "core::result::branch", "core::result::from_residual",
      "verihook::sys::os::quiesce::all_still_parked"] ++
  same [«os_quiesce_drain_slots»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::adapters::take::next", "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::take", "core::slice::iter",
      "verihook::sys::atomic::load_acquire", "verihook::sys::atomic::wait_until",
      "verihook::sys::os::quiesce::retire"] ++
  same [«os_quiesce_drain_slots_call_mut»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::option::is_some_and",
      "core::result::eq", "verihook::lifecycle::drained",
      "verihook::sys::atomic::load_acquire", "verihook::sys::os::quiesce::blocked",
      "verihook::sys::os::quiesce::task_starttime", "verihook::sys::os::tgkill"] ++
  same [«os_quiesce_drain_slots_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::drain_slots::call_mut"] ++
  same [«os_quiesce_finish»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::result::is_ok",
      "verihook::lifecycle::finish", "verihook::sys::atomic::finish",
      "verihook::sys::atomic::store_release",
      "verihook::sys::os::quiesce::clear_pending", "verihook::sys::os::quiesce::release",
      "verihook::sys::os::quiesce::restore_disposition"] ++
  same [«os_quiesce_install»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::array::equality::ne", "core::iter::adapters::rev::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::rev", "core::ops::range::new",
      "core::result::branch", "core::result::from_residual", "core::result::inspect_err",
      "verihook::sys::os::park_sigaction", "verihook::sys::os::quiesce::clear_pending",
      "verihook::sys::os::quiesce::restore_disposition",
      "verihook::sys::os::quiesce::save_pending", "verihook::sys::os::sigaction"] ++
  same [«os_quiesce_install_call_once»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::clear_pending"] ++
  same [«os_quiesce_invite»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::intrinsics::add_with_overflow", "core::iter::adapters::take::next",
      "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::take", "core::option::ok_or",
      "core::result::branch", "core::result::from_residual", "core::result::map_err",
      "core::slice::get", "core::slice::iter", "verihook::lifecycle::slot_invite_action",
      "verihook::sys::atomic::load_acquire", "verihook::sys::atomic::store_relaxed",
      "verihook::sys::atomic::store_release", "verihook::sys::os::quiesce::blocked",
      "verihook::sys::os::quiesce::retire", "verihook::sys::os::quiesce::signal",
      "verihook::sys::os::quiesce::task_starttime"] ++
  same [«os_quiesce_park_all»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "core::slice::iter", "core::slice::iter::all",
      "core::slice::iter::into_iter", "core::slice::iter::next",
      "verihook::lifecycle::snapshot", "verihook::sys::atomic::wait_until",
      "verihook::sys::os::now", "verihook::sys::os::quiesce::park_all::call",
      "verihook::sys::os::with_proc"] ++
  same [«os_quiesce_park_all_call»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::status_field"] ++
  same [«os_quiesce_park_all_call_2»]
    ["Return", "UnwindResume", "verihook::lifecycle::slot_parked_outside",
      "verihook::sys::atomic::load_acquire"] ++
  same [«os_quiesce_park_all_call_mut», «os_quiesce_park_all_call_mut_2»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::park_all::call"] ++
  same [«os_quiesce_park_all_call_mut_3»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::atomic::load_acquire",
      "verihook::sys::atomic::load_relaxed", "verihook::sys::os::tgkill"] ++
  same [«os_quiesce_park_all_call_once», «os_quiesce_park_all_call_once_3»,
      «os_quiesce_park_all_call_once_4»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::park_all::call_mut"] ++
  same [«os_quiesce_park_all_call_once_2»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::scan"] ++
  same [«os_quiesce_recover_if_pending»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::result::branch",
      "core::result::from_residual", "verihook::sys::atomic::finish",
      "verihook::sys::atomic::is_busy", "verihook::sys::os::quiesce::acquire_round"] ++
  same [«os_quiesce_recover_pending»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::array::each_ref",
      "core::array::into_iter", "core::array::map", "core::result::is_err",
      "core::slice::iter::next", "verihook::sys::atomic::finish",
      "verihook::sys::atomic::load_acquire", "verihook::sys::atomic::signal_all",
      "verihook::sys::atomic::store_release",
      "verihook::sys::os::quiesce::clear_pending",
      "verihook::sys::os::quiesce::drain_slots",
      "verihook::sys::os::quiesce::restore_disposition",
      "verihook::sys::os::quiesce::retire"] ++
  same [«os_quiesce_release»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::num::saturating_add", "core::result::branch", "core::result::from_residual",
      "verihook::sys::atomic::signal_all", "verihook::sys::os::now",
      "verihook::sys::os::quiesce::drain_slots"] ++
  same [«os_quiesce_restore_disposition»]
    ["Return", "UnwindResume", "core::result::is_ok_and",
      "verihook::sys::os::park_handler_addr", "verihook::sys::os::sigaction"] ++
  same [«os_quiesce_restore_disposition_call_once»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::result::is_ok",
      "verihook::sys::os::sigaction"] ++
  same [«os_quiesce_save_pending»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::adapters::rev::next", "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::rev", "core::slice::len",
      "verihook::sys::atomic::store_release"] ++
  same [«os_quiesce_scan»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::cmp::impls::eq", "core::intrinsics::add_with_overflow",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::option::ok_or", "core::result::branch", "core::result::from_residual",
      "core::slice::get", "core::slice::is_empty", "verihook::maps::parse_dirent64",
      "verihook::maps::parse_uint", "verihook::sys::os::getdents64",
      "verihook::sys::os::now", "verihook::sys::os::quiesce::invite"] ++
  same [«os_quiesce_settle»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::iter::range::next", "core::iter::traits::collect::into_iter",
      "core::iter::traits::iterator::Iterator::any",
      "core::iter::traits::iterator::Iterator::rev", "core::result::and_then",
      "core::result::is_err", "core::result::is_ok_and", "verihook::sys::atomic::reset",
      "verihook::sys::atomic::store_release", "verihook::sys::atomic::wait_until",
      "verihook::sys::os::now", "verihook::sys::os::quiesce::park_all",
      "verihook::sys::os::quiesce::release"] ++
  same [«os_quiesce_settle_Closure_call_once»]
    ["Assert", "Return", "UnwindResume"] ++
  same [«os_quiesce_settle_call»]
    ["Return", "UnwindResume", "core::result::is_ok_and", "verihook::sys::os::sigaction"] ++
  same [«os_quiesce_settle_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::settle::call"] ++
  same [«os_quiesce_settle_call_once», «os_quiesce_settle_call_once_3»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::settle::call_mut"] ++
  same [«os_quiesce_settle_call_once_2»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::commit_if_parked"] ++
  same [«os_quiesce_signal»]
    ["Return", "UnwindResume", "verihook::sys::os::tgkill"] ++
  same [«os_quiesce_status_field»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::option::and_then", "core::result::branch", "core::result::from_residual",
      "core::result::map_err", "verihook::maps::parse_uint",
      "verihook::maps::unique_field", "verihook::sys::os::each_line"] ++
  same [«os_quiesce_status_field_call_mut»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::option::is_some",
      "core::option::map", "core::option::ok_or", "core::result::branch",
      "core::result::from_residual", "core::slice::copy_from_slice",
      "core::slice::get_mut", "core::slice::len", "core::slice::strip_prefix"] ++
  same [«os_quiesce_status_field_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::status_field::call_mut"] ++
  same [«os_quiesce_status_field_call_once_3»]
    ["Return", "UnwindResume", "core::slice::get"] ++
  same [«os_quiesce_task_starttime»]
    ["Assert", "Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume",
      "core::ffi::c_str::from_bytes_with_nul", "core::option::branch",
      "core::option::from_residual", "core::result::ok", "core::slice::get",
      "verihook::maps::format_proc_status", "verihook::sys::os::read_proc_once"] ++
  same [«os_quiesce_with_quiesced_threads»]
    ["Assert", "Drop", "Drop(core::option::Option::DropGlue)", "Goto", "Return", "Switch",
      "UndefinedBehavior", "UnwindResume", "UnwindTerminate",
      "core::intrinsics::sub_with_overflow", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "core::result::branch",
      "core::result::eq", "core::result::from_residual", "core::result::inspect_err",
      "core::result::is_err", "core::result::is_ok_and", "core::result::map_err",
      "verihook::sys::os::now", "verihook::sys::os::quiesce::acquire_round",
      "verihook::sys::os::quiesce::finish", "verihook::sys::os::quiesce::install",
      "verihook::sys::os::quiesce::settle"] ++
  same [«os_quiesce_with_quiesced_threads_call»]
    ["Goto", "Return", "Switch"] ++
  same [«os_quiesce_with_quiesced_threads_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::os::quiesce::with_quiesced_threads::call"] ++
  same [«os_quiesce_with_quiesced_threads_call_once»]
    ["Return", "UndefinedBehavior",
      "verihook::sys::os::quiesce::with_quiesced_threads::call_mut"] ++
  same [«os_quiesce_with_quiesced_threads_call_once_2»]
    ["Return", "UnwindResume", "verihook::sys::atomic::finish"]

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
  same [«os_park_trampoline»]
    ["Assert", "Goto", "Return", "Switch", "UnwindResume", "core::ptr::mut_ptr::add",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::read",
      "verihook::sys::os::quiesce::on_park", "verihook::sys::os::tid"] ++
  same [«os_quiesce_on_park»]
    ["Goto", "Return", "Switch", "UnwindResume", "core::slice::iter",
      "core::slice::iter::find", "verihook::sys::atomic::store_release",
      "verihook::sys::atomic::wait_bounded"] ++
  same [«os_quiesce_on_park_call_mut»]
    ["Return", "UnwindResume", "verihook::sys::atomic::load_acquire"] ++
  same [«os_quiesce_on_park_call_once»]
    ["Return", "UndefinedBehavior", "verihook::sys::os::quiesce::on_park::call_mut"] ++
  same [«os_quiesce_writer_alive»]
    ["Goto", "Return", "Switch", "UnwindResume", "verihook::sys::atomic::load_acquire",
      "verihook::sys::os::tgkill"] ++
  same [«sync_event_wait_ops»]
    ["Goto", "Return", "Switch", "UndefinedBehavior", "UnwindResume", "core::iter::range::next",
      "core::iter::traits::collect::into_iter", "verihook::sync::EventOs::signaled",
      "verihook::sync::EventOs::wait", "verihook::sync::EventOs::writer_alive",
      "verihook::sync::event_should_wait"]

-- Locations of aggregate construction and dispatch can differ (e.g. Read).
-- Each row gives the caller, body, constructor PC, variant, byte offset and call PC.
abbrev Site := String × Body × Nat × String × Nat × Nat

def linuxSites : List Site := [
  ("verihook::sys::os::apply", os_apply_2, 0, "Call::Protect", 136, 0),
  ("verihook::sys::os::check_leave", os_check_leave, 0, "Sys::Shadow", 381, 0),
  ("verihook::sys::os::futex_wait", os_futex_wait_2, 3, "Sys::Futex", 683, 3),
  ("verihook::sys::os::futex_wake", os_futex_wake_2, 0, "Sys::Futex", 445, 0),
  ("verihook::sys::os::getdents64", os_getdents64, 2, "Sys::Tasks", 192, 2),
  ("verihook::sys::os::map", os_map_2, 1, "Sys::Map", 222, 1),
  ("verihook::sys::os::mask_signals", os_mask_signals_2, 1, "Sys::Mask", 189, 1),
  ("verihook::sys::os::now", os_now_2, 1, "Sys::Clock", 252, 1),
  ("verihook::sys::os::pid", os_pid_2, 0, "Sys::Pid", 59, 0),
  ("verihook::sys::os::read", os_read, 2, "Sys::Read", 192, 2),
  ("verihook::sys::os::read", os_read_2, 1, "Sys::Read", 57, 2),
  ("verihook::sys::os::restore_signals", os_restore_signals_2, 1, "Sys::Mask", 168, 1),
  ("verihook::sys::os::sigaction", os_sigaction, 7, "Sys::Action", 63, 7),
  ("verihook::sys::os::sys", os_sys, 0, "Call::Sys", 111, 0),
  ("verihook::sys::os::tgkill", os_tgkill, 0, "Sys::Signal", 41, 0),
  ("verihook::sys::os::tid", os_tid_2, 0, "Sys::Tid", 60, 0),
  ("verihook::sys::os::unmap", os_unmap_2, 0, "Sys::Unmap", 59, 0),
  ("verihook::sys::os::with_proc", os_with_proc, 0, "Sys::Open", 59, 2),
  ("verihook::sys::os::with_proc", os_with_proc, 8, "Sys::Close", 79, 8),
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
      (if name == "verihook::sys::os::with_proc" then [2, 8] else [call]) &&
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
  operationAt os_region 1 137 "mach_task_self_;" = true ∧
  operationAt os_region 1 69 "(*(*self)).query;" = true ∧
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
