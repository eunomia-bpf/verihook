import InlineHookCore.Verification.Multithread
import InlineHookCore.Verification.RuntimeOrder
import InlineHookCore.Verification.Quiesce
import InlineHookCore.Verification.Live
import InlineHookCore.Verification.Boundary
import InlineHookCore.Verification.MasterNonDestruction
import InlineHookCore.Verification.Loaded
import InlineHookCore.Verification.Registry
import InlineHookCore.Isa.EndToEnd
import InlineHookCore.Verification.Landing
import InlineHookCore.Verification.Pages
import InlineHookCore.Verification.ArmMemoryModel
import InlineHookCore.Verification.Interleaving
import InlineHookCore.Verification.Probes
import InlineHookCore.Verification.StackArgs
import InlineHookCore.Isa.StackArgsRefinement
import InlineHookCore.Verification.Sync
import InlineHookCore.Isa.X86Relocation
import InlineHookCore.Isa.Thunks
import InlineHookCore.Isa.X86Dispatcher
import InlineHookCore.Isa.ArmRelocation
import InlineHookCore.Isa.Check
import InlineHookCore.Isa.AArch64Dispatcher
import InlineHookCore.Extraction
import InlineHookCore.Verification.Parsing
import InlineHookCore.Verification.ProofObligations
import InlineHookCore.Verification.Planning
import InlineHookCore.Verification.Bounds
import InlineHookCore.Verification.Relocation
import InlineHookCore.Verification.Retention
import InlineHookCore.Extraction.FunsExternal_Template
import InlineHookCore.Extraction.TypesExternal_Template
import Lean

#print axioms universal_non_destruction

-- Exercise the trace-indexed interface, including every intermediate step.
example (sys : WeakMemory.SystemAssumptions) {xs s b a u}
    (run : WeakMemory.Trace sys xs s) (mem : (b,a,u) ∈ xs) :
    WeakMemory.Pinned b ∧ SafeStep sys b u a ∧ WeakMemory.Pinned u ∧ WeakMemory.Visible u.log :=
  (universal_non_destruction sys run).2.2.2.2.2.2 b a u mem

-- Project the installation guarantee on the dispatch that writes the bytes.
open inline_hook_core.Multi WeakMemory in
example {sys xs w k s t h cb restored v} (history : Trace sys xs w)
    (trace : MtTrace k sys s) (free : Runnable s t)
    (allow : AllowedAction k sys s t v (.install h cb restored))
    (op : Step sys s.site (.install h cb restored) v) :
    InstalledSafely s {s with site := v} h := by
  have safe := (universal_non_destruction sys history).2.2.2.2.2.1.2.2 trace
  apply safe.2.2.2.2.2.2.2.1 _ (.dispatch t _ v free allow op) h
  · cases op with | attach _ _ _ _ empty => exact empty
  · cases op; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := #[``universal_non_destruction]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    if let some v := info.value? (allowOpaque := true) then
      for c in v.getUsedConstants do
        if c == ``safe_step || c == ``boundary_guarantees || c == ``runtime_guarantees || c == ``universal_non_destruction ||
            #[`WeakMemory,`Installation,`Retention,`inline_hook_core,`PublicIsa,
              `AArch64Dispatcher,`X86Dispatcher,`AtomicQword,`Flow].any (·.isPrefixOf c) then
          pending := pending.push c
  for n in #[``inline_hook_core.concurrency_guarantees,
      ``Flow.Runtime.control_orders,
      ``Flow.Runtime.gate_orders,
      ``Flow.Runtime.wake_orders,
      ``Flow.Runtime.slot_orders,
      ``Flow.Runtime.mir_park_poll,
      ``Flow.Runtime.mir_resume,
      ``Flow.Runtime.mir_handoff,
      ``Flow.Runtime.mir_publication,
      ``WeakMemory.lock_visibility,
      ``WeakMemory.pc_visibility,
      ``WeakMemory.arm_pc_visibility,
      ``WeakMemory.wake_visibility,
      ``inline_hook_core.Multi.safe_execution,
      ``inline_hook_core.Multi.park_bound,
      ``inline_hook_core.Multi.exclusion,
      ``inline_hook_core.Multi.fork_snapshot,
      ``inline_hook_core.Multi.child_lock,
      ``inline_hook_core.Multi.retryable,
      ``inline_hook_core.Multi.recovery_trace,
      ``inline_hook_core.Multi.round_recovery,
      ``inline_hook_core.Multi.crash_prefix,
      ``inline_hook_core.Multi.fork_recovery,
      ``inline_hook_core.Multi.abandoned,
      ``inline_hook_core.Multi.peer_preserves,
      ``inline_hook_core.Multi.wait_progress,
      ``inline_hook_core.Multi.writer_dead,
      ``inline_hook_core.Multi.park_iteration,
      ``inline_hook_core.Multi.commit_exclusion,
      ``inline_hook_core.Multi.commit_result,
      ``inline_hook_core.Multi.settle_result,
      ``inline_hook_core.Multi.patch_exclusion,
      ``inline_hook_core.Multi.drain_recycled,
      ``inline_hook_core.Multi.drain_iteration,
      ``inline_hook_core.Multi.exit_recycled,
      ``inline_hook_core.Multi.finish_word,
      ``inline_hook_core.Multi.install_signal,
      ``inline_hook_core.Multi.RoundHistory.bounds,
      ``inline_hook_core.Multi.round_history,
      ``inline_hook_core.Multi.active_slots,
      ``inline_hook_core.Multi.finish_active,
      ``inline_hook_core.Multi.retry_progress,
      ``inline_hook_core.Multi.install_failed_gate,
      ``inline_hook_core.Multi.retry_held,
      ``inline_hook_core.Multi.writer_responds,
      ``Flow.Runtime.linux_quiesced_change,
      ``inline_hook_core.Multi.pinned,
      ``inline_hook_core.Multi.invariant,
      ``inline_hook_core.Multi.reset_slots,
      ``inline_hook_core.Multi.recover,
      ``inline_hook_core.Multi.outside_slots,
      ``inline_hook_core.Multi.gate_cas,
      ``runtime_guarantees,``safe_step,``WeakMemory.trace_to_graph,``WeakMemory.step_pinned,
      ``WeakMemory.switch_visibility,``WeakMemory.covers,``Retention.saved_return,
      ``Installation.maintenance,``Installation.footprint,``Installation.atomic_safe,
      ``AtomicQword.atomic_qword_result,``inline_hook_core.intel_summary,``Installation.shadow_gate,``inline_hook_core.loaded_find,
      ``PublicIsa.Intel.stream,``PublicIsa.Arm.stream,``inline_hook_core.plan_sound,
      ``inline_hook_core.HookOps.error_codes,
      ``inline_hook_core.HookOps.slot_admission,
      ``inline_hook_core.HookOps.invalid_slot,
      ``inline_hook_core.HookOps.target_selection,
      ``inline_hook_core.HookOps.preflight_data,
      ``inline_hook_core.HookOps.authentication,
      ``inline_hook_core.HookOps.routing,
      ``inline_hook_core.HookOps.synthesis_bound,
      ``inline_hook_core.HookOps.synthesis_suffix,
      ``inline_hook_core.HookOps.synthesis_exhausted,
      ``inline_hook_core.HookOps.synthesis_error,
      ``inline_hook_core.HookOps.synthesis_step,
      ``inline_hook_core.HookOps.drain_bound,
      ``inline_hook_core.HookOps.drain_empty,
      ``inline_hook_core.HookOps.drain_step,
      ``inline_hook_core.HookOps.site_index,
      ``inline_hook_core.StackArgs.register_only_execution,
      ``inline_hook_core.StackArgs.push_rbp_step,``inline_hook_core.StackArgs.arm_frame_run,
      ``inline_hook_core.StackArgs.intel_protection,``inline_hook_core.StackArgs.arm_protection,
      ``inline_hook_core.intel_rust_dispatch,``inline_hook_core.arm_rust_dispatch,
      ``inline_hook_core.rust_return,``inline_hook_core.HookOps.return_transfer,
      ``X86Dispatcher.vector_steps,``X86Dispatcher.fx_roundtrip,
      ``X86Dispatcher.frame_round_trip,``AArch64Dispatcher.frame_round_trip,
      ``X86Dispatcher.edge_stubs_decoded,``X86Dispatcher.darwin_structure,
      ``AArch64Dispatcher.bridge_bytes,``AArch64Dispatcher.darwin_structure,
      ``Installation.window_safe,``inline_hook_core.OS.page_disjoint,
      ``inline_hook_core.OS.verified_protect,``inline_hook_core.OS.protect_live,
      ``inline_hook_core.OS.boundary_trace,``inline_hook_core.OS.step_live,
      ``inline_hook_core.OS.resource_abi,``inline_hook_core.OS.exchange_disjoint,
      ``inline_hook_core.signal_contract,``inline_hook_core.linux_fd_hygiene,
      ``inline_hook_core.OS.relro_restored,``inline_hook_core.OS.read_safe,
      ``inline_hook_core.darwin_unwind_contract,``inline_hook_core.darwin_protect_rollback,
      ``inline_hook_core.stack_frame_unwind_contract,``inline_hook_core.stack_return_sentinels,
      ``inline_hook_core.fast_sp_offset_spec,``inline_hook_core.plan_stack_frame,
      ``Retention.owns_frame_spec,``Retention.peek_top_saved,
      ``inline_hook_core.mode_valid,``AArch64Dispatcher.stack_return_modifier,
      ``X86Dispatcher.stack_frame_stubs_decoded,``AArch64Dispatcher.stack_frame_stubs_decoded,
      ``Installation.endbr64_window,``inline_hook_core.intel_with_summary,``inline_hook_core.terminal_last,
      ``inline_hook_core.can_overwrite_landing_spec,``inline_hook_core.has_endbr64_spec,
      ``inline_hook_core.ThreadStatus.endbr64_skip,``inline_hook_core.ThreadStatus.ibt_active_spec,
      ``inline_hook_core.ThreadStatus.ibt_line_closed,``Flow.Runtime.ibt_read_error,
      ``Flow.Runtime.ibt_before_overwrite,
      ``inline_hook_core.parse_line_spec,``inline_hook_core.push_line_spec,
      ``inline_hook_core.read_disp_spec,``inline_hook_core.decode_meta_length,
      ``inline_hook_core.StackArgs.is_x86_grp_spec,``inline_hook_core.StackArgs.is_x86_vec_spec,
      ``inline_hook_core.StackArgs.is_x86_noop_spec,``inline_hook_core.StackArgs.is_x86_byte_op_spec,
      ``inline_hook_core.StackArgs.is_arm_reg_alu_spec,
      ``inline_hook_core.Live.finish_spec, ``Retention.release_spec,
      ``inline_hook_core.plain_spec, ``inline_hook_core.extended_spec, ``inline_hook_core.branch_class_spec,
      ``inline_hook_core.smaller_spec, ``inline_hook_core.larger_spec, ``inline_hook_core.prefixes_limit,
      ``inline_hook_core.prefixes_lock, ``inline_hook_core.operands_map, ``inline_hook_core.emit_resume,
      ``inline_hook_core.arm_literal_overlap, ``inline_hook_core.select_modes,
      ``inline_hook_core.cache_stride, ``inline_hook_core.mapping_exact, ``inline_hook_core.map_private,
      ``inline_hook_core.mach_copy, ``inline_hook_core.slot_action_spec,
      ``inline_hook_core.exchange_result_spec, ``inline_hook_core.published_spec,
      ``inline_hook_core.reclaim_disabled, ``inline_hook_core.permitted_spec,
      ``inline_hook_core.fast_gpr_indices, ``inline_hook_core.signal_architecture,
      ``inline_hook_core.validated_entry, ``inline_hook_core.intel_tail_offset, ``inline_hook_core.arm_tail_branch,
      ``inline_hook_core.readByte, ``inline_hook_core.layout_bounds, ``inline_hook_core.emit_window,
      ``inline_hook_core.relocation_output, ``inline_hook_core.StackArgs.read_u32_spec,
      ``inline_hook_core.StackArgs.x86_access_width_spec, ``inline_hook_core.StackArgs.x86_sib_spec,
      ``inline_hook_core.StackArgs.x86_is_trap_spec, ``inline_hook_core.StackArgs.x86_min_off_spec,
      ``inline_hook_core.StackArgs.arm_single_info_spec, ``inline_hook_core.StackArgs.reject_stack_interval,
      ``inline_hook_core.StackArgs.reject_sp_in_sib_index,
      ``inline_hook_core.StackArgs.reject_saved_fp_leak, ``inline_hook_core.StackArgs.reject_sp_escape_mov,
      ``inline_hook_core.StackArgs.reject_x86_stack_imul_fp, ``inline_hook_core.StackArgs.reject_arm_prfm,
      ``inline_hook_core.StackArgs.reject_arm_str_reg_x29,
      ``inline_hook_core.StackArgs.arm_prfm_lit_preserves, ``inline_hook_core.StackArgs.reject_arm_multi,
      ``inline_hook_core.StackArgs.step_x86_rejects_evex_disp8,
      ``inline_hook_core.StackArgs.step_x86_rejects_c7_non_cmpxchg, ``inline_hook_core.OS.protect_fields,
      ``inline_hook_core.emitted_block, ``inline_hook_core.StackArgs.arm_wb_sound,
      ``inline_hook_core.StackArgs.arm_pair_op_sound, ``inline_hook_core.StackArgs.arm_single_op_sound,
      ``inline_hook_core.StackArgs.step_one_sound, ``inline_hook_core.StackArgs.register_only_loop_sound,
      ``inline_hook_core.StackArgs.range_ok_sound,``inline_hook_core.StackArgs.mem_access_sound,
      ``inline_hook_core.StackArgs.step_x86_sound,``inline_hook_core.StackArgs.step_arm_sound,
      ``inline_hook_core.StackArgs.push_target_sound,``inline_hook_core.StackArgs.register_only_sound,
      ``inline_hook_core.Sync.encode_owner_spec,``inline_hook_core.Sync.encode_mutex_spec,``inline_hook_core.Sync.needs_wake_spec,
      ``inline_hook_core.Sync.darwin_wait_micros_bounds,``inline_hook_core.Sync.mutex_step_result,``inline_hook_core.Sync.mutex_step_safety,
      ``inline_hook_core.Sync.mutex_step_bounded,``inline_hook_core.Sync.gate_acquire_spec,
      ``inline_hook_core.Sync.gate_release_spec,``inline_hook_core.Sync.event_should_wait_spec,
      ``inline_hook_core.Sync.poll_should_continue_spec,
      ``Retention.pop_mode_spec,``Retention.pop_destination_spec,
      ``inline_hook_core.Live.partial_drain_preserves_pending,``inline_hook_core.Live.parse_stat_starttime_spec,
      ``inline_hook_core.Live.stat_field_spec,``inline_hook_core.Live.stat_unterminated,
      ``Flow.Runtime.recover_before_single_thread_commit,
      ``Flow.Runtime.event_bound_before_wait,``Flow.Runtime.event_wait_before_yield,
      ``Flow.Runtime.hook_toggle_arguments,
      ``Flow.Runtime.restore_arguments,
      ``Flow.Runtime.publication_sites,
      ``Flow.Runtime.validate_before_protect,
      ``Flow.Runtime.protect_before_atomic,
      ``Flow.Runtime.protect_before_atomic32,
      ``Flow.Runtime.protect_before_atomic16,
      ``Flow.Runtime.protect_before_copy,
      ``Flow.Runtime.flush_before_rx,
      ``Flow.Runtime.validate_before_protect_2,
      ``Flow.Runtime.protect_before_atomic_2,
      ``Flow.Runtime.protect_before_atomic32_2,
      ``Flow.Runtime.protect_before_atomic16_2,
      ``Flow.Runtime.protect_before_copy_2,
      ``Flow.Runtime.flush_before_rx_2,
      ``Flow.Runtime.mutex_step_before_claim_cas,
      ``Flow.Runtime.mutex_step_before_poison_cas,
      ``Flow.Runtime.mutex_step_before_waiters_cas,
      ``Flow.Runtime.mutex_step_before_yield,
      ``Flow.Runtime.mutex_step_before_futex,
      ``Flow.Runtime.mutex_step_before_futex_err_yield,
      ``Flow.Runtime.gate_acquire_before_cas,
      ``Flow.Runtime.gate_release_before_store,
      ``Flow.Runtime.needs_wake_before_futex_wake,
      ``Flow.Runtime.poll_bound_before_yield,
      ``Flow.Runtime.read_before_feed, ``Flow.Runtime.push_before_visit,
      ``Flow.Runtime.validate_before_return,
      ``Flow.Runtime.validate_before_linux_apply,
      ``Flow.Runtime.validate_before_darwin_apply,
      ``Flow.Runtime.validate_before_darwin_retry,
      ``Flow.Runtime.validate_before_darwin_rollback,
      ``Flow.Runtime.mach_query_before_rollback,
      ``Flow.Runtime.stat_read_before_slice,
      ``Flow.Runtime.writer_store_before_park,
      ``Flow.Runtime.park_before_commit,
      ``Flow.Runtime.parked_check_before_commit,
      ``Flow.Runtime.parked_recheck_before_return,
      ``Flow.Runtime.release_before_writer_clear,
      ``Flow.Runtime.writer_clear_before_unlock,
      ``Flow.Runtime.cleanup_before_unlock,
      ``inline_hook_core.Live.retry_spec,
      ``inline_hook_core.Live.publication_spec,
      ``inline_hook_core.clock_ns_spec,
      ``inline_hook_core.owner_pid_spec,
      ``inline_hook_core.sign_sp_spec,
      ``inline_hook_core.return_mode_spec,
      ``inline_hook_core.original_spec,
      ``inline_hook_core.saved_pc_spec,
      ``inline_hook_core.carrier_address_spec,
      ``inline_hook_core.stub_spec,
      ``inline_hook_core.resolve_spec,
      ``inline_hook_core.Sync.lock_bound,
      ``inline_hook_core.Sync.lock_poisoned,
      ``inline_hook_core.Sync.lock_reentry,
      ``inline_hook_core.Sync.lock_data,
      ``inline_hook_core.Sync.unlock_data,
      ``inline_hook_core.Sync.finish_data,
      ``inline_hook_core.Sync.gate_data,
      ``inline_hook_core.Sync.gate_bound,
      ``inline_hook_core.Sync.event_signal,
      ``inline_hook_core.Sync.event_data,
      ``inline_hook_core.Sync.event_bound,
      ``inline_hook_core.Sync.poll_data,
      ``inline_hook_core.Sync.poll_bound,
      ``inline_hook_core.Sync.decrement_data,
      ``inline_hook_core.Sync.decrement_bound,
      ``inline_hook_core.Sync.depth_zero,
      ``inline_hook_core.Sync.gate_busy,
      ``inline_hook_core.Sync.first_wait,
      ``inline_hook_core.Sync.poll_clock,
      ``inline_hook_core.OsOps.stat_bound,
      ``inline_hook_core.OsOps.aux_bound,
      ``inline_hook_core.OsOps.line_bound,
      ``inline_hook_core.OsOps.feed_bound,
      ``inline_hook_core.OsOps.walk_bound,
      ``inline_hook_core.OsOps.candidate_bound,
      ``inline_hook_core.OsOps.bti_bound,
      ``inline_hook_core.OsOps.last_token,
      ``inline_hook_core.OsOps.newline_data,
      ``inline_hook_core.OsOps.read_data,
      ``inline_hook_core.OsOps.aux_data,
      ``inline_hook_core.OsOps.page_admission,
      ``inline_hook_core.OsOps.id_admission,
      ``inline_hook_core.OsOps.monotonic_read,
      ``inline_hook_core.OsOps.wait_status,
      ``inline_hook_core.OsOps.read_admission,
      ``inline_hook_core.OsOps.action_bound,
      ``inline_hook_core.OsOps.action_step,
      ``inline_hook_core.OsOps.allocation_bound,
      ``inline_hook_core.OsOps.allocation_step,
      ``inline_hook_core.OsOps.stat_error,
      ``inline_hook_core.OsOps.stat_empty,
      ``inline_hook_core.OsOps.stat_prefix,
      ``inline_hook_core.OsOps.stat_success,
      ``inline_hook_core.OsOps.aux_match,
      ``inline_hook_core.OsOps.validate_data,
      ``inline_hook_core.OsOps.protect_total,
      ``inline_hook_core.OsOps.walk_step,
      ``inline_hook_core.OsOps.self_overlap,
      ``inline_hook_core.OsOps.linux_data,
      ``inline_hook_core.plan_segments_sound,
      ``inline_hook_core.OsOps.spares_callee_sound,
      ``inline_hook_core.OsOps.spares_callees_sound,
      ``inline_hook_core.OsOps.darwin_data,
      ``inline_hook_core.OsOps.darwin_drops_exec_guards_callees,
      ``Flow.Runtime.callees_before_disjoint,
      ``Flow.Runtime.validate_before_spares_callees,
      ``inline_hook_core.OsOps.restore_plan,
      ``inline_hook_core.OsOps.darwin_rollback,
      ``inline_hook_core.OsOps.darwin_perms,
      ``inline_hook_core.OsOps.perms_data,
      ``inline_hook_core.OsOps.candidates_data,
      ``inline_hook_core.OsOps.darwin_candidates_denied,
      ``inline_hook_core.OsOps.candidate_step,
      ``inline_hook_core.OsOps.threads_data,
      ``inline_hook_core.OsOps.guarded_data,
      ``inline_hook_core.OsOps.darwin_search,
      ``inline_hook_core.OsOps.token_match,
      ``inline_hook_core.OsOps.permission_miss,
      ``Flow.Runtime.admission_order,
      ``Flow.Runtime.drain_order,
      ``Flow.Runtime.route_order,
      ``Flow.Runtime.publication_order, ``Flow.Runtime.route_reserve_leave_guarded,
      ``Flow.Runtime.route_callback_guarded,
      ``inline_hook_core.Live.slot_parked_outside_spec,``inline_hook_core.Live.slot_invite_action_spec,
      ``inline_hook_core.Live.signal_is_blocked_spec,``inline_hook_core.Live.parse_dirent64_spec,
      ``inline_hook_core.Live.parse_uint_spec,``inline_hook_core.Live.format_proc_status_spec,
      ``Flow.only_events,``Flow.OnlyEvents.excludes,
      ``Flow.Runtime.park_only_events,``Flow.Runtime.park_excludes_proc,
      ``Flow.Runtime.path_guarantees, ``Flow.Runtime.exact_events, ``Flow.Runtime.restrict_events,
      ``Flow.Runtime.selects_only, ``Flow.Runtime.Restricted.calls_selecting,
      ``Flow.Runtime.support_only_events, ``Flow.Runtime.support_excludes_os,
      ``Flow.Runtime.pure_only_events, ``Flow.Runtime.pure_excludes_os,
      ``Flow.Runtime.park_exact_events, ``Flow.Runtime.hot_only_events, ``Flow.Runtime.hot_excludes_os,
      ``Flow.Runtime.park_helper_events, ``Flow.Runtime.park_wrapper_events,
      ``Flow.Runtime.raw_only_events, ``Flow.Runtime.park_syscall_closure,
      ``Flow.Runtime.lock_only_events, ``Flow.Runtime.lock_excludes_os,
      ``Flow.Runtime.leave_only_events, ``Flow.Runtime.leave_excludes_os,
      ``Flow.Runtime.toggle_only_events, ``Flow.Runtime.pointer_only_events,
      ``Flow.Runtime.pointer_excludes_os, ``Flow.Runtime.got_only_events,
      ``Flow.Runtime.got_excludes_os, ``Flow.Runtime.heavy_only_events,
      ``Flow.Runtime.linux_only_events, ``Flow.Runtime.quiesce_only_events,
      ``Flow.Runtime.darwin_only_events, ``Flow.Runtime.darwin_symbols, ``Flow.Runtime.linux_dispatch,
      ``Flow.Runtime.assembly_operations, ``Flow.Runtime.linux_syscall_sites,
      ``Flow.Runtime.toggle_gate, ``Flow.Runtime.toggle_no_reclaim,
      ``X86Dispatcher.stack_return_sp_balance,``X86Dispatcher.stack_enter_frame_balance,
      ``X86Dispatcher.stack_fast_return_balance,``X86Dispatcher.stack_int_return_steps,
      ``X86Dispatcher.darwin_frame_round_trip,
      ``AArch64Dispatcher.stack_fast_return_steps,``AArch64Dispatcher.stack_int_return_steps,
      ``AArch64Dispatcher.stack_enter_frame_balance,``AArch64Dispatcher.bridge_frame_balance,
      ``Flow.Runtime.attach_2_slots_before_guard_bind,``Flow.Runtime.toggle_slots_before_guard_bind,
      ``Flow.Runtime.attach_2_change_guarded,``Flow.Runtime.toggle_change_guarded,
      ``Flow.Runtime.sync_mutate_body_guarded,``Flow.Runtime.route_pop_guarded,
      ``Flow.Runtime.attach_2_drops_guard_on_return,``Flow.Runtime.attach_2_drops_guard_on_unwind,
      ``Flow.Runtime.toggle_drops_guard_on_return,``Flow.Runtime.toggle_drops_guard_on_unwind,
      ``Flow.Runtime.sync_mutate_drops_dirty_on_return,``Flow.Runtime.sync_mutate_drops_dirty_on_unwind,
      ``Flow.Runtime.route_drops_lease_on_return,``Flow.Runtime.route_drops_lease_on_unwind,
      ``Flow.Runtime.signal_guard_restores_on_return,``Flow.Runtime.with_proc_closes_fd_on_return] do
    unless seen.contains n do throwError "Missing trace proof dependency {n}"

  -- Reduce the lists and pairs, keeping each body constant intact.
  let covered : NameSet ← Elab.Command.liftTermElabM do
    let mut covered : NameSet := {}
    for n in seen do
      let some info := env.find? n | continue
      unless info.isTheorem && info.type.isAppOf ``Flow.Runtime.ExactEvents do continue
      let mut rows := info.type.appArg!
      repeat
        let row ← Meta.whnf rows
        if row.isAppOf ``List.nil then break
        unless row.isAppOf ``List.cons do throwError "Expected event list in {n}"
        let pair ← Meta.whnf row.getAppArgs[1]!
        unless pair.isAppOf ``Prod.mk do throwError "Expected event pair in {n}"
        let .const bodyName _ := pair.getAppArgs[2]! | throwError "Expected runtime body in {n}"
        covered := covered.insert bodyName
        rows := row.getAppArgs[2]!
    return covered
  let mut total : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `InlineHookCore.Runtime do continue
    for n in data.constNames do
      let some info := env.find? n | continue
      unless info.type.isConstOf ``Flow.Body do continue
      if covered.contains n then total := total + 1
      else
        throwError "Missing event allowlist for {n}"
  logInfo m!"Exact event allowlists cover {total} distinct Runtime bodies."

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut functions : NameSet := {}
  let mut mentioned : NameSet := {}
  let mut localDecls : NameSet := {}
  let mut theorems : Nat := 0
  let mut cfgTheorems : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`InlineHookCore).isPrefixOf mod do continue
    for n in data.constNames do
      let some info := env.find? n | throwError "missing {n}"
      count := count + 1
      localDecls := localDecls.insert n
      for a in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{n} depends on {a}"
      if mod == `InlineHookCore.Extraction.Funs then
        if let .defnInfo d := info then
          if (`inline_hook_core).isPrefixOf n && d.type.isForall &&
              !n.isInternal && !n.toString.contains "Insts" &&
              !n.toString.contains "_loop" && !n.toString.contains ".match_" then
            functions := functions.insert n
      else if info.isTheorem && !n.isInternal && !(← Elab.Command.liftCoreM (Meta.isEqnThm n)) then
        theorems := theorems + 1
        -- Count the CFG statements declared directly in Flow.Runtime.
        -- Imported definitions can also emit nested equation lemmas here.
        if mod == `InlineHookCore.Verification.RuntimeOrder && n.getPrefix == `Flow.Runtime then
          cfgTheorems := cfgTheorems + 1
        for c in info.type.getUsedConstants do mentioned := mentioned.insert c
  -- Count a dependency only if the master theorem reaches it through a
  -- statement or proof body in this library, including extracted callees.
  let mut reachable : NameSet := {}
  let mut todo := #[``universal_non_destruction]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if reachable.contains n || !localDecls.contains n then continue
    reachable := reachable.insert n
    let some info := env.find? n | continue
    todo := todo ++ info.type.getUsedConstants
    if let some body := info.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
  let indirect := functions.toArray.filter fun n => !mentioned.contains n
  let missing := functions.toArray.filter fun n => !reachable.contains n
  logInfo m!"RuntimeOrder contains {cfgTheorems} named CFG theorems."
  logInfo m!"Audited {count} declarations, {theorems} named theorems. Extraction: {functions.size - indirect.size}/{functions.size} named in theorem statements, {functions.size - missing.size}/{functions.size} reachable. Missing: {missing}. No direct reference: {indirect}"
  unless functions.size ≥ 322 && missing.isEmpty && indirect.isEmpty do
    throwError "Extracted function coverage decreased"
