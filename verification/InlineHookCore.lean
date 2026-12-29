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
        if c == ``safe_step || c == ``boundary_guarantees || c == ``universal_non_destruction ||
            #[`WeakMemory,`Installation,`Retention,`inline_hook_core,`PublicIsa,
              `AArch64Dispatcher,`X86Dispatcher,`AtomicQword,`Flow].any (·.isPrefixOf c) then
          pending := pending.push c
  for n in #[``safe_step,``WeakMemory.trace_to_graph,``WeakMemory.step_pinned,
      ``WeakMemory.switch_visibility,``WeakMemory.covers,``Retention.saved_return,
      ``Installation.maintenance,``Installation.footprint,``Installation.atomic_safe,
      ``AtomicQword.atomic_qword_result,``inline_hook_core.intel_summary,``Installation.shadow_gate,``inline_hook_core.loaded_find,
      ``PublicIsa.Intel.stream,``PublicIsa.Arm.stream,``inline_hook_core.plan_sound,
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
      ``inline_hook_core.StackArgs.range_ok_sound,``inline_hook_core.StackArgs.mem_access_sound,
      ``inline_hook_core.StackArgs.step_x86_sound,``inline_hook_core.StackArgs.step_arm_sound,
      ``inline_hook_core.StackArgs.push_target_sound,``inline_hook_core.StackArgs.register_only_sound,
      ``inline_hook_core.Sync.encode_owner_spec,``inline_hook_core.Sync.encode_mutex_spec,``inline_hook_core.Sync.needs_wake_spec,
      ``inline_hook_core.Sync.darwin_wait_micros_bounds,``inline_hook_core.Sync.mutex_step_total,``inline_hook_core.Sync.mutex_step_safety,
      ``inline_hook_core.Sync.mutex_step_bounded,``inline_hook_core.Sync.gate_acquire_spec,
      ``inline_hook_core.Sync.gate_release_spec,``inline_hook_core.Sync.event_should_wait_spec,
      ``inline_hook_core.Sync.poll_should_continue_spec,
      ``Retention.pop_mode_spec,``Retention.pop_destination_spec,
      ``inline_hook_core.Live.partial_drain_preserves_pending,``inline_hook_core.Live.parse_stat_starttime_spec,
      ``inline_hook_core.Live.stat_field_spec,``inline_hook_core.Live.stat_unterminated,
      ``Flow.Runtime.recover_before_single_thread_commit,
      ``Flow.Runtime.event_bound_before_wait,``Flow.Runtime.event_bound_before_yield,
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
      ``Flow.Runtime.publication_order, ``Flow.Runtime.route_reserve_leave_guarded,
      ``Flow.Runtime.route_callback_guarded,
      ``inline_hook_core.Live.slot_parked_outside_spec,``inline_hook_core.Live.slot_invite_action_spec,
      ``inline_hook_core.Live.signal_is_blocked_spec,``inline_hook_core.Live.parse_dirent64_spec,
      ``inline_hook_core.Live.parse_uint_spec,``inline_hook_core.Live.format_proc_status_spec,
      ``Flow.only_events,``Flow.OnlyEvents.excludes,
      ``Flow.Runtime.park_only_events,``Flow.Runtime.park_excludes_proc,
      ``Flow.Runtime.path_guarantees, ``Flow.Runtime.exact_events, ``Flow.Runtime.restrict_events,
      ``Flow.Runtime.selects_only, ``Flow.Runtime.Restricted.calls_selecting,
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

  -- Count bodies through the tables in reachable ExactEvents statements.
  -- An ordering lemma or a reference in a proof term alone does not count.
  let mut tables := #[]
  for n in seen do
    let some info := env.find? n | continue
    if info.isTheorem && info.type.isAppOf ``Flow.Runtime.ExactEvents then
      tables := tables ++ info.type.getUsedConstants
  let mut covered : NameSet := {}
  while !tables.isEmpty do
    let n := tables.back!
    tables := tables.pop
    if covered.contains n || !(`Flow.Runtime).isPrefixOf n then continue
    covered := covered.insert n
    let some info := env.find? n | continue
    if info.type.isConstOf ``Flow.Body then continue
    if let some v := info.value? then tables := tables ++ v.getUsedConstants
  let mut total : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `InlineHookCore.Runtime do continue
    for n in data.constNames do
      let some info := env.find? n | continue
      unless info.type.isConstOf ``Flow.Body do continue
      if covered.contains n then total := total + 1
      else if n.getString!.startsWith "os_" || n.getString!.startsWith "ih_" then
        throwError "Missing event allowlist for {n}"
  logInfo m!"Exact event allowlists cover {total} distinct Runtime bodies."

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut functions : NameSet := {}
  let mut mentioned : NameSet := {}
  let mut deps : NameMap (Array Name) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`InlineHookCore).isPrefixOf mod do continue
    for n in data.constNames do
      let some info := env.find? n | throwError "missing {n}"
      count := count + 1
      for a in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{n} depends on {a}"
      if mod == `InlineHookCore.Extraction.Funs then
        if let .defnInfo d := info then
          deps := deps.insert n d.value.getUsedConstants
          if (`inline_hook_core).isPrefixOf n && d.type.isForall &&
              !n.isInternal && !n.toString.contains "Insts" &&
              !n.toString.contains "_loop" && !n.toString.contains ".match_" then
            functions := functions.insert n
      else if info.isTheorem then
        for c in info.type.getUsedConstants do mentioned := mentioned.insert c
  let mut reachable := mentioned
  for _ in [:deps.size] do
    let before := reachable.size
    for n in reachable do
      for c in (deps.getD n #[]) do reachable := reachable.insert c
    if before == reachable.size then break
  let indirect := functions.toArray.filter fun n => !mentioned.contains n
  let missing := functions.toArray.filter fun n => !reachable.contains n
  logInfo m!"Audited {count} declarations. Extraction: {functions.size - indirect.size}/{functions.size} named in theorem statements, {functions.size - missing.size}/{functions.size} reachable. Missing: {missing}. No direct reference: {indirect}"
  unless functions.size ≥ 224 && missing.isEmpty && indirect.isEmpty do
    throwError "Extracted function coverage decreased"
