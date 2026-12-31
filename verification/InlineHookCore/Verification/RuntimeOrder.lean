import InlineHookCore.Verification.CallPolicy
import InlineHookCore.Verification.Parsing

namespace Flow.Runtime
set_option maxHeartbeats 4000000

def procEvents : List String :=
  ["verihook::sys::os::with_proc", "verihook::sys::os::read_proc_once",
   "verihook::sys::os::each_line", "verihook::sys::os::sys"]

theorem park_exact_events : ExactEvents parkEvents :=
  exact_events (by decide +kernel)

theorem park_only_events : ∀ p ∈ parkEvents, OnlyEvents p.1 p.2 :=
  fun p hp => (park_exact_events p hp).1

theorem park_excludes_proc : ∀ p ∈ parkEvents, ∀ e ∈ procEvents, Excludes p.1 e := by
  have cert : parkEvents.all (fun p => procEvents.all (fun e => !p.2.contains e)) = true := by
    decide +kernel
  simp only [List.all_eq_true] at cert
  intro p hp e he
  apply (park_only_events p hp).excludes
  simpa using cert p hp e he

-- Each program counter identifies the call site, including cases with
-- multiple atomic stores. Lean checks the separating region against every
-- edge. Back edges and early exits need no unrolling.

-- The same load/store and wait calls serve several distinct purposes.
-- Check the field and wait variants at the corresponding control-flow sites.
theorem quiesce_operands :
    operationAt quiesce_on_park 5 202 "Field::TidState {" = true ∧
    operationAt quiesce_on_park 7 162 "Field::SavedPc {" = true ∧
    operationAt quiesce_on_park 9 162 "Field::TidState {" = true ∧
    operationAt quiesce_invite 12 184 "Field::SavedPc {" = true ∧
    operationAt quiesce_invite 13 203 "Field::StartTime {" = true ∧
    operationAt quiesce_invite 14 203 "Field::TidState {" = true ∧
    operationAt quiesce_invite 24 184 "Field::StartTime {" = true ∧
    operationAt quiesce_invite 38 215 "Field::TidState {" = true ∧
    operationAt quiesce_await_slots 5 245 "Wait::Pc {" = true ∧
    operationAt quiesce_drain_slots 6 203 "Field::TidState {" = true ∧
    operationAt quiesce_drain_slots 8 335 "Field::StartTime {" = true ∧
    operationAt quiesce_drain_slots 9 64 "Wait::Exit {" = true ∧
    operationAt quiesce_settle 22 148 "Wait::Pause {" = true := by
  repeat' first | apply And.intro | decide +kernel

theorem probe_before_signal :
    Requires quiesce_invite 15 "verihook::quiesce::QuiesceOs::signal" "verihook::quiesce::blocked" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

-- Pin publication of the TID after initializing the timestamp.
theorem publish_slot_before_send :
    Guarded quiesce_invite 15 "verihook::quiesce::QuiesceOs::signal" 14 "verihook::quiesce::QuiesceOs::store" "verihook::quiesce::retire" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] [15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 47, 49] (by decide +kernel) path⟩

theorem starttime_before_send :
    Requires quiesce_invite 15 "verihook::quiesce::QuiesceOs::signal" "verihook::quiesce::QuiesceOs::task_starttime" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem send_before_starttime_resample :
    Requires quiesce_invite 19 "verihook::quiesce::QuiesceOs::task_starttime" "verihook::quiesce::QuiesceOs::signal" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

-- Pin the second sample so the pre-send read cannot justify binding the slot.
theorem resample_before_starttime_bind :
    Guarded quiesce_invite 24 "verihook::quiesce::QuiesceOs::store" 19 "verihook::quiesce::QuiesceOs::task_starttime" "verihook::quiesce::retire" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 47, 49] (by decide +kernel) path⟩

theorem acquire_before_recovery :
    Requires quiesce_acquire_round 17 "verihook::quiesce::recover_pending" "verihook::quiesce::QuiesceOs::acquire" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) path⟩

theorem busy_check_before_claim :
    Requires quiesce_recover_if_pending 2 "verihook::quiesce::acquire_round" "verihook::quiesce::QuiesceOs::busy" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem claim_before_cleanup_unlock :
    Requires quiesce_recover_if_pending 5 "verihook::quiesce::QuiesceOs::finish" "verihook::quiesce::acquire_round" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 10, 11, 12, 13] (by decide +kernel) path⟩

theorem recover_before_single_thread_commit :
    Requires atomic_commit_text_2 7 "verihook::sys::atomic::commit_text::call" "verihook::quiesce::recover_if_pending" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] (by decide +kernel) path⟩

-- The Linux text path crosses two trait calls. Each certificate covers
-- one body, alongside the guard and mask checks on the callers.
theorem linux_quiesced_change :
    Requires change 3 "verihook::sys::change" "verihook::sys::pinned" ∧
    Requires change_3 2 "verihook::ops::patch_text_ops" "verihook::sys::bounds" ∧
    Requires atomic_commit_text_2 15 "verihook::quiesce::with_quiesced_threads"
      "verihook::lifecycle::live_quiescent" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _ [0,1,4,5,6,7,8] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0,1,2,18,19,20,21,22] (by decide +kernel) path⟩⟩

theorem save_pc_before_sleep :
    Requires quiesce_on_park 8 "verihook::quiesce::QuiesceOs::wait" "verihook::quiesce::QuiesceOs::store" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14] (by decide +kernel) path⟩

theorem scan_before_snapshot :
    Requires quiesce_park_all 16 "verihook::lifecycle::snapshot" "verihook::quiesce::QuiesceOs::tasks" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) path⟩

theorem snapshot_before_pc_check :
    Requires quiesce_park_all 22 "verihook::quiesce::outside" "verihook::lifecycle::snapshot" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) path⟩

-- Pin both writer stores (PID at 0 and TID at 1) across every retry.
theorem writer_store_before_park :
    Guarded quiesce_settle 7 "verihook::quiesce::park_all" 0 "verihook::quiesce::QuiesceOs::writer_pid" "verihook::quiesce::finish" ∧
    Guarded quiesce_settle 7 "verihook::quiesce::park_all" 1 "verihook::quiesce::QuiesceOs::writer_tid" "verihook::quiesce::finish" := by
  exact ⟨⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 39] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩⟩

theorem park_before_commit :
    Requires quiesce_settle 15 "verihook::quiesce::commit_if_parked" "verihook::quiesce::park_all" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 33, 36, 38, 39] (by decide +kernel) path⟩

-- The first scan precedes the call through Commit. A second scan follows it.
theorem parked_check_before_commit :
    Requires quiesce_commit_if_parked 6 "verihook::quiesce::Commit::commit" "verihook::quiesce::all_still_parked" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem clock_before_commit :
    Requires quiesce_commit_if_parked 6 "verihook::quiesce::Commit::commit" "verihook::quiesce::QuiesceOs::now" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 14, 15, 16] (by decide +kernel) path⟩

theorem parked_recheck_before_return :
    MustReachBefore quiesce_commit_if_parked 6 "verihook::quiesce::all_still_parked" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [6, 7, 16] (by decide +kernel) path atStop

theorem drain_before_retry_pause :
    Requires quiesce_settle 22 "verihook::quiesce::QuiesceOs::poll_wait" "verihook::quiesce::release" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩

theorem check_before_recycle :
    Requires quiesce_drain_slots 11 "verihook::quiesce::retire" "verihook::quiesce::QuiesceOs::poll_wait" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 21] (by decide +kernel) path⟩

theorem release_before_restore :
    Requires quiesce_finish 3 "verihook::quiesce::restore_disposition" "verihook::quiesce::release" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

-- Distinguish the two writer clears from saving the pending count.
theorem release_before_writer_clear :
    Requires quiesce_finish 6 "verihook::quiesce::QuiesceOs::writer_tid" "verihook::quiesce::release" ∧
    Requires quiesce_finish 7 "verihook::quiesce::QuiesceOs::writer_pid" "verihook::quiesce::release" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩⟩

theorem writer_clear_before_unlock :
    Guarded quiesce_finish 15 "verihook::quiesce::QuiesceOs::finish" 6 "verihook::quiesce::QuiesceOs::writer_tid" "verihook::quiesce::release" ∧
    Guarded quiesce_finish 15 "verihook::quiesce::QuiesceOs::finish" 7 "verihook::quiesce::QuiesceOs::writer_pid" "verihook::quiesce::release" := by
  exact ⟨⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 17] [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide +kernel) path⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 17] [8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide +kernel) path⟩⟩

-- Pin both calls so the cleanup decision alone cannot satisfy the escape check.
theorem cleanup_before_unlock :
    Guarded quiesce_finish 15 "verihook::quiesce::QuiesceOs::finish" 13 "verihook::lifecycle::finish" "verihook::quiesce::release" ∧
    Guarded quiesce_finish 15 "verihook::quiesce::QuiesceOs::finish" 14 "verihook::lifecycle::finish" "verihook::quiesce::release" := by
  exact ⟨⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17] [14, 15, 16, 17] (by decide +kernel) path⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17] [15, 16, 17] (by decide +kernel) path⟩⟩

theorem unique_before_parse :
    Requires quiesce_status_field 7 "verihook::maps::parse_uint" "verihook::maps::unique_field" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 12, 13, 14, 15, 16] (by decide +kernel) path⟩

theorem range_before_flags :
    Requires os_ops_guarded_ops 22 "verihook::maps::next_vma" "verihook::os_ops::perms_ops" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28, 30, 31, 32, 33, 34] (by decide +kernel) path⟩

theorem header_before_visit :
    Requires got_find 25 "verihook::elf::plan_segments" "verihook::got::header_address" ∧
    Requires got_find 27 "core::array::from_fn" "verihook::elf::plan_segments" ∧
    Requires got_find 29 "verihook::elf::loaded::find" "verihook::elf::plan_segments" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩⟩

theorem guard_before_callback :
    Requires route 14 "verihook::sys::invoke" "verihook::sys::atomic::enter" ∧
    Requires route 15 "verihook::sys::invoke" "verihook::sys::atomic::enter" ∧
    Requires invoke 2 "Indirect" "verihook::sys::atomic::store_release" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 6, 7] (by decide +kernel) path⟩⟩

theorem validate_before_return :
    Requires ops_protection 7 "Return" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem validate_before_linux_apply :
    Requires os_ops_linux_protect_ops 3 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem validate_before_darwin_apply :
    Requires os_ops_darwin_protect_ops 11 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem validate_before_darwin_retry :
    Requires os_ops_darwin_protect_ops 15 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem validate_before_darwin_rollback :
    Requires os_ops_darwin_protect_ops 27 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem mach_query_before_rollback :
    Requires os_ops_darwin_protect_ops 23 "verihook::abi::revert" "verihook::os_ops::darwin_perms_ops" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 30, 32, 33, 34] (by decide +kernel) path⟩

theorem reserve_before_change :
    Requires ops_attach_ops 11 "verihook::ops::HookOs::change" "verihook::ops::HookOs::reserve" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩

theorem preflight_before_guard :
    Requires ops_patch_text_ops 21 "verihook::ops::TextOs::mask" "verihook::ops::protection" ∧
    Requires ops_patch_text_ops 24 "verihook::ops::TextOs::commit_text" "verihook::ops::protection" ∧
    Requires ops_patch_text_ops 35 "verihook::ops::TextOs::commit_text" "verihook::ops::protection" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩⟩

theorem validate_before_protect :
    Requires atomic_commit_text_3 5 "verihook::sys::os::protect" "verihook::ops::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 49] (by decide +kernel) path⟩

theorem protect_before_atomic :
    Requires atomic_commit_text_3 10 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem protect_before_atomic32 :
    Requires atomic_commit_text_3 14 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem protect_before_atomic16 :
    Requires atomic_commit_text_3 25 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem protect_before_copy :
    Requires atomic_commit_text_3 37 "core::ptr::write_volatile" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem flush_before_rx :
    Requires atomic_commit_text_3 32 "verihook::sys::os::protect" "verihook::sys::os::flush" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem linux_flags_before_address :
    Requires os_syscall 4 "verihook::abi::addr" "verihook::abi::linux_flags" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel) path⟩

theorem validate_before_protect_2 :
    Requires atomic_commit_text_4 8 "verihook::sys::os::protect" "verihook::ops::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem protect_before_atomic_2 :
    Requires atomic_commit_text_4 13 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem protect_before_atomic32_2 :
    Requires atomic_commit_text_4 17 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem protect_before_atomic16_2 :
    Requires atomic_commit_text_4 28 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem protect_before_copy_2 :
    Requires atomic_commit_text_4 40 "core::ptr::write_volatile" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem flush_before_rx_2 :
    Requires atomic_commit_text_4 35 "verihook::sys::os::protect" "verihook::sys::os::flush" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem scan_before_emit :
    Requires x86_relocate 18 "verihook::x86::emit" "verihook::validator::trailing" ∧
    Requires validator_x86 37 "verihook::validator::stream" "verihook::x86::relocate" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    (List.range 21 ++ [50, 52]) (by decide +kernel) path⟩⟩

-- The loop may have no iterations in the CFG. Its byte count comes from
-- patch.publication. Pin the fence and the actual store operands separately.
def HotStore (f : Body) (barrier jump : Nat) : Prop :=
  Requires f jump "core::sync::atomic::store" "core::sync::atomic::fence" ∧
  operationAt f barrier 64 "Ordering::SeqCst" = true ∧
  operationAt f jump 207 "(*site).target" = true ∧
  operationAt f jump 254 "Atomic<u16>" = true ∧
  operationAt f jump 418 "Ordering::SeqCst" = true ∧
  operationAt f jump 565 "read JUMP" = true

theorem hotpatch_store :
    HotStore atomic_commit_text_3 24 25 ∧ HotStore atomic_commit_text_4 27 28 := by
  constructor
  · refine ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
      ((List.range 50).erase 25 |>.erase 26) (by decide +kernel) path⟩, ?_⟩
    decide +kernel
  · refine ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
      ((List.range 57).erase 28 |>.erase 29) (by decide +kernel) path⟩, ?_⟩
    decide +kernel

-- Enumerate every publication site, including the Arm word and hotpatch jump.
-- The disassembly distinguishes the three widths sharing the same store name.
def PublicationSites (f : Body) (qword word jump copy : Nat) : Prop :=
  (f.code.zipIdx.filter (fun (b, _) => b.event == "core::sync::atomic::store" ||
    b.event == "core::ptr::write_volatile")).map Prod.snd = [qword,word,jump,copy] ∧
  operationAt f qword 425 "Atomic<u64>" = true ∧
  operationAt f word 209 "Atomic<u32>" = true ∧
  operationAt f jump 254 "Atomic<u16>" = true

theorem publication_sites :
    PublicationSites atomic_commit_text_3 10 14 25 37 ∧
    PublicationSites atomic_commit_text_4 13 17 28 40 := by
  unfold PublicationSites
  repeat' first | apply And.intro | decide +kernel

-- Check the final argument at each protection call, including both RX restores.
theorem restore_arguments :
    operationAt atomic_commit_text_3 5 1065 "read RX)" = true ∧
    operationAt atomic_commit_text_3 32 224 "read RX)" = true ∧
    operationAt atomic_commit_text_4 8 1065 "read RX)" = true ∧
    operationAt atomic_commit_text_4 35 232 "read RX)" = true ∧
    operationAt protect 0 213 "read READ)" = true ∧
    operationAt prepare_call_once 4 292 "read RW)" = true := by
  repeat' first | apply And.intro | decide +kernel

theorem linux_flags_before_address_2 :
    Requires os_syscall_2 4 "verihook::abi::addr" "verihook::abi::linux_flags" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel) path⟩

theorem header_before_visit_arm :
    Requires got_find_2 25 "verihook::elf::plan_segments" "verihook::got::header_address" ∧
    Requires got_find_2 27 "core::array::from_fn" "verihook::elf::plan_segments" ∧
    Requires got_find_2 29 "verihook::elf::loaded::find" "verihook::elf::plan_segments" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩⟩

theorem callees_before_disjoint :
    Requires os_ops_spares_callees_ops 1 "verihook::os_ops::spares_callee" "verihook::os_ops::DarwinOs::callees" ∧
    Requires os_ops_spares_callees_ops 3 "verihook::os_ops::spares_callee" "verihook::os_ops::DarwinOs::callees" ∧
    Requires os_ops_spares_callees_ops 5 "verihook::os_ops::spares_callee" "verihook::os_ops::DarwinOs::callees" ∧
    Requires os_ops_spares_callee 5 "verihook::abi::page_disjoint" "verihook::os_ops::DarwinOs::region" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _ [0, 11] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _ [0, 11] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _ [0, 11] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _ [0, 11] (by decide +kernel) path⟩⟩

theorem validate_before_spares_callees :
    Requires os_ops_darwin_protect_ops 6 "verihook::os_ops::spares_callees_ops" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 34] (by decide +kernel) path⟩

theorem recovery_before_restore :
    Requires quiesce_recover_pending 22 "verihook::quiesce::restore_disposition" "verihook::quiesce::QuiesceOs::pending" ∧
    MustReachBefore quiesce_recover_pending 15 "verihook::quiesce::drain_slots" "verihook::quiesce::restore_disposition" ∧
    MustReachBefore quiesce_recover_pending 5 "verihook::quiesce::QuiesceOs::save_used" "verihook::quiesce::restore_disposition" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 32] (by decide +kernel) path⟩,
    fun _ _ path atStop => must_reach_before _ _ _ _
    [15, 16, 32] (by decide +kernel) path atStop,
    fun _ _ path atStop => must_reach_before _ _ _ _
    [5] (by decide +kernel) path atStop⟩

theorem pending_before_install_rollback :
    Requires quiesce_install 25 "verihook::quiesce::restore_disposition" "verihook::quiesce::save_pending" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩

theorem install_action_after_probe :
    Requires quiesce_install 9 "verihook::quiesce::QuiesceOs::action" "core::iter::range::next" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 43] (by decide +kernel) path⟩

theorem install_query_before_reinstall :
    Requires quiesce_install 16 "verihook::quiesce::QuiesceOs::action" "verihook::quiesce::QuiesceOs::action" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 39, 41, 42, 43] (by decide +kernel) path⟩

theorem pending_before_install :
    Requires quiesce_install 16 "verihook::quiesce::QuiesceOs::action" "verihook::quiesce::save_pending" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩

theorem open_before_close :
    Requires os_with_proc 5 "verihook::sys::os::sys" "verihook::abi::open_args" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 14, 15, 16] (by decide +kernel) path⟩

theorem open_before_read :
    Requires os_with_proc 4 "verihook::os_ops::read_fd" "verihook::abi::open_args" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 14, 15, 16] (by decide +kernel) path⟩

theorem read_before_feed :
    Requires os_ops_each_line_read_ops 31 "verihook::os_ops::feed" "verihook::os_ops::LinuxOs::read" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 44, 45, 46] (by decide +kernel) path⟩

theorem prefix_before_single_threaded :
    Requires os_ops_single_threaded_ops 4 "verihook::maps::single_threaded" "core::slice::starts_with" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem take_before_release :
    Requires ops_toggle_ops 17 "verihook::ops::HookOs::release" "verihook::ops::HookOs::take" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) path⟩

theorem lifecycle_toggle_before_change :
    Requires ops_toggle_ops 6 "verihook::ops::HookOs::change" "verihook::lifecycle::toggle" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem tid_before_quiesce_acquire :
    Requires quiesce_acquire_round 12 "verihook::quiesce::QuiesceOs::acquire" "verihook::quiesce::QuiesceOs::tid" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) path⟩

theorem futex_probe_before_recovery :
    Requires quiesce_with_quiesced_threads 53 "verihook::quiesce::recover_if_pending"
      "verihook::quiesce::QuiesceOs::futex_ready" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem lock_before_install :
    Requires quiesce_with_quiesced_threads 10 "verihook::quiesce::install" "verihook::quiesce::acquire_round" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem finish_before_fallback :
    Requires quiesce_with_quiesced_threads 34 "core::intrinsics::sub_with_overflow" "verihook::quiesce::finish" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem push_before_visit :
    Requires os_ops_feed 25 "verihook::os_ops::Lines::visit" "verihook::maps::push_line" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) path⟩

theorem admission_order :
    Requires ops_pointer_perms 2 "core::ops::function::FnOnce::call_once" "verihook::got::valid_slot" ∧
    Requires ops_target_ops 4 "core::ops::function::FnOnce::call_once" "verihook::ops::pointer_perms" ∧
    Requires ops_preflight_ops 18 "verihook::ops::protection" "verihook::os_ops::page_size" ∧
    Requires os_ops_alloc_site_pages 13 "verihook::os_ops::AllocOs::map" "verihook::abi::accepted_address" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
      [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide +kernel) path⟩⟩

theorem drain_order :
    Requires ops_drain_ops 8 "verihook::ops::pop_ops" "verihook::ops::PopOs::pending" ∧
    Requires ops_drain_ops 21 "verihook::ops::PopOs::finish" "verihook::return_stack::pop_destination" ∧
    Requires ops_drain_ops 23 "verihook::ops::PopOs::finish" "verihook::ops::pop_ops" ∧
    Requires finish 10 "verihook::sys::atomic::fetch_sub_release" "verihook::sys::atomic::decrement_bounded" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 14] (by decide +kernel) path⟩⟩

theorem route_order :
    Requires route 16 "verihook::ops::route_decision" "verihook::sys::atomic::fetch_add_acq_rel" ∧
    Requires route 16 "verihook::ops::route_decision" "verihook::sys::invoke" ∧
    Requires route 18 "verihook::sys::reserve_leave" "verihook::ops::route_decision" ∧
    Requires route 19 "core::option::is_some" "verihook::sys::reserve_leave" ∧
    Requires route 23 "verihook::sys::atomic::fetch_sub_release" "verihook::ops::route_decision" ∧
    operationAt route 17 187 "_62 = copy reserve; if move _62 -> bb18 else -> bb23;" = true ∧
    operationAt route 20 0 "if move _68 -> bb21 else -> bb22;" = true ∧
    (route.code[21]?).map Block.next = some [27] ∧
    (route.code[22]?).map Block.next = some [23] ∧
    operationAt route 23 113 "move _77, const 1usize" = true := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem lock_before_reserve :
    Requires attach_2 27 "verihook::ops::attach_ops" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) path⟩

theorem lock_before_find :
    Requires toggle 5 "verihook::sys::lookup" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

private abbrev guardDrop := "Drop(verihook::sys::atomic::MutexGuard::DropGlue)"

-- Block 2 moves the Ok payload into slots. Its conditional drop targets the
-- moved-from temporary, so check cleanup from the normal successor (3).
theorem lock_before_set_leave :
    atomicSite slots 0 "verihook::sys::atomic::lock" [1, 2]
      [(54, "_2 = &CONTROL; _1 = &(*_2)"), (142, "(move _1, read CONTROL_TIMEOUT_NS)")] ∧
    atomicSite ih_set_leave 0 "verihook::sys::slots" [1, 29]
      [(132, "_4 = slots() -> bb1 (unwind: bb29);")] ∧
    ih_set_leave.code[1]? = some ⟨"Switch", [2, 24, 28],
      "_5 = @discriminant(_4); switch move _5 -> 0isize: bb2, 1isize: bb24, otherwise: bb28;"⟩ ∧
    ih_set_leave.code[2]? = some ⟨guardDrop, [3, 22],
      "storage_live(guard); guard = move (_4 as variant core::result::Result::Ok)._0; slots = move guard; conditional_drop[impl_Destruct_for_MutexGuard::drop_glue<'90, '91, Registry>[{built_in impl Sized for Registry}]] guard -> bb3 (unwind: bb22);"⟩ ∧
    atomicSite ih_set_leave 24 "Drop(core::result::Result::DropGlue)" [25, 29]
      [(21, "err_7 = copy (_4 as variant core::result::Result::Err)._0; _0 = copy err_7")] ∧
    operationAt ih_set_leave 4 74 "_11 = &mut slots" = true ∧
    atomicSite ih_set_leave 10 "verihook::sys::callback_ptr" [11, 20]
      [(135, "_30 = &(*site).leave")] ∧
    atomicSite ih_set_leave 11 "verihook::sys::atomic::store_release" [12, 20]
      [(132, "move _30, move _31")] ∧
    atomicSite ih_set_leave 12 guardDrop [13, 29] [(252, "slots -> bb13")] ∧
    atomicSite ih_set_leave 19 guardDrop [26, 29] [(116, "slots -> bb26")] ∧
    atomicSite ih_set_leave 20 guardDrop [29, 21] [(116, "slots -> bb29")] ∧
    Requires ih_set_leave 4 "verihook::sys::lookup" "verihook::sys::slots" ∧
    Requires ih_set_leave 6 "verihook::ops::check_leave" "verihook::sys::lookup" ∧
    Requires ih_set_leave 11 "verihook::sys::atomic::store_release" "verihook::ops::check_leave" ∧
    Requires ih_set_leave 11 "verihook::sys::atomic::store_release" "verihook::sys::pinned" ∧
    Guarded ih_set_leave 4 "verihook::sys::lookup" 2 guardDrop guardDrop ∧
    Guarded ih_set_leave 6 "verihook::ops::check_leave" 2 guardDrop guardDrop ∧
    Guarded ih_set_leave 8 "verihook::sys::pinned" 2 guardDrop guardDrop ∧
    Guarded ih_set_leave 11 "verihook::sys::atomic::store_release" 2 guardDrop guardDrop ∧
    MustReachBefore ih_set_leave 3 guardDrop "Return" ∧
    MustReachBefore ih_set_leave 3 guardDrop "UnwindResume" := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
        [0, 1, 2, 13, 21, 24, 25, 26, 27, 28, 29]
        [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 29]
        (by decide +kernel) path⟩
    | exact fun _ _ path stop => must_reach_before _ _ _ _
        [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20]
        (by decide +kernel) path stop

theorem lock_before_pointer_replace :
    Requires ih_pointer_replace 1 "core::result::and_then" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem clear_return_before_release :
    Requires ops_toggle_ops 17 "verihook::ops::HookOs::release" "verihook::ops::HookOs::set_return" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) path⟩

-- Block 6 publishes the address. Only block 25 clears the rollback slot.
theorem clear_return_before_release_attach :
    operationAt ops_attach_ops 25 243 "_76 = copy index; _74 = TraitClause1::set_return<'43>(move _75, move _76, const 0usize)" = true ∧
    Requires ops_attach_ops 25 "verihook::ops::HookOs::set_return" "verihook::ops::HookOs::take" ∧
    Guarded ops_attach_ops 26 "verihook::ops::HookOs::release" 25 "verihook::ops::HookOs::set_return" "verihook::ops::HookOs::reserve" := by
  exact ⟨by decide +kernel,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] [26, 27, 28, 29, 41, 43] (by decide +kernel) path⟩⟩

theorem alloc_before_auto_frame :
    Requires prepare 18 "verihook::ops::frame_window" "verihook::os_ops::alloc_site_pages" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] (by decide +kernel) path⟩

theorem alloc_before_auto_frame_2 :
    Requires prepare_2 19 "verihook::ops::frame_window" "verihook::os_ops::alloc_site_pages" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] (by decide +kernel) path⟩

theorem pid_before_lock_inner :
    Requires atomic_lock 6 "verihook::sys::atomic::lock_inner" "verihook::sys::os::pid" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem tid_before_lock_inner :
    Requires atomic_lock 6 "verihook::sys::atomic::lock_inner" "verihook::sys::os::tid" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 11, 12, 13, 14, 15, 16] (by decide +kernel) path⟩

theorem mutex_step_before_claim_cas :
    Requires sync_lock_ops 14 "verihook::sync::MutexOs::cas_u64" "verihook::sync::mutex_step" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 36, 37] (by decide +kernel) path⟩

theorem mutex_step_before_poison_cas :
    Requires sync_lock_ops 18 "verihook::sync::MutexOs::cas_u64" "verihook::sync::mutex_step" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 36, 37] (by decide +kernel) path⟩

theorem mutex_step_before_waiters_cas :
    Requires sync_lock_ops 22 "verihook::sync::MutexOs::cas_u64" "verihook::sync::mutex_step" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 36, 37] (by decide +kernel) path⟩

theorem mutex_step_before_futex :
    Requires sync_lock_ops 24 "verihook::sync::MutexOs::futex_wait" "verihook::sync::mutex_step" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 36, 37] (by decide +kernel) path⟩

theorem mutex_step_before_yield :
    Requires sync_lock_ops 20 "verihook::sync::MutexOs::yield_now" "verihook::sync::mutex_step" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 36, 37] (by decide +kernel) path⟩

theorem mutex_step_before_futex_err_yield :
    Requires sync_lock_ops 27 "verihook::sync::MutexOs::yield_now" "verihook::sync::mutex_step" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 33, 34, 36, 37] (by decide +kernel) path⟩

theorem dirty_before_mutate :
    Requires atomic_mutate 2 "core::ops::function::FnOnce::call_once" "core::sync::atomic::fetch_or" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem needs_wake_before_futex_wake :
    Requires sync_unlock_ops 3 "verihook::sync::MutexOs::futex_wake" "verihook::sync::needs_wake" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 7] (by decide +kernel) path⟩

theorem gate_acquire_before_cas :
    Requires sync_gate_acquire_ops 8 "verihook::sync::GateOs::cas_u32" "verihook::sync::gate_acquire" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 14, 15, 16] (by decide +kernel) path⟩

theorem gate_release_before_store :
    Requires sync_gate_finish_ops 1 "verihook::sync::GateOs::store" "verihook::sync::gate_release" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem event_bound_before_wait :
    Requires sync_event_wait_ops 14 "verihook::sync::EventOs::wait" "verihook::sync::event_should_wait" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 19, 20] (by decide +kernel) path⟩

theorem event_wait_before_yield :
    Requires atomic_wait 4 "verihook::sys::os::yield_now" "verihook::sys::os::futex_wait" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 7] (by decide +kernel) path⟩

theorem poll_bound_before_yield :
    Requires sync_wait_until_ops 15 "verihook::sync::PollOs::yield_now" "verihook::sync::poll_should_continue" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩

theorem darwin_wait_micros_before_ulock :
    Requires os_futex_wait 1 "verihook::sys::os::__ulock_wait" "verihook::sync::darwin_wait_micros" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem stat_read_before_slice :
    Requires os_ops_read_proc_once_ops 26 "core::slice::get" "verihook::os_ops::LinuxOs::read" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 35, 40, 41, 42] (by decide +kernel) path⟩

-- Bracketed guard-liveness (`Flow.Guarded`), zero-leak release (`Flow.MustReachBefore`),
-- and lifted procfs/slot parser dominance proofs across all 4 targets.

theorem attach_2_slots_before_guard_bind :
    Requires attach_2 21 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) path⟩

theorem toggle_slots_before_guard_bind :
    Requires toggle 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem scan_dirent_before_parse_uint :
    Requires quiesce_entry 30 "verihook::maps::parse_uint" "verihook::maps::parse_dirent64" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 48, 49, 50, 51, 52, 53] (by decide +kernel) path⟩

theorem blocked_formats_path_before_signal_check :
    Requires quiesce_blocked 8 "verihook::maps::signal_is_blocked" "verihook::maps::format_proc_status" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem invite_load_before_slot_action :
    Requires quiesce_invite 39 "verihook::lifecycle::slot_invite_action" "verihook::quiesce::QuiesceOs::load" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 46, 47, 48, 49] (by decide +kernel) path⟩

theorem attach_2_change_guarded :
    Guarded attach_2 27 "verihook::ops::attach_ops" 21 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 32, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40] (by decide +kernel) path⟩

theorem toggle_change_guarded :
    Guarded toggle 13 "verihook::ops::toggle_ops" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 15, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35] [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23] (by decide +kernel) path⟩

theorem sync_mutate_body_guarded :
    Guarded atomic_mutate 2 "core::ops::function::FnOnce::call_once" 0 "core::sync::atomic::fetch_or" "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 4, 5, 8, 10, 11, 12] [1, 2, 3, 6, 7, 9, 10, 11, 12] (by decide +kernel) path⟩

theorem route_pop_guarded :
    Guarded route 11 "verihook::sys::pop" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 25, 29, 30, 32, 33] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33] (by decide +kernel) path⟩

theorem route_reserve_leave_guarded :
    Guarded route 18 "verihook::sys::reserve_leave" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 25, 29, 30, 32, 33] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33] (by decide +kernel) path⟩

theorem route_callback_guarded :
    Guarded route 14 "verihook::sys::invoke" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" ∧
    Guarded route 15 "verihook::sys::invoke" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  exact ⟨⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 25, 29, 30, 32, 33] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 25, 29, 30, 32, 33] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33] (by decide +kernel) path⟩⟩

theorem signal_guard_body_guarded :
    Guarded ops_patch_text_ops 24 "verihook::ops::TextOs::commit_text" 21 "verihook::ops::TextOs::mask" "verihook::ops::TextOs::restore_mask" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [22, 23, 24, 25, 32, 33, 34, 37, 40, 44, 46] (by decide +kernel) path⟩

theorem with_proc_body_guarded :
    Guarded os_with_proc 4 "verihook::os_ops::read_fd" 2 "verihook::sys::os::sys" "verihook::sys::os::sys" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 6, 7, 8, 9, 13, 14, 15, 16] [3, 4, 5, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel) path⟩

theorem attach_2_drops_guard_on_return :
    MustReachBefore attach_2 21 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40] (by decide +kernel) path atStop

theorem attach_2_drops_guard_on_unwind :
    MustReachBefore attach_2 21 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40] (by decide +kernel) path atStop

theorem toggle_drops_guard_on_return :
    MustReachBefore toggle 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23] (by decide +kernel) path atStop

theorem toggle_drops_guard_on_unwind :
    MustReachBefore toggle 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23] (by decide +kernel) path atStop

theorem sync_mutate_drops_dirty_on_return :
    MustReachBefore atomic_mutate 1 "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [1, 2, 3, 6, 7, 9] (by decide +kernel) path atStop

theorem sync_mutate_drops_dirty_on_unwind :
    MustReachBefore atomic_mutate 1 "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" "UnwindResume" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [1, 2, 3, 6, 7, 9] (by decide +kernel) path atStop

theorem route_drops_lease_on_return :
    MustReachBefore route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31] (by decide +kernel) path atStop

theorem route_drops_lease_on_unwind :
    MustReachBefore route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "UnwindResume" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31] (by decide +kernel) path atStop

theorem signal_guard_restores_on_return :
    MustReachBefore ops_patch_text_ops 24 "verihook::ops::TextOs::restore_mask" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [24, 25, 46] (by decide +kernel) path atStop

theorem with_proc_closes_fd_on_return :
    MustReachBefore os_with_proc 4 "verihook::sys::os::sys" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [4, 5, 10, 11, 14, 15, 16] (by decide +kernel) path atStop

theorem mark_dirty_before_change :
    Requires ops_attach_ops 11 "verihook::ops::HookOs::change" "verihook::ops::HookOs::dirty" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩

theorem toggle_mark_dirty_before_change :
    Requires ops_toggle_ops 6 "verihook::ops::HookOs::change" "verihook::ops::HookOs::dirty" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) path⟩

theorem slot_action_order :
    Requires ops_replace_ops 7 "verihook::got::slot_action" "verihook::ops::SlotOs::load" ∧
    Requires ops_replace_ops 11 "verihook::ops::SlotOs::protect" "verihook::got::slot_action" ∧
    Requires ops_replace_ops 16 "verihook::ops::SlotOs::protect" "verihook::got::slot_action" ∧
    Requires ops_replace_ops 24 "verihook::ops::SlotOs::exchange" "verihook::got::slot_action" ∧
    Requires ops_replace_ops 26 "verihook::ops::SlotOs::protect" "verihook::ops::SlotOs::exchange" ∧
    Requires ops_replace_ops 29 "verihook::got::exchange_result" "verihook::ops::SlotOs::exchange" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) path⟩⟩

theorem reserve_before_publish :
    Requires ops_attach_ops 6 "verihook::ops::HookOs::set_return" "verihook::ops::HookOs::reserve" ∧
    Requires ops_attach_ops 11 "verihook::ops::HookOs::change" "verihook::ops::HookOs::set_return" ∧
    Requires ops_attach_ops 26 "verihook::ops::HookOs::release" "verihook::ops::HookOs::take" ∧
    Requires ops_toggle_ops 12 "verihook::ops::HookOs::take" "verihook::ops::HookOs::change" ∧
    Requires ops_toggle_ops 16 "verihook::ops::HookOs::set_return" "verihook::ops::HookOs::take" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) path⟩⟩

theorem quiescence_order :
    Requires quiesce_scan 19 "verihook::quiesce::entries" "verihook::quiesce::QuiesceOs::getdents" ∧
    Requires quiesce_entries 16 "verihook::quiesce::invite" "verihook::quiesce::entry" ∧
    Requires quiesce_with_quiesced_threads 12 "verihook::quiesce::settle" "verihook::quiesce::install" ∧
    Requires quiesce_release 5 "verihook::quiesce::drain_slots" "verihook::quiesce::QuiesceOs::wake" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 29, 30, 32, 33] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩⟩

theorem publication_order :
    Requires ops_patch_text_ops 3 "verihook::patch::publication" "verihook::ops::protection" ∧
    Requires ops_patch_text_ops 24 "verihook::ops::TextOs::commit_text" "verihook::patch::publication" ∧
    Requires ops_patch_text_ops 35 "verihook::ops::TextOs::commit_text" "verihook::patch::publication" ∧
    Requires ops_patch_text_ops 25 "verihook::ops::TextOs::restore_mask" "verihook::ops::TextOs::commit_text" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 42, 43, 44, 45, 46] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 42, 43, 44, 45, 46] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) path⟩⟩

-- Both retries return to the bounded iterator. Only the false IBT branch
-- enables overwriting the landing instruction.
def LandingRetry (f : Body) : Prop :=
  Requires f 15 "core::ops::function::FnMut::call_mut" "verihook::lifecycle::retry" ∧
  Requires f 15 "core::ops::function::FnMut::call_mut" "verihook::patch::has_endbr64" ∧
  Requires f 18 "Goto" "core::ops::function::FnMut::call_mut" ∧
  (f.code[11]?).map Block.operations = some
    "storage_dead(_27); storage_dead(_26); storage_dead(_25); storage_dead(_23); _29 = @discriminant(_22); switch move _29 -> 0isize: bb12, 1isize: bb13, otherwise: bb21;" ∧
  (f.code[12]?).map Block.operations = some
    "(*page).plan.quiescent_live = const true; goto bb19;" ∧
  (f.code[14]?).map Block.operations = some
    "if move _30 -> bb15 else -> bb20;" ∧
  (f.code[15]?).map Block.operations = some
    "storage_dead(_31); storage_dead(_30); storage_live(_32); storage_live(_33); _33 = &mut ibt; storage_live(_34); _34 = (); _32 = TraitClause1::call_mut<'157>(move _33, move _34) -> bb16 (unwind: bb27);" ∧
  (f.code[16]?).map Block.operations = some
    "if move _32 -> bb17 else -> bb18;" ∧
  (f.code[18]?).map Block.operations = some
    "storage_dead(_34); storage_dead(_33); storage_dead(_32); fake_read(_28); (*page).plan.overwrite_landing = const true; goto bb19;" ∧
  (f.code[19]?).map Block.operations = some
    "storage_dead(result); storage_dead(_24); storage_dead(_22); storage_dead(_11); storage_dead(_9); goto bb2;" ∧
  operationAt synthesize 4 497 "const ibt)" = true ∧
  operationAt synthesize_2 4 496 "const ibt)" = true ∧
  operationAt synthesize_3 4 497 "const ibt)" = true ∧
  operationAt synthesize_4 4 496 "const ibt)" = true

theorem ibt_before_overwrite : LandingRetry ops_synthesize_ops := by
  exact ⟨⟨rfl, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide +kernel) path⟩,
    rfl, rfl,
    rfl, rfl,
    rfl, rfl,
    rfl,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

open inline_hook_core Aeneas.Std RustM in
def IbtScan : Prop :=
    (∀ s trunc, (trunc = true ∧
      CoreModels.core.slice.Slice.starts_with CoreModels.core.U8.Insts.CoreCmpPartialEqU8
        s ThreadStatus.features = ok true) ∨ maps.ibt_active s = ok true →
      maps.ibt_line s trunc = ok (.Err abi.EOPNOTSUPP)) ∧
    Requires os_ibt_2 1 "core::result::is_err" "verihook::sys::os::each_line" ∧
    Requires os_ibt_2 2 "Return" "core::result::is_err" ∧
    (∀ e : I32, CoreModels.core.result.Result.is_err (T := Unit) (.Err e) = ok true) ∧
    CoreModels.core.result.Result.is_err (E := I32) (.Ok ()) = ok false

-- The visitor rejects incomplete feature lists. The scan propagates visitor
-- errors through the same Result as read failures.
theorem ibt_read_error : IbtScan := by
  exact ⟨inline_hook_core.ThreadStatus.ibt_line_closed,
    ⟨rfl, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _ [0,1,3] (by decide +kernel) path⟩, fun _ => rfl, rfl⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem support_only_events : ExactEvents supportEvents :=
  exact_events (by decide +kernel)

theorem support_excludes_os : Restricted supportEvents [] hostCalls :=
  restrict_events (fun p hp => (support_only_events p hp).1) (by decide +kernel)

theorem pure_only_events : ExactEvents pureEvents :=
  exact_events (by decide +kernel)

theorem pure_excludes_os : Restricted pureEvents [] ("InlineAsm" :: "Indirect" :: hostCalls) :=
  restrict_events (fun p hp => (pure_only_events p hp).1) (by decide +kernel)

-- Shared atomic helpers are also used by the park handler.
def dispatchEvents := hotEvents ++ atomicEvents

theorem hot_only_events : ExactEvents dispatchEvents :=
  exact_events (by decide +kernel)

theorem hot_excludes_os : Restricted dispatchEvents [] hostCalls :=
  restrict_events (fun p hp => (hot_only_events p hp).1) (by decide +kernel)

def parkLeaves := ["verihook::sys::os::tid", "verihook::sys::os::tgkill",
  "verihook::sys::os::futex_wait", "verihook::sys::os::yield_now"]

def parkCalls := parkLeaves ++ ["verihook::sys::os::writer_alive"]

def parkHelpers := parkAuxEvents ++ atomicEvents
def parkTags := ["Sys::Tid", "Sys::Signal", "Sys::Futex", "Sys::Yield"]

theorem park_helper_events : ExactEvents parkHelpers :=
  exact_events (by decide +kernel)

theorem park_wrapper_events : ExactEvents parkWrapperEvents :=
  exact_events (by decide +kernel)

theorem raw_only_events : ExactEvents rawEvents :=
  exact_events (by decide +kernel)

-- The named OS edges end at sys, then syscall. The latter matches both
-- variants, but only the separate protection wrapper constructs Call::Protect.
def ParkClosure : Prop :=
  Restricted parkEvents parkCalls [] ∧ Restricted parkHelpers parkCalls [] ∧
  Restricted parkWrapperEvents ["verihook::sys::os::sys"] [] ∧
  Restricted rawEvents ["verihook::sys::os::syscall"] [] ∧
  CallsSelecting parkEvents parkTags ∧ CallsSelecting parkHelpers parkTags ∧
  CallsSelecting parkWrapperEvents ["Call::Sys"] ∧ CallsSelecting rawEvents [] ∧
  (os_wait.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_2); storage_live(_3); _3 = &WAKE; _2 = &(*_3); _0 = wait_bounded<'9, verihook::sys::os::writer_alive>[{built_in impl Sized for verihook::sys::os::writer_alive}, {impl FnMut<()> for verihook::sys::os::writer_alive}](move _2, read PARK_SLICE_NS, read PARK_MAX_WAITS, const verihook::sys::os::writer_alive) -> bb1 (unwind: bb2);"

theorem park_syscall_closure : ParkClosure := by
  have handler : Restricted parkEvents parkCalls [] :=
    restrict_events park_only_events (by decide +kernel)
  have helpers : Restricted parkHelpers parkCalls [] :=
    restrict_events (fun p hp => (park_helper_events p hp).1) (by decide +kernel)
  have wrappers : Restricted parkWrapperEvents ["verihook::sys::os::sys"] [] :=
    restrict_events (fun p hp => (park_wrapper_events p hp).1) (by decide +kernel)
  have raw : Restricted rawEvents ["verihook::sys::os::syscall"] [] :=
    restrict_events (fun p hp => (raw_only_events p hp).1) (by decide +kernel)
  have names : constructors.all (fun c => osEvent c.1) = true := by decide +kernel
  have tags : Selects parkCalls parkTags := selects_only (by decide +kernel)
  exact ⟨handler, helpers, wrappers, raw, handler.calls_selecting tags names,
    helpers.calls_selecting tags names,
    wrappers.calls_selecting (selects_only (by decide +kernel)) names,
    raw.calls_selecting (selects_only (by decide +kernel)) names, rfl⟩

def lockCalls := ["verihook::sys::os::pid", "verihook::sys::os::tid", "verihook::sys::os::now",
  "verihook::sys::os::futex_wait", "verihook::sys::os::futex_wake", "verihook::sys::os::yield_now"]

theorem lock_only_events : ExactEvents lockEvents :=
  exact_events (by decide +kernel)

theorem lock_excludes_os : Restricted lockEvents lockCalls [] ∧
    Selects lockCalls ["Sys::Pid", "Sys::Tid", "Sys::Clock", "Sys::Futex", "Sys::Yield"] :=
  ⟨restrict_events (fun p hp => (lock_only_events p hp).1) (by decide +kernel),
   selects_only (by decide +kernel)⟩

theorem leave_only_events : ExactEvents leaveEvents :=
  exact_events (by decide +kernel)

theorem leave_excludes_os :
    Restricted leaveEvents ["verihook::sys::os::check_leave"] ["verihook::sys::change"] ∧
    Selects ["verihook::sys::os::check_leave"] ["Sys::Shadow"] :=
  ⟨restrict_events (fun p hp => (leave_only_events p hp).1) (by decide +kernel),
   selects_only (by decide +kernel)⟩

theorem toggle_only_events : ExactEvents toggleEvents :=
  exact_events (by decide +kernel)

def pointerCalls := ["verihook::sys::os::perms", "verihook::sys::os::page_size",
  "verihook::sys::os::vm", "verihook::sys::os::protect"]

theorem pointer_only_events : ExactEvents pointerEvents :=
  exact_events (by decide +kernel)

theorem pointer_excludes_os : Restricted pointerEvents pointerCalls [] :=
  restrict_events (fun p hp => (pointer_only_events p hp).1) (by decide +kernel)

theorem got_only_events : ExactEvents gotEvents :=
  exact_events (by decide +kernel)

theorem got_excludes_os : Restricted gotEvents [] [] :=
  restrict_events (fun p hp => (got_only_events p hp).1) (by decide +kernel)

theorem heavy_only_events : ExactEvents heavyEvents :=
  exact_events (by decide +kernel)

theorem linux_only_events : ExactEvents linuxEvents :=
  exact_events (by decide +kernel)

theorem quiesce_only_events : ExactEvents quiesceEvents :=
  exact_events (by decide +kernel)

theorem darwin_only_events : ExactEvents darwinEvents :=
  exact_events (by decide +kernel)

theorem darwin_symbols : DarwinSymbolsChecked := by
  unfold DarwinSymbolsChecked
  repeat' first | apply And.intro | decide +kernel

theorem linux_dispatch : LinuxNumbers ∧ RawDispatch os_syscall ∧ RawDispatch os_syscall_2 := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩ <;> unfold RawDispatch <;> decide +kernel

theorem assembly_operations : AssemblyChecked := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Check each constructor against the printed operations as well as the
-- aggregate assignment in the typed input. Separate reductions bound memory.
theorem linux_syscall_sites : LinuxSitesChecked := by
  refine ⟨rfl, ?_⟩
  simp only [linuxSites, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  repeat' first | apply And.intro | decide +kernel

-- A walk into either heavy call passes the dirty mark. Pin its sole incoming
-- edge to the true successor of the comparison against the promoted state.
def ToggleGate : Prop :=
  (ops_toggle_ops_PromotedConst.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_1); _1 = State::Reclaimed {  }; _0 = &_1; return;" ∧
  Requires ops_toggle_ops 6 "verihook::ops::HookOs::change" "verihook::ops::HookOs::dirty" ∧
  Requires ops_toggle_ops 17 "verihook::ops::HookOs::release" "verihook::ops::HookOs::dirty" ∧
  (ops_toggle_ops.code.zipIdx.filter (fun (b, _) => b.event == "verihook::ops::HookOs::dirty" ||
    b.event == "verihook::ops::HookOs::change" || b.event == "verihook::ops::HookOs::release")).map Prod.snd = [5,6,17] ∧
  (ops_toggle_ops.code.zipIdx.filter (fun (b, _) => b.next.contains 5)).map Prod.snd = [4] ∧
  (ops_toggle_ops.code[3]?).map Block.operations = some
    "storage_live(val_16); val_16 = copy (_8 as variant ControlFlow::Continue)._0; next = copy val_16; storage_dead(val_16); fake_read(next); storage_dead(_8); storage_live(_17); storage_live(_18); _18 = &next; storage_live(_19); _60 = read verihook::ops::toggle_ops::{promoted_const}<'13, O>[TraitClause0, TraitClause1]; _19 = &(*_60); _17 = impl_PartialEq_State_for_State::eq<'21, '22>(move _18, move _19) -> bb4 (unwind: bb38);" ∧
  (ops_toggle_ops.code[3]?).map Block.event = some "verihook::lifecycle::eq" ∧
  (ops_toggle_ops.code[4]?).map Block.operations = some "if move _17 -> bb5 else -> bb30;"

theorem toggle_gate : ToggleGate := by
  exact ⟨rfl, toggle_mark_dirty_before_change,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) path⟩, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

open inline_hook_core Aeneas.Std RustM

theorem hook_toggle_arguments :
    Requires detach 1 "verihook::sys::toggle" "core::num::nonzero::get" ∧
    Requires enable 1 "verihook::sys::toggle" "core::num::nonzero::get" ∧
    (detach.code[1]?).map Block.operations = some
      "storage_dead(_7); _5 = cast_with_exposed<*mut SiteData<AtomicWord, Callbacks<unsafe extern \"C\" fn(*mut Context, *mut c_void), *mut c_void>[{built_in impl Sized for unsafe extern \"C\" fn(*mut Context, *mut c_void)}, {built_in impl Sized for *mut c_void}], AtomicRef<()>[{built_in impl Sized for ()}]>[{built_in impl Sized for AtomicWord}, {built_in impl Sized for Callbacks<unsafe extern \"C\" fn(*mut Context, *mut c_void), *mut c_void>[{built_in impl Sized for unsafe extern \"C\" fn(*mut Context, *mut c_void)}, {built_in impl Sized for *mut c_void}]}, {built_in impl Sized for AtomicRef<()>[{built_in impl Sized for ()}]}]>(move _6); storage_dead(_6); storage_live(_8); storage_live(_9); _9 = Event::Disable {  }; _8 = Option::Some { _0: move _9 }; storage_dead(_9); _4 = verihook::sys::toggle(move _5, move _8) -> bb2 (unwind: bb10);" ∧
    (enable.code[1]?).map Block.operations = some
      "storage_dead(_7); _5 = cast_with_exposed<*mut SiteData<AtomicWord, Callbacks<unsafe extern \"C\" fn(*mut Context, *mut c_void), *mut c_void>[{built_in impl Sized for unsafe extern \"C\" fn(*mut Context, *mut c_void)}, {built_in impl Sized for *mut c_void}], AtomicRef<()>[{built_in impl Sized for ()}]>[{built_in impl Sized for AtomicWord}, {built_in impl Sized for Callbacks<unsafe extern \"C\" fn(*mut Context, *mut c_void), *mut c_void>[{built_in impl Sized for unsafe extern \"C\" fn(*mut Context, *mut c_void)}, {built_in impl Sized for *mut c_void}]}, {built_in impl Sized for AtomicRef<()>[{built_in impl Sized for ()}]}]>(move _6); storage_dead(_6); storage_live(_8); storage_live(_9); _9 = Event::Enable {  }; _8 = Option::Some { _0: move _9 }; storage_dead(_9); _4 = verihook::sys::toggle(move _5, move _8) -> bb2 (unwind: bb10);" := by
  exact ⟨⟨rfl, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩, rfl, rfl⟩

def NoReclaim : Prop :=
  (ih_enable.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_2); storage_live(_3); _3 = copy handle; storage_live(_4); storage_live(_5); _5 = Event::Enable {  }; _4 = Option::Some { _0: move _5 }; storage_dead(_5); _2 = verihook::sys::toggle(move _3, move _4) -> bb1 (unwind: bb3);" ∧
  (ih_detach.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_2); storage_live(_3); _3 = copy handle; storage_live(_4); storage_live(_5); _5 = Event::Disable {  }; _4 = Option::Some { _0: move _5 }; storage_dead(_5); _2 = verihook::sys::toggle(move _3, move _4) -> bb1 (unwind: bb3);" ∧
  ∀ v n : Usize, lifecycle.toggle v (.Some .Enable) n ≠ ok (.Ok .Reclaimed) ∧
    lifecycle.toggle v (.Some .Disable) n ≠ ok (.Ok .Reclaimed)

theorem toggle_no_reclaim : NoReclaim := by
  refine ⟨rfl, rfl, ?_⟩
  intro v n
  have h : ∃ r, lifecycle.decode v = ok r := by
    unfold lifecycle.decode
    split <;> exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := h
  rcases r with (s | e)
  · cases s <;> simp [lifecycle.toggle, hr, lifecycle.transition]
  · simp [lifecycle.toggle, hr]

theorem control_orders : ControlOrders := by
  unfold ControlOrders
  repeat' first | apply And.intro | decide +kernel

theorem gate_orders : GateOrders := by
  unfold GateOrders
  repeat' first | apply And.intro | decide +kernel

theorem wake_orders : WakeOrders := by
  unfold WakeOrders
  repeat' first | apply And.intro | decide +kernel

theorem slot_orders : SlotOrders := by
  unfold SlotOrders
  repeat' first | apply And.intro | decide +kernel

end Flow.Runtime
