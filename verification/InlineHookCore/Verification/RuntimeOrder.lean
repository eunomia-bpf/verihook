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
    Requires got_find 25 "verihook::sys::got::visit" "verihook::got::header_address" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩

theorem guard_before_callback :
    Requires route 14 "verihook::sys::invoke" "verihook::sys::atomic::enter" ∧
    Requires route 15 "verihook::sys::invoke" "verihook::sys::atomic::enter" ∧
    Requires invoke 2 "Indirect" "verihook::sys::atomic::store_release" := by
  exact ⟨⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 39] (by decide +kernel) path⟩,
    ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 39] (by decide +kernel) path⟩,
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
    Requires atomic_commit_text_3 9 "verihook::sys::os::protect" "verihook::ops::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 57] (by decide +kernel) path⟩

theorem protect_before_atomic :
    Requires atomic_commit_text_3 14 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) path⟩

theorem protect_before_atomic32 :
    Requires atomic_commit_text_3 18 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) path⟩

theorem protect_before_atomic16 :
    Requires atomic_commit_text_3 29 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) path⟩

theorem protect_before_copy :
    Requires atomic_commit_text_3 41 "core::ptr::write_volatile" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) path⟩

theorem flush_before_rx :
    Requires atomic_commit_text_3 36 "verihook::sys::os::protect" "verihook::sys::os::flush" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) path⟩

theorem linux_flags_before_address :
    Requires os_syscall 4 "verihook::abi::addr" "verihook::abi::linux_flags" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel) path⟩

theorem validate_before_protect_2 :
    Requires atomic_commit_text_4 12 "verihook::sys::os::protect" "verihook::ops::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 59, 60, 61, 62, 63, 64] (by decide +kernel) path⟩

theorem protect_before_atomic_2 :
    Requires atomic_commit_text_4 17 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel) path⟩

theorem protect_before_atomic32_2 :
    Requires atomic_commit_text_4 21 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel) path⟩

theorem protect_before_atomic16_2 :
    Requires atomic_commit_text_4 32 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel) path⟩

theorem protect_before_copy_2 :
    Requires atomic_commit_text_4 44 "core::ptr::write_volatile" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel) path⟩

theorem flush_before_rx_2 :
    Requires atomic_commit_text_4 39 "verihook::sys::os::protect" "verihook::sys::os::flush" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel) path⟩

-- Enumerate every publication site, including the Arm word and hotpatch jump.
-- The disassembly distinguishes the three widths sharing the same store name.
def PublicationSites (f : Body) (qword word jump copy : Nat) : Prop :=
  (f.code.zipIdx.filter (fun (b, _) => b.event == "core::sync::atomic::store" ||
    b.event == "core::ptr::write_volatile")).map Prod.snd = [qword,word,jump,copy] ∧
  operationAt f qword 425 "Atomic<u64>" = true ∧
  operationAt f word 209 "Atomic<u32>" = true ∧
  operationAt f jump 254 "Atomic<u16>" = true

theorem publication_sites :
    PublicationSites atomic_commit_text_3 14 18 29 41 ∧
    PublicationSites atomic_commit_text_4 17 21 32 44 := by
  unfold PublicationSites
  repeat' first | apply And.intro | decide +kernel

-- Check the final argument at each protection call, including both RX restores.
theorem restore_arguments :
    operationAt atomic_commit_text_3 9 423 "read RX)" = true ∧
    operationAt atomic_commit_text_3 36 224 "read RX)" = true ∧
    operationAt atomic_commit_text_4 12 423 "read RX)" = true ∧
    operationAt atomic_commit_text_4 39 232 "read RX)" = true ∧
    operationAt protect 0 213 "read READ)" = true ∧
    operationAt prepare_call_once_3 4 292 "read RW)" = true := by
  repeat' first | apply And.intro | decide +kernel

theorem linux_flags_before_address_2 :
    Requires os_syscall_2 4 "verihook::abi::addr" "verihook::abi::linux_flags" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel) path⟩

theorem header_before_visit_arm :
    Requires got_find_2 25 "verihook::sys::got::visit" "verihook::got::header_address" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩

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
    Requires os_with_proc 8 "verihook::sys::os::sys" "verihook::abi::open_args" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 17, 18, 19] (by decide +kernel) path⟩

theorem open_before_read :
    Requires os_with_proc 6 "core::ops::function::FnOnce::call_once" "verihook::abi::open_args" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 17, 18, 19] (by decide +kernel) path⟩

theorem read_before_feed :
    Requires os_ops_each_line_read_ops 33 "verihook::os_ops::feed" "verihook::os_ops::LinuxOs::read" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 43, 45, 46] (by decide +kernel) path⟩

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

theorem lock_before_reserve :
    Requires attach_2 42 "verihook::ops::attach_ops" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 66, 67, 68, 69, 70, 71, 72, 73, 74] (by decide +kernel) path⟩

theorem lock_before_find :
    Requires toggle 5 "verihook::sys::lookup" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem lock_before_set_leave :
    Requires ih_set_leave_call 8 "verihook::ops::set_leave_ops" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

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
    Requires prepare 33 "verihook::sys::auto_frame" "verihook::sys::alloc_site_pages" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] (by decide +kernel) path⟩

theorem alloc_before_auto_frame_2 :
    Requires prepare_2 39 "verihook::sys::auto_frame" "verihook::sys::alloc_site_pages" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] (by decide +kernel) path⟩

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
    Requires attach_2 35 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 66, 67, 68, 69, 70, 71, 72, 73, 74] (by decide +kernel) path⟩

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
    Guarded attach_2 42 "verihook::ops::attach_ops" 35 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 47, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path⟩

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
    [0, 1, 2, 31, 35, 36, 38, 39] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 39] (by decide +kernel) path⟩

theorem route_reserve_leave_guarded :
    Guarded route 24 "verihook::sys::reserve_leave" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 31, 35, 36, 38, 39] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 39] (by decide +kernel) path⟩

theorem route_callback_guarded :
    Guarded route 14 "verihook::sys::invoke" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" ∧
    Guarded route 15 "verihook::sys::invoke" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  exact ⟨⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 31, 35, 36, 38, 39] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 39] (by decide +kernel) path⟩,
    ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 31, 35, 36, 38, 39] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 39] (by decide +kernel) path⟩⟩

theorem signal_guard_body_guarded :
    Guarded ops_patch_text_ops 24 "verihook::ops::TextOs::commit_text" 21 "verihook::ops::TextOs::mask" "verihook::ops::TextOs::restore_mask" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] [22, 23, 24, 25, 32, 33, 34, 37, 40, 44, 46] (by decide +kernel) path⟩

theorem with_proc_body_guarded :
    Guarded os_with_proc 6 "core::ops::function::FnOnce::call_once" 2 "verihook::sys::os::sys" "verihook::sys::os::sys" := by
  exact ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _
    [0, 1, 2, 9, 10, 11, 12, 16, 17, 18, 19] [3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19] (by decide +kernel) path⟩

theorem attach_2_drops_guard_on_return :
    MustReachBefore attach_2 35 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path atStop

theorem attach_2_drops_guard_on_unwind :
    MustReachBefore attach_2 35 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path atStop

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
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37] (by decide +kernel) path atStop

theorem route_drops_lease_on_unwind :
    MustReachBefore route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "UnwindResume" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37] (by decide +kernel) path atStop

theorem signal_guard_restores_on_return :
    MustReachBefore ops_patch_text_ops 24 "verihook::ops::TextOs::restore_mask" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [24, 25, 46] (by decide +kernel) path atStop

theorem with_proc_closes_fd_on_return :
    MustReachBefore os_with_proc 4 "verihook::sys::os::sys" "Return" := by
  exact fun _ _ path atStop => must_reach_before _ _ _ _
    [4, 5, 6, 7, 8, 13, 14, 17, 18, 19] (by decide +kernel) path atStop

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

-- Both retries reach block 20. Only block 19 changes the landing policy.
def LandingRetry (f : Body) : Prop :=
  Requires f 16 "verihook::sys::os::ibt" "verihook::lifecycle::retry" ∧
  Requires f 16 "verihook::sys::os::ibt" "verihook::patch::has_endbr64" ∧
  Requires f 19 "Goto" "verihook::sys::os::ibt" ∧
  (f.code[12]?).map Block.operations = some
    "storage_dead(_40); storage_dead(_38); _42 = @discriminant(_37); switch move _42 -> 0isize: bb13, 1isize: bb14, otherwise: bb23;" ∧
  (f.code[13]?).map Block.operations = some
    "(*site).plan.quiescent_live = const true; goto bb20;" ∧
  (f.code[15]?).map Block.operations = some
    "if move _43 -> bb16 else -> bb22;" ∧
  (f.code[16]?).map Block.operations = some
    "storage_dead(_44); storage_dead(_43); storage_live(_45); _45 = ibt() -> bb17 (unwind: bb33);" ∧
  (f.code[17]?).map Block.operations = some
    "if move _45 -> bb18 else -> bb19;" ∧
  (f.code[19]?).map Block.operations = some
    "storage_dead(_45); fake_read(_41); (*site).plan.overwrite_landing = const true; goto bb20;" ∧
  (f.code[20]?).map Block.operations = some
    "storage_dead(_39); storage_dead(_37); storage_live(_46); _46 = &two-phase-mut (*site); _0 = verihook::sys::synthesize<'54>(move _46) -> bb21 (unwind: bb33);"

theorem ibt_before_overwrite : LandingRetry synthesize ∧ LandingRetry synthesize_2 := by
  constructor <;> refine ⟨⟨rfl, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
