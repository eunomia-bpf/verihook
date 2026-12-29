import InlineHookCore.Verification.CallPolicy
import InlineHookCore.Verification.Parsing

namespace Flow.Runtime
set_option maxHeartbeats 4000000

-- Both Linux targets share these bodies. Indirect is the wait callback.
def parkEvents : List (Body × List String) :=
  let exits := ["Return", "UnwindResume"]
  let branches := "Switch" :: "Goto" :: exits
  [(os_park_trampoline, ["verihook::os::tid", "Assert", "core::ptr::mut_ptr::add",
      "core::ptr::mut_ptr::cast", "core::ptr::mut_ptr::read",
      "verihook::os::quiesce::on_park"] ++ branches),
   (os_quiesce_on_park, ["core::slice::iter", "core::slice::iter::find",
      "verihook::sync::store_release", "verihook::sync::wait_bounded"] ++ branches),
   (os_quiesce_on_park_call_mut, "verihook::sync::load_acquire" :: exits),
   (os_quiesce_on_park_call_once, ["verihook::os::quiesce::on_park::call_mut",
      "Return", "UndefinedBehavior"]),
   (os_quiesce_writer_alive, ["verihook::sync::load_acquire", "verihook::os::tgkill"] ++ branches),
   (sync_wait_bounded, ["core::iter::traits::collect::into_iter", "core::iter::range::next",
      "core::sync::atomic::load", "Indirect", "verihook::engine::sync::event_should_wait",
      "core::sync::atomic::as_ptr", "verihook::os::futex_wait", "verihook::os::yield_now",
      "Drop", "UndefinedBehavior", "UnwindTerminate"] ++ branches)]

def procEvents : List String :=
  ["verihook::os::with_proc", "verihook::os::read_proc_once",
   "verihook::os::each_line", "verihook::os::sys"]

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

theorem probe_before_signal :
    Requires os_quiesce_invite 20 "verihook::os::quiesce::signal" "verihook::os::quiesce::blocked" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

-- The start time and TID use the same store operation. Pin the TID store
-- by its program counter so the earlier timestamp store cannot satisfy it.
theorem publish_slot_before_send :
    Guarded os_quiesce_invite 20 "verihook::os::quiesce::signal" 19 "verihook::sync::store_release" "verihook::os::quiesce::retire" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · exact [20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 54, 56]
  · decide +kernel

theorem starttime_before_send :
    Requires os_quiesce_invite 20 "verihook::os::quiesce::signal" "verihook::os::quiesce::task_starttime" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem send_before_starttime_resample :
    Requires os_quiesce_invite 24 "verihook::os::quiesce::task_starttime" "verihook::os::quiesce::signal" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

-- Pin the second sample so the pre-send read cannot justify binding the slot.
theorem resample_before_starttime_bind :
    Guarded os_quiesce_invite 29 "verihook::sync::store_release" 24 "verihook::os::quiesce::task_starttime" "verihook::os::quiesce::retire" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · exact [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 54, 56]
  · decide +kernel

theorem acquire_before_recovery :
    Requires os_quiesce_acquire_round 17 "verihook::os::quiesce::recover_pending" "verihook::sync::acquire" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]
  · decide +kernel

theorem busy_check_before_claim :
    Requires os_quiesce_recover_if_pending 2 "verihook::os::quiesce::acquire_round" "verihook::sync::is_busy" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem claim_before_cleanup_unlock :
    Requires os_quiesce_recover_if_pending 5 "verihook::sync::finish" "verihook::os::quiesce::acquire_round" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 10, 11, 12, 13]
  · decide +kernel

theorem recover_before_single_thread_commit :
    Requires patch_text_call_once_3 7 "verihook::patch_text::call" "verihook::os::quiesce::recover_if_pending" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  · decide +kernel

theorem save_pc_before_sleep :
    Requires os_quiesce_on_park 4 "verihook::sync::wait_bounded" "verihook::sync::store_release" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 7, 8, 9]
  · decide +kernel

theorem scan_before_snapshot :
    Requires os_quiesce_park_all 19 "verihook::engine::lifecycle::snapshot" "verihook::os::with_proc" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 60, 61, 62, 63, 64, 65, 66]
  · decide +kernel

theorem snapshot_before_pc_check :
    Requires os_quiesce_park_all 26 "core::slice::iter::all" "verihook::engine::lifecycle::snapshot" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66]
  · decide +kernel

-- Pin both writer stores (PID at 0 and TID at 1) across every retry.
theorem writer_store_before_park (pc : Nat) (site : pc = 0 ∨ pc = 1) :
    Guarded os_quiesce_settle 7 "verihook::os::quiesce::park_all" pc
      "verihook::sync::store_release" "verihook::os::quiesce::finish" := by
  rcases site with rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, fun _ path =>
      guarded_by _ _ _ _ ?_ (List.range 38) ?_ path⟩
  · exact [0]
  · decide +kernel
  · exact [0, 1, 37]
  · decide +kernel

theorem park_before_commit :
    Requires os_quiesce_settle 32 "core::result::and_then" "verihook::os::quiesce::park_all" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 31, 35, 36, 37]
  · decide +kernel

-- The success closure delegates to commit_if_parked, whose indirect call is at 7.
theorem parked_check_before_commit :
    Requires os_quiesce_commit_if_parked 7 "Indirect" "verihook::os::quiesce::all_still_parked" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] ?_ path⟩
  decide +kernel

theorem parked_recheck_before_return :
    MustReachBefore os_quiesce_commit_if_parked 7 "verihook::os::quiesce::all_still_parked" "Return" := by
  intro trace endPc path atStop
  exact must_reach_before _ _ _ _ [7, 8, 9, 11, 12, 16, 17, 25] (by decide +kernel) path atStop

theorem drain_before_retry_pause :
    Requires os_quiesce_settle 24 "verihook::sync::wait_until" "verihook::os::quiesce::release" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 31, 32, 33, 34, 35, 36, 37]
  · decide +kernel

theorem check_before_recycle :
    Requires os_quiesce_drain_slots 13 "verihook::os::quiesce::retire" "verihook::sync::wait_until" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19]
  · decide +kernel

theorem release_before_restore :
    Requires os_quiesce_finish 3 "verihook::os::quiesce::restore_disposition" "verihook::os::quiesce::release" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

-- The clears at 6 and 7 are distinct from the pending count store at 11.
theorem release_before_writer_clear (pc : Nat) (site : pc = 6 ∨ pc = 7) :
    Requires os_quiesce_finish pc "verihook::sync::store_release" "verihook::os::quiesce::release" := by
  rcases site with rfl | rfl <;>
    exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem writer_clear_before_unlock (pc : Nat) (site : pc = 6 ∨ pc = 7) :
    Guarded os_quiesce_finish 15 "verihook::sync::finish" pc
      "verihook::sync::store_release" "verihook::os::quiesce::release" := by
  rcases site with rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, fun _ path =>
      guarded_by _ _ _ _ ?_ (List.range 18) ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 17]
  · decide +kernel
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 17]
  · decide +kernel

-- Pin both calls so the cleanup decision alone cannot satisfy the escape check.
theorem cleanup_before_unlock (pc : Nat) (site : pc = 13 ∨ pc = 14) :
    Guarded os_quiesce_finish 15 "verihook::sync::finish" pc
      "verihook::engine::lifecycle::finish" "verihook::os::quiesce::release" := by
  rcases site with rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, fun _ path =>
      guarded_by _ _ _ _ ?_ (List.range 18) ?_ path⟩
  · exact List.range 14 ++ [17]
  · decide +kernel
  · exact List.range 15 ++ [17]
  · decide +kernel

theorem unique_before_parse :
    Requires os_quiesce_status_field 8 "verihook::engine::maps::parse_uint" "verihook::engine::maps::unique_field" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 13, 14, 15, 16, 17]
  · decide +kernel

theorem range_before_flags :
    Requires os_guarded 15 "verihook::engine::maps::next_vma" "verihook::engine::maps::lookup" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 23, 24, 25, 26, 27]
  · decide +kernel

theorem header_before_visit :
    Requires got_find 25 "verihook::got::visit" "verihook::engine::got::header_address" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  · decide +kernel

theorem guard_before_callback :
    Requires route 46 "Indirect" "verihook::sync::enter" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 60]
  · decide +kernel

theorem mach_query_before_rollback :
    Requires os_protect 21 "verihook::engine::abi::revert" "verihook::os::perms" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28, 30, 31]
  · decide +kernel

theorem reserve_before_change :
    Requires attach_2 38 "verihook::change" "verihook::sync::mutate" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem preflight_before_guard :
    Requires patch_text 20 "verihook::with_signal_guard" "verihook::protection" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem validate_before_protect :
    Requires commit_text 7 "verihook::os::protect" "verihook::engine::abi::text_write" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem protect_before_atomic :
    Requires commit_text 12 "verihook::sync::patch_atomics::store_u64_seq_cst" "verihook::os::protect" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]
  · decide +kernel

theorem protect_before_copy :
    Requires commit_text 39 "core::ptr::write_volatile" "verihook::os::protect" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]
  · decide +kernel

theorem flush_before_rx :
    Requires commit_text 34 "verihook::os::protect" "verihook::os::flush" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]
  · decide +kernel

theorem linux_flags_before_address :
    Requires os_syscall 5 "verihook::engine::abi::addr" "verihook::engine::abi::linux_flags" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  · decide +kernel

theorem reserve_before_change_2 :
    Requires attach_3 38 "verihook::change" "verihook::sync::mutate" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem preflight_before_guard_2 :
    Requires patch_text_2 20 "verihook::with_signal_guard" "verihook::protection" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem validate_before_protect_2 :
    Requires commit_text_2 10 "verihook::os::protect" "verihook::engine::abi::text_write" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 57, 58, 59, 60, 61, 62]
  · decide +kernel

theorem protect_before_atomic_2 :
    Requires commit_text_2 15 "verihook::sync::patch_atomics::store_u64_seq_cst" "verihook::os::protect" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
  · decide +kernel

theorem protect_before_copy_2 :
    Requires commit_text_2 42 "core::ptr::write_volatile" "verihook::os::protect" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
  · decide +kernel

theorem flush_before_rx_2 :
    Requires commit_text_2 37 "verihook::os::protect" "verihook::os::flush" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
  · decide +kernel

theorem linux_flags_before_address_2 :
    Requires os_syscall_2 5 "verihook::engine::abi::addr" "verihook::engine::abi::linux_flags" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  · decide +kernel

theorem header_before_visit_arm :
    Requires got_find_2 25 "verihook::got::visit" "verihook::engine::got::header_address" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  · decide +kernel

theorem drain_before_pending_restore :
    Requires os_quiesce_recover_pending 23 "verihook::os::quiesce::restore_disposition" "verihook::os::quiesce::drain_slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 33]
  · decide +kernel

theorem pending_before_install_rollback :
    Requires os_quiesce_install 26 "verihook::os::quiesce::restore_disposition" "verihook::os::quiesce::save_pending" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 37, 38, 39, 40, 41, 42, 43]
  · decide +kernel

theorem install_action_after_probe :
    Requires os_quiesce_install 8 "verihook::os::sigaction" "core::iter::adapters::rev::next" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 43]
  · decide +kernel

theorem install_query_before_reinstall :
    Requires os_quiesce_install 15 "verihook::os::sigaction" "verihook::os::sigaction" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 39, 40, 42, 43]
  · decide +kernel

theorem pending_before_install :
    Requires os_quiesce_install 15 "verihook::os::sigaction" "verihook::os::quiesce::save_pending" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 37, 38, 39, 40, 41, 42, 43]
  · decide +kernel

theorem open_before_close :
    Requires os_with_proc 8 "verihook::os::sys" "verihook::engine::abi::open_args" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 17, 18, 19]
  · decide +kernel

theorem open_before_read :
    Requires os_with_proc 6 "Indirect" "verihook::engine::abi::open_args" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 17, 18, 19]
  · decide +kernel

theorem read_before_push :
    Requires os_each_line_read 47 "verihook::engine::maps::push_line" "Indirect" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 80, 81, 82, 83, 84, 85, 86]
  · decide +kernel

theorem prefix_before_single_threaded :
    Requires os_single_threaded_call_mut 5 "verihook::engine::maps::single_threaded" "core::slice::starts_with" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem take_before_release :
    Requires toggle_2 31 "verihook::release" "verihook::sync::mutate" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · decide +kernel

theorem take_before_release_darwin :
    Requires toggle 31 "verihook::release" "verihook::sync::mutate" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · decide +kernel

theorem lifecycle_toggle_before_change :
    Requires toggle_2 18 "verihook::change" "verihook::engine::lifecycle::toggle" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · decide +kernel

theorem tid_before_quiesce_acquire :
    Requires os_quiesce_acquire_round 12 "verihook::sync::acquire" "verihook::os::tid" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]
  · decide +kernel

theorem lock_before_install :
    Requires os_quiesce_with_quiesced_threads 10 "verihook::os::quiesce::install" "verihook::os::quiesce::acquire_round" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem finish_before_fallback :
    Requires os_quiesce_with_quiesced_threads 31 "core::intrinsics::sub_with_overflow" "verihook::os::quiesce::finish" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
  · decide +kernel

theorem push_before_visit :
    Requires os_each_line_read 53 "Indirect" "verihook::engine::maps::push_line" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86]
  · decide +kernel

theorem lock_before_reserve :
    Requires attach_2 28 "verihook::sync::mutate" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem lock_before_reserve_2 :
    Requires attach_3 28 "verihook::sync::mutate" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem lock_before_find :
    Requires toggle_2 6 "verihook::engine::registry::find" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem lock_before_find_darwin :
    Requires toggle 6 "verihook::engine::registry::find" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem lock_before_set_leave :
    Requires ih_set_leave_call 15 "verihook::sync::store_release" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem lock_before_pointer_replace :
    Requires ih_pointer_replace 1 "core::result::and_then" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem clear_return_before_release :
    Requires toggle_2 31 "verihook::release" "verihook::set_return" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · decide +kernel

theorem clear_return_before_release_attach :
    Requires attach_2 54 "verihook::release" "verihook::set_return" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem alloc_before_auto_frame :
    Requires prepare 37 "verihook::auto_frame" "verihook::alloc_site_pages" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]
  · decide +kernel

theorem alloc_before_auto_frame_2 :
    Requires prepare_2 37 "verihook::auto_frame" "verihook::alloc_site_pages" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]
  · decide +kernel

theorem alloc_before_auto_frame_3 :
    Requires prepare_3 31 "verihook::auto_frame" "verihook::alloc_site_pages" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]
  · decide +kernel

theorem pid_before_lock_inner :
    Requires sync_lock 6 "verihook::sync::lock_inner" "verihook::os::pid" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem tid_before_lock_inner :
    Requires sync_lock 6 "verihook::sync::lock_inner" "verihook::os::tid" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 11, 12, 13, 14, 15, 16]
  · decide +kernel

theorem mutex_step_before_claim_cas :
    Requires sync_lock_inner 17 "core::sync::atomic::compare_exchange" "verihook::engine::sync::mutex_step" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42]
  · decide +kernel

theorem mutex_step_before_poison_cas :
    Requires sync_lock_inner 23 "core::sync::atomic::compare_exchange" "verihook::engine::sync::mutex_step" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42]
  · decide +kernel

theorem mutex_step_before_waiters_cas :
    Requires sync_lock_inner 26 "core::sync::atomic::compare_exchange" "verihook::engine::sync::mutex_step" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42]
  · decide +kernel

theorem mutex_step_before_futex :
    Requires sync_lock_inner 29 "verihook::os::futex_wait" "verihook::engine::sync::mutex_step" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42]
  · decide +kernel

theorem mutex_step_before_yield :
    Requires sync_lock_inner 25 "verihook::os::yield_now" "verihook::engine::sync::mutex_step" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42]
  · decide +kernel

theorem mutex_step_before_futex_err_yield :
    Requires sync_lock_inner 32 "verihook::os::yield_now" "verihook::engine::sync::mutex_step" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 40, 41, 42]
  · decide +kernel

theorem dirty_before_mutate :
    Requires sync_mutate 2 "Indirect" "core::sync::atomic::fetch_or" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem needs_wake_before_futex_wake :
    Requires sync_unlock 4 "verihook::os::futex_wake" "verihook::engine::sync::needs_wake" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 8]
  · decide +kernel

theorem gate_acquire_before_cas :
    Requires sync_acquire 8 "core::sync::atomic::compare_exchange" "verihook::engine::sync::gate_acquire" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 15, 17, 18]
  · decide +kernel

theorem gate_release_before_store :
    Requires sync_finish 1 "core::sync::atomic::store" "verihook::engine::sync::gate_release" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem event_bound_before_wait :
    Requires sync_wait_bounded 15 "verihook::os::futex_wait" "verihook::engine::sync::event_should_wait" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28]
  · decide +kernel

theorem event_bound_before_yield :
    Requires sync_wait_bounded 18 "verihook::os::yield_now" "verihook::engine::sync::event_should_wait" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28]
  · decide +kernel

theorem poll_bound_before_yield :
    Requires sync_wait_until 15 "verihook::os::yield_now" "verihook::engine::sync::poll_should_continue" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
  · decide +kernel

theorem darwin_wait_micros_before_ulock :
    Requires os_futex_wait 1 "verihook::os::__ulock_wait" "verihook::engine::sync::darwin_wait_micros" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem stat_read_before_slice :
    Requires os_read_proc_once_call_once 25 "core::slice::raw::from_raw_parts" "verihook::os::sys" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40, 41, 42, 43, 44]
  · decide +kernel

-- Bracketed guard-liveness (`Flow.Guarded`), zero-leak release (`Flow.MustReachBefore`),
-- and lifted procfs/slot parser dominance proofs across all 4 targets.

theorem attach_2_slots_before_guard_bind :
    Requires attach_2 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem attach_3_slots_before_guard_bind :
    Requires attach_3 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem toggle_slots_before_guard_bind :
    Requires toggle 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem toggle_2_slots_before_guard_bind :
    Requires toggle_2 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::slots" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem scan_dirent_before_parse_uint :
    Requires os_quiesce_scan 34 "verihook::engine::maps::parse_uint" "verihook::engine::maps::parse_dirent64" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel


theorem blocked_formats_path_before_signal_check :
    Requires os_quiesce_blocked 12 "verihook::engine::maps::signal_is_blocked" "verihook::engine::maps::format_proc_status" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0]
  · decide +kernel

theorem invite_load_before_slot_action :
    Requires os_quiesce_invite 47 "verihook::engine::lifecycle::slot_invite_action" "verihook::sync::load_acquire" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 54, 55, 56]
  · decide +kernel

theorem attach_2_change_guarded :
    Guarded attach_2 38 "verihook::change" 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · exact [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]
  · decide +kernel

theorem attach_2_mutate_guarded :
    Guarded attach_2 28 "verihook::sync::mutate" 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · exact [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]
  · decide +kernel

theorem attach_2_release_guarded :
    Guarded attach_2 54 "verihook::release" 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · exact [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]
  · decide +kernel

theorem attach_3_change_guarded :
    Guarded attach_3 38 "verihook::change" 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · exact [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]
  · decide +kernel

theorem attach_3_mutate_guarded :
    Guarded attach_3 28 "verihook::sync::mutate" 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · exact [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]
  · decide +kernel

theorem attach_3_release_guarded :
    Guarded attach_3 54 "verihook::release" 18 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · exact [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73]
  · decide +kernel

theorem toggle_change_guarded :
    Guarded toggle 18 "verihook::change" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_mutate_guarded :
    Guarded toggle 24 "verihook::sync::mutate" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_release_guarded :
    Guarded toggle 31 "verihook::release" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_2_change_guarded :
    Guarded toggle_2 18 "verihook::change" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_2_mutate_guarded :
    Guarded toggle_2 24 "verihook::sync::mutate" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_2_release_guarded :
    Guarded toggle_2 31 "verihook::release" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sync::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem sync_mutate_body_guarded :
    Guarded sync_mutate 2 "Indirect" 0 "core::sync::atomic::fetch_or" "Drop(verihook::sync::DirtyGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 4, 5, 8, 10, 11, 12]
  · exact [1, 2, 3, 6, 7, 9, 10, 11, 12]
  · decide +kernel

theorem route_pop_guarded :
    Guarded route 14 "verihook::pop" 2 "verihook::sync::enter" "Drop(verihook::sync::ReentrantLease::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 39, 43, 44, 59, 60]
  · exact [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60]
  · decide +kernel

theorem route_reserve_leave_guarded :
    Guarded route 34 "verihook::reserve_leave" 2 "verihook::sync::enter" "Drop(verihook::sync::ReentrantLease::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 39, 43, 44, 59, 60]
  · exact [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60]
  · decide +kernel

theorem route_callback_guarded :
    Guarded route 46 "Indirect" 2 "verihook::sync::enter" "Drop(verihook::sync::ReentrantLease::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 39, 43, 44, 59, 60]
  · exact [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60]
  · decide +kernel

theorem signal_guard_body_guarded :
    Guarded with_signal_guard 4 "Indirect" 1 "verihook::os::mask_signals" "verihook::os::restore_signals" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  · exact [2, 3, 4, 5, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22]
  · decide +kernel

theorem with_proc_body_guarded :
    Guarded os_with_proc 6 "Indirect" 2 "verihook::os::sys" "verihook::os::sys" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 9, 10, 11, 12, 16, 17, 18, 19]
  · exact [3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19]
  · decide +kernel

theorem attach_2_drops_guard_on_return :
    MustReachBefore attach_2 18 "Drop(verihook::sync::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] (by decide +kernel) path atStop

theorem attach_2_drops_guard_on_unwind :
    MustReachBefore attach_2 18 "Drop(verihook::sync::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] (by decide +kernel) path atStop

theorem attach_3_drops_guard_on_return :
    MustReachBefore attach_3 18 "Drop(verihook::sync::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] (by decide +kernel) path atStop

theorem attach_3_drops_guard_on_unwind :
    MustReachBefore attach_3 18 "Drop(verihook::sync::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] (by decide +kernel) path atStop

theorem toggle_drops_guard_on_return :
    MustReachBefore toggle 4 "Drop(verihook::sync::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem toggle_drops_guard_on_unwind :
    MustReachBefore toggle 4 "Drop(verihook::sync::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem toggle_2_drops_guard_on_return :
    MustReachBefore toggle_2 4 "Drop(verihook::sync::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem toggle_2_drops_guard_on_unwind :
    MustReachBefore toggle_2 4 "Drop(verihook::sync::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem sync_mutate_drops_dirty_on_return :
    MustReachBefore sync_mutate 1 "Drop(verihook::sync::DirtyGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [1, 2, 3, 6, 7, 9] (by decide +kernel) path atStop

theorem sync_mutate_drops_dirty_on_unwind :
    MustReachBefore sync_mutate 1 "Drop(verihook::sync::DirtyGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [1, 2, 3, 6, 7, 9] (by decide +kernel) path atStop

theorem route_drops_lease_on_return :
    MustReachBefore route 3 "Drop(verihook::sync::ReentrantLease::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) path atStop

theorem route_drops_lease_on_unwind :
    MustReachBefore route 3 "Drop(verihook::sync::ReentrantLease::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) path atStop

theorem signal_guard_restores_on_return :
    MustReachBefore with_signal_guard 4 "verihook::os::restore_signals" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 10, 11, 20, 21, 22] (by decide +kernel) path atStop

theorem with_proc_closes_fd_on_return :
    MustReachBefore os_with_proc 4 "verihook::os::sys" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 13, 14, 17, 18, 19] (by decide +kernel) path atStop

theorem mark_dirty_before_change :
    Requires attach_2 38 "verihook::change" "verihook::sync::mark_dirty" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem mark_dirty_before_change_2 :
    Requires attach_3 38 "verihook::change" "verihook::sync::mark_dirty" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]
  · decide +kernel

theorem toggle_mark_dirty_before_change :
    Requires toggle 18 "verihook::change" "verihook::sync::mark_dirty" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · decide +kernel

theorem toggle_2_mark_dirty_before_change :
    Requires toggle_2 18 "verihook::change" "verihook::sync::mark_dirty" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · decide +kernel

-- Both paths select a publication policy after preflight and before masking.
def PublicationOrder (f : Body) : Prop :=
  Requires f 3 "verihook::engine::patch::publication" "verihook::protection" ∧
  Requires f 20 "verihook::with_signal_guard" "verihook::engine::patch::publication"

theorem publication_order : PublicationOrder patch_text ∧ PublicationOrder patch_text_2 := by
  constructor <;> refine ⟨⟨rfl, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _ [0, 1, 2, 3, 26, 27, 28, 29, 30] (by decide +kernel) path⟩⟩

-- Block 12 retries with quiescence. Only block 19 changes the landing policy.
def LandingRetry (f : Body) : Prop :=
  Requires f 16 "verihook::os::ibt" "verihook::engine::lifecycle::retry" ∧
  Requires f 16 "verihook::os::ibt" "verihook::engine::patch::has_endbr64" ∧
  Requires f 19 "verihook::synthesize" "verihook::os::ibt" ∧
  (f.code[11]?).map Block.operations = some
    "storage_dead(_42); storage_dead(_40); _44 = @discriminant(_39); switch move _44 -> 0isize: bb12, 1isize: bb14, otherwise: bb22;" ∧
  (f.code[12]?).map Block.operations = some
    "(*site).plan.quiescent_live = const true; storage_dead(_41); storage_dead(_39); storage_live(_49); _49 = &two-phase-mut (*site); _0 = verihook::synthesize<'45>(move _49) -> bb13 (unwind: bb33);" ∧
  (f.code[15]?).map Block.operations = some
    "if move _45 -> bb16 else -> bb21;" ∧
  (f.code[16]?).map Block.operations = some
    "storage_dead(_46); storage_dead(_45); storage_live(_47); _47 = ibt() -> bb17 (unwind: bb33);" ∧
  (f.code[17]?).map Block.operations = some
    "if move _47 -> bb18 else -> bb19;" ∧
  (f.code[19]?).map Block.operations = some
    "storage_dead(_47); fake_read(_43); (*site).plan.overwrite_landing = const true; storage_live(_48); _48 = &two-phase-mut (*site); _0 = verihook::synthesize<'52>(move _48) -> bb20 (unwind: bb33);"

theorem ibt_before_overwrite : LandingRetry synthesize ∧ LandingRetry synthesize_2 := by
  constructor <;> refine ⟨⟨rfl, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) path⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

open inline_hook_core Aeneas.Std RustM in
def IbtScan : Prop :=
    (∀ s trunc, (trunc = true ∧
      CoreModels.core.slice.Slice.starts_with CoreModels.core.U8.Insts.CoreCmpPartialEqU8
        s ThreadStatus.features = ok true) ∨ maps.ibt_active s = ok true →
      maps.ibt_line s trunc = ok (.Err abi.EOPNOTSUPP)) ∧
    Requires os_ibt_2 1 "core::result::is_err" "verihook::os::each_line" ∧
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

theorem engine_only_events : ExactEvents engineEvents :=
  exact_events (by decide +kernel)

theorem engine_excludes_os : Restricted engineEvents [] ("InlineAsm" :: "Indirect" :: hostCalls) :=
  restrict_events (fun p hp => (engine_only_events p hp).1) (by decide +kernel)

-- Shared atomic helpers are also used by the park handler.
def dispatchEvents := hotEvents ++ atomicEvents

theorem hot_only_events : ExactEvents dispatchEvents :=
  exact_events (by decide +kernel)

theorem hot_excludes_os : Restricted dispatchEvents [] hostCalls :=
  restrict_events (fun p hp => (hot_only_events p hp).1) (by decide +kernel)

def parkLeaves := ["verihook::os::tid", "verihook::os::tgkill",
  "verihook::os::futex_wait", "verihook::os::yield_now"]

def parkCalls := parkLeaves ++ ["verihook::os::quiesce::on_park",
  "verihook::os::quiesce::on_park::call_mut", "verihook::os::quiesce::writer_alive"]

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
  Restricted parkWrapperEvents ["verihook::os::sys"] [] ∧
  Restricted rawEvents ["verihook::os::syscall"] [] ∧
  CallsSelecting parkEvents parkTags ∧ CallsSelecting parkHelpers parkTags ∧
  CallsSelecting parkWrapperEvents ["Call::Sys"] ∧ CallsSelecting rawEvents [] ∧
  (os_quiesce_on_park.code[4]?).map Block.operations = some
    "storage_dead(_15); storage_dead(_14); storage_dead(_13); storage_live(_16); storage_live(_17); storage_live(_18); _18 = &WAKE; _17 = &(*_18); _16 = wait_bounded<'150, writer_alive>[{built_in impl Sized for writer_alive}, {impl FnMut<()> for writer_alive}](move _17, read PARK_SLICE_NS, read PARK_MAX_WAITS, const writer_alive) -> bb5 (unwind: bb9);"

theorem park_syscall_closure : ParkClosure := by
  have handler : Restricted parkEvents parkCalls [] :=
    restrict_events park_only_events (by decide +kernel)
  have helpers : Restricted parkHelpers parkCalls [] :=
    restrict_events (fun p hp => (park_helper_events p hp).1) (by decide +kernel)
  have wrappers : Restricted parkWrapperEvents ["verihook::os::sys"] [] :=
    restrict_events (fun p hp => (park_wrapper_events p hp).1) (by decide +kernel)
  have raw : Restricted rawEvents ["verihook::os::syscall"] [] :=
    restrict_events (fun p hp => (raw_only_events p hp).1) (by decide +kernel)
  have names : constructors.all (fun c => osEvent c.1) = true := by decide +kernel
  have tags : Selects parkCalls parkTags := selects_only (by decide +kernel)
  exact ⟨handler, helpers, wrappers, raw, handler.calls_selecting tags names,
    helpers.calls_selecting tags names,
    wrappers.calls_selecting (selects_only (by decide +kernel)) names,
    raw.calls_selecting (selects_only (by decide +kernel)) names, rfl⟩

def lockCalls := ["verihook::os::pid", "verihook::os::tid", "verihook::os::now",
  "verihook::os::futex_wait", "verihook::os::futex_wake", "verihook::os::yield_now"]

theorem lock_only_events : ExactEvents lockEvents :=
  exact_events (by decide +kernel)

theorem lock_excludes_os : Restricted lockEvents lockCalls [] ∧
    Selects lockCalls ["Sys::Pid", "Sys::Tid", "Sys::Clock", "Sys::Futex", "Sys::Yield"] :=
  ⟨restrict_events (fun p hp => (lock_only_events p hp).1) (by decide +kernel),
   selects_only (by decide +kernel)⟩

theorem leave_only_events : ExactEvents leaveEvents :=
  exact_events (by decide +kernel)

theorem leave_excludes_os :
    Restricted leaveEvents ["verihook::os::check_leave"] ["verihook::change"] ∧
    Selects ["verihook::os::check_leave"] ["Sys::Shadow"] :=
  ⟨restrict_events (fun p hp => (leave_only_events p hp).1) (by decide +kernel),
   selects_only (by decide +kernel)⟩

theorem toggle_only_events : ExactEvents toggleEvents :=
  exact_events (by decide +kernel)

def pointerCalls := ["verihook::os::perms", "verihook::os::page_size",
  "verihook::os::vm", "verihook::os::protect"]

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
def ReclaimGate (f : Body) : Prop :=
  Requires f 18 "verihook::change" "verihook::sync::mark_dirty" ∧
  Requires f 31 "verihook::release" "verihook::sync::mark_dirty" ∧
  (f.code.zipIdx.filter (fun (b, _) => b.event == "verihook::sync::mark_dirty" ||
    b.event == "verihook::change" || b.event == "verihook::release")).map Prod.snd = [17,18,31] ∧
  (f.code.zipIdx.filter (fun (b, _) => b.next.contains 17)).map Prod.snd = [16] ∧
  (f.code[15]?).map Block.operations = some
    "storage_live(val_38); val_38 = copy (_28 as variant ControlFlow::Continue)._0; next = copy val_38; storage_dead(val_38); fake_read(next); storage_dead(_28); storage_live(_39); storage_live(_40); _40 = &next; storage_live(_41); _86 = read verihook::toggle::{promoted_const}; _41 = &(*_86); _39 = impl_PartialEq_State_for_State::eq<'200, '201>(move _40, move _41) -> bb16 (unwind: bb56);" ∧
  (f.code[15]?).map Block.event = some "verihook::engine::lifecycle::eq" ∧
  (f.code[16]?).map Block.operations = some "if move _39 -> bb17 else -> bb44;"

def ToggleGate : Prop :=
  (toggle_PromotedConst.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_1); _1 = State::Reclaimed {  }; _0 = &_1; return;" ∧
  ReclaimGate toggle ∧ ReclaimGate toggle_2

theorem toggle_gate : ToggleGate := by
  refine ⟨rfl, ⟨toggle_mark_dirty_before_change, ?_, ?_, ?_, rfl, rfl, rfl⟩,
    ⟨toggle_2_mark_dirty_before_change, ?_, ?_, ?_, rfl, rfl, rfl⟩⟩
  all_goals first
    | exact ⟨rfl, fun _ path => precedes _ _ _ (List.range 18 ++ (List.range 69).drop 44)
        (by decide +kernel) path⟩
    | decide +kernel

open inline_hook_core Aeneas.Std RustM

def NoReclaim : Prop :=
  (ih_enable.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_2); storage_live(_3); _3 = copy handle; storage_live(_4); storage_live(_5); _5 = Event::Enable {  }; _4 = Option::Some { _0: move _5 }; storage_dead(_5); _2 = verihook::toggle(move _3, move _4) -> bb1 (unwind: bb3);" ∧
  (ih_detach.code[0]?).map Block.operations = some
    "storage_live(_0); storage_live(_2); storage_live(_3); _3 = copy handle; storage_live(_4); storage_live(_5); _5 = Event::Disable {  }; _4 = Option::Some { _0: move _5 }; storage_dead(_5); _2 = verihook::toggle(move _3, move _4) -> bb1 (unwind: bb3);" ∧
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

end Flow.Runtime
