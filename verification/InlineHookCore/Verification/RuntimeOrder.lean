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

theorem probe_before_signal :
    Requires os_quiesce_invite 20 "verihook::sys::os::quiesce::signal" "verihook::sys::os::quiesce::blocked" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

-- The start time and TID use the same store operation. Pin the TID store
-- by its program counter so the earlier timestamp store cannot satisfy it.
theorem publish_slot_before_send :
    Guarded os_quiesce_invite 20 "verihook::sys::os::quiesce::signal" 19 "verihook::sys::atomic::store_release" "verihook::sys::os::quiesce::retire" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · exact [20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 54, 56]
  · decide +kernel

theorem starttime_before_send :
    Requires os_quiesce_invite 20 "verihook::sys::os::quiesce::signal" "verihook::sys::os::quiesce::task_starttime" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

theorem send_before_starttime_resample :
    Requires os_quiesce_invite 24 "verihook::sys::os::quiesce::task_starttime" "verihook::sys::os::quiesce::signal" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path⟩

-- Pin the second sample so the pre-send read cannot justify binding the slot.
theorem resample_before_starttime_bind :
    Guarded os_quiesce_invite 29 "verihook::sys::atomic::store_release" 24 "verihook::sys::os::quiesce::task_starttime" "verihook::sys::os::quiesce::retire" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · exact [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 54, 56]
  · decide +kernel

theorem acquire_before_recovery :
    Requires os_quiesce_acquire_round 17 "verihook::sys::os::quiesce::recover_pending" "verihook::sys::atomic::acquire" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) path⟩

theorem busy_check_before_claim :
    Requires os_quiesce_recover_if_pending 2 "verihook::sys::os::quiesce::acquire_round" "verihook::sys::atomic::is_busy" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem claim_before_cleanup_unlock :
    Requires os_quiesce_recover_if_pending 5 "verihook::sys::atomic::finish" "verihook::sys::os::quiesce::acquire_round" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 10, 11, 12, 13] (by decide +kernel) path⟩

theorem recover_before_single_thread_commit :
    Requires patch_text_call_once_3 7 "verihook::sys::patch_text::call" "verihook::sys::os::quiesce::recover_if_pending" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide +kernel) path⟩

theorem save_pc_before_sleep :
    Requires os_quiesce_on_park 4 "verihook::sys::atomic::wait_bounded" "verihook::sys::atomic::store_release" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 7, 8, 9] (by decide +kernel) path⟩

theorem scan_before_snapshot :
    Requires os_quiesce_park_all 19 "verihook::lifecycle::snapshot" "verihook::sys::os::with_proc" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 60, 61, 62, 63, 64, 65, 66] (by decide +kernel) path⟩

theorem snapshot_before_pc_check :
    Requires os_quiesce_park_all 26 "core::slice::iter::all" "verihook::lifecycle::snapshot" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] (by decide +kernel) path⟩

-- Pin both writer stores (PID at 0 and TID at 1) across every retry.
theorem writer_store_before_park (pc : Nat) (site : pc = 0 ∨ pc = 1) :
    Guarded os_quiesce_settle 7 "verihook::sys::os::quiesce::park_all" pc
      "verihook::sys::atomic::store_release" "verihook::sys::os::quiesce::finish" := by
  rcases site with rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, fun _ path =>
      guarded_by _ _ _ _ ?_ (List.range 38) ?_ path⟩
  · exact [0]
  · decide +kernel
  · exact [0, 1, 37]
  · decide +kernel

theorem park_before_commit :
    Requires os_quiesce_settle 32 "core::result::and_then" "verihook::sys::os::quiesce::park_all" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 31, 35, 36, 37] (by decide +kernel) path⟩

-- The success closure delegates to commit_if_parked, whose indirect call is at 7.
theorem parked_check_before_commit :
    Requires os_quiesce_commit_if_parked 7 "core::ops::function::FnOnce::call_once" "verihook::sys::os::quiesce::all_still_parked" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem parked_recheck_before_return :
    MustReachBefore os_quiesce_commit_if_parked 7 "verihook::sys::os::quiesce::all_still_parked" "Return" := by
  intro trace endPc path atStop
  exact must_reach_before _ _ _ _ [7, 8, 9, 11, 12, 16, 17, 25] (by decide +kernel) path atStop

theorem drain_before_retry_pause :
    Requires os_quiesce_settle 24 "verihook::sys::atomic::wait_until" "verihook::sys::os::quiesce::release" := by
  refine ⟨by decide +kernel, fun _ path => precedes _ _ _ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 31, 32, 33, 34, 35, 36, 37]
  · decide +kernel

theorem check_before_recycle :
    Requires os_quiesce_drain_slots 13 "verihook::sys::os::quiesce::retire" "verihook::sys::atomic::wait_until" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19] (by decide +kernel) path⟩

theorem release_before_restore :
    Requires os_quiesce_finish 3 "verihook::sys::os::quiesce::restore_disposition" "verihook::sys::os::quiesce::release" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

-- The clears at 6 and 7 are distinct from the pending count store at 11.
theorem release_before_writer_clear (pc : Nat) (site : pc = 6 ∨ pc = 7) :
    Requires os_quiesce_finish pc "verihook::sys::atomic::store_release" "verihook::sys::os::quiesce::release" := by
  rcases site with rfl | rfl <;>
    exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem writer_clear_before_unlock (pc : Nat) (site : pc = 6 ∨ pc = 7) :
    Guarded os_quiesce_finish 15 "verihook::sys::atomic::finish" pc
      "verihook::sys::atomic::store_release" "verihook::sys::os::quiesce::release" := by
  rcases site with rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, fun _ path =>
      guarded_by _ _ _ _ ?_ (List.range 18) ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 17]
  · decide +kernel
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 17]
  · decide +kernel

-- Pin both calls so the cleanup decision alone cannot satisfy the escape check.
theorem cleanup_before_unlock (pc : Nat) (site : pc = 13 ∨ pc = 14) :
    Guarded os_quiesce_finish 15 "verihook::sys::atomic::finish" pc
      "verihook::lifecycle::finish" "verihook::sys::os::quiesce::release" := by
  rcases site with rfl | rfl <;>
    refine ⟨by decide +kernel, by decide +kernel, fun _ path =>
      guarded_by _ _ _ _ ?_ (List.range 18) ?_ path⟩
  · exact List.range 14 ++ [17]
  · decide +kernel
  · exact List.range 15 ++ [17]
  · decide +kernel

theorem unique_before_parse :
    Requires os_quiesce_status_field 8 "verihook::maps::parse_uint" "verihook::maps::unique_field" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 13, 14, 15, 16, 17] (by decide +kernel) path⟩

theorem range_before_flags :
    Requires os_ops_guarded_ops 22 "verihook::maps::next_vma" "verihook::os_ops::perms_ops" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28, 30, 31, 32, 33, 34] (by decide +kernel) path⟩

theorem header_before_visit :
    Requires got_find 25 "verihook::sys::got::visit" "verihook::got::header_address" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩

theorem guard_before_callback :
    Requires route 46 "Indirect" "verihook::sys::atomic::enter" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 60] (by decide +kernel) path⟩

theorem validate_before_return :
    Requires protection 7 "Return" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem validate_before_linux_apply :
    Requires os_ops_linux_protect_ops 3 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem validate_before_darwin_apply :
    Requires os_ops_darwin_protect_ops 11 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem validate_before_darwin_retry :
    Requires os_ops_darwin_protect_ops 15 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem validate_before_darwin_rollback :
    Requires os_ops_darwin_protect_ops 27 "verihook::os_ops::Protect::apply" "verihook::os_ops::validate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩

theorem mach_query_before_rollback :
    Requires os_ops_darwin_protect_ops 23 "verihook::abi::revert" "verihook::os_ops::darwin_perms_ops" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 30, 32, 33, 34] (by decide +kernel) path⟩

theorem reserve_before_change :
    Requires attach_2 40 "verihook::sys::change" "verihook::sys::atomic::mutate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem preflight_before_guard :
    Requires patch_text 20 "verihook::sys::with_signal_guard" "verihook::sys::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem validate_before_protect :
    Requires atomic_commit_text 7 "verihook::sys::os::protect" "verihook::sys::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 55] (by decide +kernel) path⟩

theorem protect_before_atomic :
    Requires atomic_commit_text 12 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path⟩

theorem protect_before_atomic32 :
    Requires atomic_commit_text 16 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path⟩

theorem protect_before_atomic16 :
    Requires atomic_commit_text 27 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path⟩

theorem protect_before_copy :
    Requires atomic_commit_text 39 "core::ptr::write_volatile" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path⟩

theorem flush_before_rx :
    Requires atomic_commit_text 34 "verihook::sys::os::protect" "verihook::sys::os::flush" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55] (by decide +kernel) path⟩

theorem linux_flags_before_address :
    Requires os_syscall 5 "verihook::abi::addr" "verihook::abi::linux_flags" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel) path⟩

theorem reserve_before_change_2 :
    Requires attach_3 40 "verihook::sys::change" "verihook::sys::atomic::mutate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem preflight_before_guard_2 :
    Requires patch_text_2 20 "verihook::sys::with_signal_guard" "verihook::sys::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem validate_before_protect_2 :
    Requires atomic_commit_text_2 10 "verihook::sys::os::protect" "verihook::sys::protection" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem protect_before_atomic_2 :
    Requires atomic_commit_text_2 15 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem protect_before_atomic32_2 :
    Requires atomic_commit_text_2 19 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem protect_before_atomic16_2 :
    Requires atomic_commit_text_2 30 "core::sync::atomic::store" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem protect_before_copy_2 :
    Requires atomic_commit_text_2 42 "core::ptr::write_volatile" "verihook::sys::os::protect" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

theorem flush_before_rx_2 :
    Requires atomic_commit_text_2 37 "verihook::sys::os::protect" "verihook::sys::os::flush" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) path⟩

-- Enumerate every publication site, including the Arm word and hotpatch jump.
-- The disassembly distinguishes the three widths sharing the same store name.
def PublicationSites (f : Body) (qword word jump copy : Nat) : Prop :=
  (f.code.zipIdx.filter (fun (b, _) => b.event == "core::sync::atomic::store" ||
    b.event == "core::ptr::write_volatile")).map Prod.snd = [qword,word,jump,copy] ∧
  operationAt f qword 678 "Atomic<u64>" = true ∧
  operationAt f word 468 "Atomic<u32>" = true ∧
  operationAt f jump 468 "Atomic<u16>" = true

theorem publication_sites :
    PublicationSites atomic_commit_text 12 16 27 39 ∧
    PublicationSites atomic_commit_text_2 15 19 30 42 := by
  unfold PublicationSites
  repeat' first | apply And.intro | decide +kernel

-- Check the final argument at each protection call, including both RX restores.
theorem restore_arguments :
    operationAt atomic_commit_text 7 398 "read RX)" = true ∧
    operationAt atomic_commit_text 34 199 "read RX)" = true ∧
    operationAt atomic_commit_text_2 10 398 "read RX)" = true ∧
    operationAt atomic_commit_text_2 37 202 "read RX)" = true ∧
    operationAt replace_call 1 107 "read READ)" = true ∧
    operationAt prepare_call_once_3 3 267 "read RW)" = true := by
  repeat' first | apply And.intro | decide +kernel

theorem linux_flags_before_address_2 :
    Requires os_syscall_2 5 "verihook::abi::addr" "verihook::abi::linux_flags" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel) path⟩

theorem header_before_visit_arm :
    Requires got_find_2 25 "verihook::sys::got::visit" "verihook::got::header_address" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) path⟩

theorem drain_before_pending_restore :
    Requires os_quiesce_recover_pending 23 "verihook::sys::os::quiesce::restore_disposition" "verihook::sys::os::quiesce::drain_slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 33] (by decide +kernel) path⟩

theorem pending_before_install_rollback :
    Requires os_quiesce_install 26 "verihook::sys::os::quiesce::restore_disposition" "verihook::sys::os::quiesce::save_pending" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩

theorem install_action_after_probe :
    Requires os_quiesce_install 8 "verihook::sys::os::sigaction" "core::iter::adapters::rev::next" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 43] (by decide +kernel) path⟩

theorem install_query_before_reinstall :
    Requires os_quiesce_install 15 "verihook::sys::os::sigaction" "verihook::sys::os::sigaction" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 42, 43] (by decide +kernel) path⟩

theorem pending_before_install :
    Requires os_quiesce_install 15 "verihook::sys::os::sigaction" "verihook::sys::os::quiesce::save_pending" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path⟩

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
    Requires toggle_2 31 "verihook::sys::release" "verihook::sys::atomic::mutate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) path⟩

theorem take_before_release_darwin :
    Requires toggle 31 "verihook::sys::release" "verihook::sys::atomic::mutate" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) path⟩

theorem lifecycle_toggle_before_change :
    Requires toggle_2 18 "verihook::sys::change" "verihook::lifecycle::toggle" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) path⟩

theorem tid_before_quiesce_acquire :
    Requires os_quiesce_acquire_round 12 "verihook::sys::atomic::acquire" "verihook::sys::os::tid" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) path⟩

theorem lock_before_install :
    Requires os_quiesce_with_quiesced_threads 10 "verihook::sys::os::quiesce::install" "verihook::sys::os::quiesce::acquire_round" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem finish_before_fallback :
    Requires os_quiesce_with_quiesced_threads 31 "core::intrinsics::sub_with_overflow" "verihook::sys::os::quiesce::finish" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) path⟩

theorem push_before_visit :
    Requires os_ops_feed 25 "verihook::os_ops::Lines::visit" "verihook::maps::push_line" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) path⟩

theorem lock_before_reserve :
    Requires attach_2 30 "verihook::sys::atomic::mutate" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem lock_before_reserve_2 :
    Requires attach_3 30 "verihook::sys::atomic::mutate" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem lock_before_find :
    Requires toggle_2 6 "verihook::registry::find" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem lock_before_find_darwin :
    Requires toggle 6 "verihook::registry::find" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem lock_before_set_leave :
    Requires ih_set_leave_call 15 "verihook::sys::atomic::store_release" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem lock_before_pointer_replace :
    Requires ih_pointer_replace 1 "core::result::and_then" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem clear_return_before_release :
    Requires toggle_2 31 "verihook::sys::release" "verihook::sys::set_return" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) path⟩

theorem clear_return_before_release_attach :
    Requires attach_2 57 "verihook::sys::release" "verihook::sys::set_return" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem alloc_before_auto_frame :
    Requires prepare 37 "verihook::sys::auto_frame" "verihook::sys::alloc_site_pages" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] (by decide +kernel) path⟩

theorem alloc_before_auto_frame_2 :
    Requires prepare_2 31 "verihook::sys::auto_frame" "verihook::sys::alloc_site_pages" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] (by decide +kernel) path⟩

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
    Requires attach_2 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem attach_3_slots_before_guard_bind :
    Requires attach_3 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem toggle_slots_before_guard_bind :
    Requires toggle 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem toggle_2_slots_before_guard_bind :
    Requires toggle_2 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "verihook::sys::slots" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem scan_dirent_before_parse_uint :
    Requires os_quiesce_scan 34 "verihook::maps::parse_uint" "verihook::maps::parse_dirent64" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) path⟩


theorem blocked_formats_path_before_signal_check :
    Requires os_quiesce_blocked 12 "verihook::maps::signal_is_blocked" "verihook::maps::format_proc_status" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0] (by decide +kernel) path⟩

theorem invite_load_before_slot_action :
    Requires os_quiesce_invite 47 "verihook::lifecycle::slot_invite_action" "verihook::sys::atomic::load_acquire" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 54, 55, 56] (by decide +kernel) path⟩

theorem attach_2_change_guarded :
    Guarded attach_2 40 "verihook::sys::change" 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]
  · exact [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel

theorem attach_2_mutate_guarded :
    Guarded attach_2 30 "verihook::sys::atomic::mutate" 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]
  · exact [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel

theorem attach_2_release_guarded :
    Guarded attach_2 57 "verihook::sys::release" 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]
  · exact [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel

theorem attach_3_change_guarded :
    Guarded attach_3 40 "verihook::sys::change" 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]
  · exact [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel

theorem attach_3_mutate_guarded :
    Guarded attach_3 30 "verihook::sys::atomic::mutate" 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]
  · exact [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel

theorem attach_3_release_guarded :
    Guarded attach_3 57 "verihook::sys::release" 20 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94]
  · exact [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
  · decide +kernel

theorem toggle_change_guarded :
    Guarded toggle 18 "verihook::sys::change" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_mutate_guarded :
    Guarded toggle 24 "verihook::sys::atomic::mutate" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_release_guarded :
    Guarded toggle 31 "verihook::sys::release" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_2_change_guarded :
    Guarded toggle_2 18 "verihook::sys::change" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_2_mutate_guarded :
    Guarded toggle_2 24 "verihook::sys::atomic::mutate" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem toggle_2_release_guarded :
    Guarded toggle_2 31 "verihook::sys::release" 4 "Drop(core::ops::control_flow::ControlFlow::DropGlue)" "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 3, 4, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]
  · exact [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56]
  · decide +kernel

theorem sync_mutate_body_guarded :
    Guarded atomic_mutate 2 "core::ops::function::FnOnce::call_once" 0 "core::sync::atomic::fetch_or" "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 4, 5, 8, 10, 11, 12]
  · exact [1, 2, 3, 6, 7, 9, 10, 11, 12]
  · decide +kernel

theorem route_pop_guarded :
    Guarded route 14 "verihook::sys::pop" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 39, 43, 44, 59, 60]
  · exact [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60]
  · decide +kernel

theorem route_reserve_leave_guarded :
    Guarded route 34 "verihook::sys::reserve_leave" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 39, 43, 44, 59, 60]
  · exact [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60]
  · decide +kernel

theorem route_callback_guarded :
    Guarded route 46 "Indirect" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 39, 43, 44, 59, 60]
  · exact [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60]
  · decide +kernel

theorem signal_guard_body_guarded :
    Guarded with_signal_guard 4 "core::ops::function::FnOnce::call_once" 1 "verihook::sys::os::mask_signals" "verihook::sys::os::restore_signals" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  · exact [2, 3, 4, 5, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22]
  · decide +kernel

theorem with_proc_body_guarded :
    Guarded os_with_proc 6 "core::ops::function::FnOnce::call_once" 2 "verihook::sys::os::sys" "verihook::sys::os::sys" := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ path => guarded_by _ _ _ _ ?_ ?_ ?_ path⟩
  · exact [0, 1, 2, 9, 10, 11, 12, 16, 17, 18, 19]
  · exact [3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19]
  · decide +kernel

theorem attach_2_drops_guard_on_return :
    MustReachBefore attach_2 20 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) path atStop

theorem attach_2_drops_guard_on_unwind :
    MustReachBefore attach_2 20 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) path atStop

theorem attach_3_drops_guard_on_return :
    MustReachBefore attach_3 20 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) path atStop

theorem attach_3_drops_guard_on_unwind :
    MustReachBefore attach_3 20 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) path atStop

theorem toggle_drops_guard_on_return :
    MustReachBefore toggle 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem toggle_drops_guard_on_unwind :
    MustReachBefore toggle 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem toggle_2_drops_guard_on_return :
    MustReachBefore toggle_2 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem toggle_2_drops_guard_on_unwind :
    MustReachBefore toggle_2 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) path atStop

theorem sync_mutate_drops_dirty_on_return :
    MustReachBefore atomic_mutate 1 "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [1, 2, 3, 6, 7, 9] (by decide +kernel) path atStop

theorem sync_mutate_drops_dirty_on_unwind :
    MustReachBefore atomic_mutate 1 "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [1, 2, 3, 6, 7, 9] (by decide +kernel) path atStop

theorem route_drops_lease_on_return :
    MustReachBefore route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) path atStop

theorem route_drops_lease_on_unwind :
    MustReachBefore route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "UnwindResume" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) path atStop

theorem signal_guard_restores_on_return :
    MustReachBefore with_signal_guard 4 "verihook::sys::os::restore_signals" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 10, 11, 20, 21, 22] (by decide +kernel) path atStop

theorem with_proc_closes_fd_on_return :
    MustReachBefore os_with_proc 4 "verihook::sys::os::sys" "Return" := by
  intro _ _ path atStop
  exact must_reach_before _ _ _ _ [4, 5, 6, 7, 8, 13, 14, 17, 18, 19] (by decide +kernel) path atStop

theorem mark_dirty_before_change :
    Requires attach_2 40 "verihook::sys::change" "verihook::sys::atomic::mark_dirty" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem mark_dirty_before_change_2 :
    Requires attach_3 40 "verihook::sys::change" "verihook::sys::atomic::mark_dirty" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] (by decide +kernel) path⟩

theorem toggle_mark_dirty_before_change :
    Requires toggle 18 "verihook::sys::change" "verihook::sys::atomic::mark_dirty" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) path⟩

theorem toggle_2_mark_dirty_before_change :
    Requires toggle_2 18 "verihook::sys::change" "verihook::sys::atomic::mark_dirty" := by
  exact ⟨by decide +kernel, fun _ path => precedes _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) path⟩

-- Both paths select a publication policy after preflight and before masking.
def PublicationOrder (f : Body) : Prop :=
  Requires f 3 "verihook::patch::publication" "verihook::sys::protection" ∧
  Requires f 20 "verihook::sys::with_signal_guard" "verihook::patch::publication"

theorem publication_order : PublicationOrder patch_text ∧ PublicationOrder patch_text_2 := by
  constructor <;> refine ⟨⟨rfl, fun _ path => precedes _ _ _ [0] (by decide +kernel) path⟩,
    ⟨rfl, fun _ path => precedes _ _ _ [0, 1, 2, 3, 26, 27, 28, 29, 30] (by decide +kernel) path⟩⟩

-- Block 12 retries with quiescence. Only block 19 changes the landing policy.
def LandingRetry (f : Body) : Prop :=
  Requires f 16 "verihook::sys::os::ibt" "verihook::lifecycle::retry" ∧
  Requires f 16 "verihook::sys::os::ibt" "verihook::patch::has_endbr64" ∧
  Requires f 19 "verihook::sys::synthesize" "verihook::sys::os::ibt" ∧
  (f.code[11]?).map Block.operations = some
    "storage_dead(_42); storage_dead(_40); _44 = @discriminant(_39); switch move _44 -> 0isize: bb12, 1isize: bb14, otherwise: bb22;" ∧
  (f.code[12]?).map Block.operations = some
    "(*site).plan.quiescent_live = const true; storage_dead(_41); storage_dead(_39); storage_live(_49); _49 = &two-phase-mut (*site); _0 = verihook::sys::synthesize<'45>(move _49) -> bb13 (unwind: bb33);" ∧
  (f.code[15]?).map Block.operations = some
    "if move _45 -> bb16 else -> bb21;" ∧
  (f.code[16]?).map Block.operations = some
    "storage_dead(_46); storage_dead(_45); storage_live(_47); _47 = ibt() -> bb17 (unwind: bb33);" ∧
  (f.code[17]?).map Block.operations = some
    "if move _47 -> bb18 else -> bb19;" ∧
  (f.code[19]?).map Block.operations = some
    "storage_dead(_47); fake_read(_43); (*site).plan.overwrite_landing = const true; storage_live(_48); _48 = &two-phase-mut (*site); _0 = verihook::sys::synthesize<'52>(move _48) -> bb20 (unwind: bb33);"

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

def parkCalls := parkLeaves ++ ["verihook::sys::os::quiesce::on_park",
  "verihook::sys::os::quiesce::on_park::call_mut", "verihook::sys::os::quiesce::writer_alive"]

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
  (os_quiesce_on_park.code[4]?).map Block.operations = some
    "storage_dead(_15); storage_dead(_14); storage_dead(_13); storage_live(_16); storage_live(_17); storage_live(_18); _18 = &WAKE; _17 = &(*_18); _16 = wait_bounded<'150, verihook::sys::os::quiesce::writer_alive>[{built_in impl Sized for verihook::sys::os::quiesce::writer_alive}, {impl FnMut<()> for verihook::sys::os::quiesce::writer_alive}](move _17, read PARK_SLICE_NS, read PARK_MAX_WAITS, const verihook::sys::os::quiesce::writer_alive) -> bb5 (unwind: bb9);"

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
def ReclaimGate (f : Body) : Prop :=
  Requires f 18 "verihook::sys::change" "verihook::sys::atomic::mark_dirty" ∧
  Requires f 31 "verihook::sys::release" "verihook::sys::atomic::mark_dirty" ∧
  (f.code.zipIdx.filter (fun (b, _) => b.event == "verihook::sys::atomic::mark_dirty" ||
    b.event == "verihook::sys::change" || b.event == "verihook::sys::release")).map Prod.snd = [17,18,31] ∧
  (f.code.zipIdx.filter (fun (b, _) => b.next.contains 17)).map Prod.snd = [16] ∧
  (f.code[15]?).map Block.operations = some
    "storage_live(val_38); val_38 = copy (_28 as variant ControlFlow::Continue)._0; next = copy val_38; storage_dead(val_38); fake_read(next); storage_dead(_28); storage_live(_39); storage_live(_40); _40 = &next; storage_live(_41); _86 = read verihook::sys::toggle::{promoted_const}; _41 = &(*_86); _39 = impl_PartialEq_State_for_State::eq<'200, '201>(move _40, move _41) -> bb16 (unwind: bb56);" ∧
  (f.code[15]?).map Block.event = some "verihook::lifecycle::eq" ∧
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

theorem hook_toggle_arguments :
    Requires detach 1 "verihook::sys::toggle" "core::num::nonzero::get" ∧
    Requires enable 1 "verihook::sys::toggle" "core::num::nonzero::get" ∧
    (detach.code[1]?).map Block.operations = some
      "storage_dead(_7); _5 = cast_with_exposed<*mut Site>(move _6); storage_dead(_6); storage_live(_8); storage_live(_9); _9 = Event::Disable {  }; _8 = Option::Some { _0: move _9 }; storage_dead(_9); _4 = verihook::sys::toggle(move _5, move _8) -> bb2 (unwind: bb10);" ∧
    (enable.code[1]?).map Block.operations = some
      "storage_dead(_7); _5 = cast_with_exposed<*mut Site>(move _6); storage_dead(_6); storage_live(_8); storage_live(_9); _9 = Event::Enable {  }; _8 = Option::Some { _0: move _9 }; storage_dead(_9); _4 = verihook::sys::toggle(move _5, move _8) -> bb2 (unwind: bb10);" := by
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

end Flow.Runtime
