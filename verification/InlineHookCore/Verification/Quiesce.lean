import InlineHookCore.Verification.WeakMemory
import InlineHookCore.Verification.Parsing

namespace inline_hook_core.Live
open CoreModels Aeneas WeakMemory
open Aeneas.Std hiding namespace core alloc
open RustM
set_option maxHeartbeats 2000000

theorem counts (p u s b a : Usize) (accept : lifecycle.snapshot p u s b a = ok true) :
    p = u ∧ s = p ∧ b.val = p.val + 1 ∧ a = b := by
  unfold lifecycle.snapshot at accept
  split at accept
  case isFalse => simp at accept
  split at accept
  case isFalse => simp at accept
  obtain ⟨n,hn,accept⟩ := unbind accept
  have := value Usize.add_spec hn
  split at accept <;> simp_all

-- Each acknowledged handler pins one live sibling. The kernel count includes
-- the writer. The directory iterator need not be complete or duplicate free.
theorem complete (sys : SystemAssumptions) (h : Hook) (siblings : List ThreadId)
    (p u s b a : Usize) (accept : lifecycle.snapshot p u s b a = ok true)
    (kernel : ∀ t, t ∈ siblings ↔ sys.liveThread h.id.val t ∧ t ≠ 0)
    (reported : a.val = siblings.length + 1)
    (slots : u.val = h.savedPCs.length)
    (unique : (h.savedPCs.map Prod.fst).Nodup)
    (alive : ∀ t pc, (t,pc) ∈ h.savedPCs →
      t ∈ siblings ∧ sys.parkedPC h.id.val t = some pc)
    (multi : h.singleThread = false)
    (nonempty : h.allParked = true → p.val ≠ 0) :
    CompleteSnapshot sys h := by
  obtain ⟨rfl,_,eq,rfl⟩ := counts _ _ _ _ _ accept
  have sub : h.savedPCs.map Prod.fst ⊆ siblings := by
    intro t ht
    obtain ⟨⟨tid,pc⟩,mem,rfl⟩ := List.mem_map.mp ht
    exact (alive tid pc mem).1
  have perm := (unique.subperm sub).perm_of_length_le (by rw [List.length_map]; omega)
  refine ⟨unique, by simp [multi], ?_, fun t => perm.mem_iff.trans (kernel t),
    fun t pc mem => (alive t pc mem).2⟩
  intro parked empty
  exact nonempty parked (by simp [slots, empty])

theorem drain_iff (dead leaving clear : Bool) :
    lifecycle.drained dead leaving clear = ok true ↔
      dead = true ∨ (leaving = true ∧ clear = true) := by
  cases dead <;> cases leaving <;> cases clear <;> simp [lifecycle.drained]

-- A successful signal send adds a fresh owner. Failed delivery adds none.
-- A release may retire slots in any order and may stop partway through.
inductive Round : List Nat → List Nat → Prop where
  | empty : Round [] []
  | send {pending done t} : Round pending done → t ∉ pending → t ∉ done →
      Round (t :: pending) done
  | retire {pre post done t dead leaving clear} :
      Round (pre ++ t :: post) done → lifecycle.drained dead leaving clear = ok true →
      Round (pre ++ post) (t :: done)

theorem exclusive {pending done : List Nat} (r : Round pending done) :
    pending.Nodup ∧ done.Nodup ∧ ∀ t ∈ pending, t ∉ done := by
  induction r with
  | empty => simp
  | send _ fresh unused ih =>
    refine ⟨List.nodup_cons.mpr ⟨fresh, ih.1⟩, ih.2.1, ?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact unused
    · exact ih.2.2 _ mem
  | retire _ _ ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp (List.nodup_middle.mp ih.1)
    refine ⟨nodup, List.nodup_cons.mpr ⟨ih.2.2 _ (by simp), ih.2.1⟩, ?_⟩
    intro t mem retired
    rcases List.mem_cons.mp retired with rfl|old
    · exact fresh mem
    · exact ih.2.2 _ (List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ mem)) old

theorem partial_drain_preserves_pending {pre post done : List Nat} {t dead leaving clear}
    (r : Round (pre ++ t :: post) done) (check : lifecycle.drained dead leaving clear = ok true) :
    Round (pre ++ post) (t :: done) ∧
    ∀ u ∈ pre ++ t :: post, u ≠ t → u ∈ pre ++ post ∧ u ∉ t :: done := by
  have next := Round.retire r check
  refine ⟨next, ?_⟩
  intro u mem ne
  have kept := (List.mem_cons.mp (List.perm_middle.mem_iff.mp mem)).resolve_left ne
  exact ⟨kept, (exclusive next).2.2 _ kept⟩

-- A retry can retire the next slot as well while the first still stalls.
theorem retire_middle_example {a b c : Nat} {rest done : List Nat}
    (r : Round (a :: b :: c :: rest) done) :
    Round (a :: rest) (c :: b :: done) ∧ a ∉ c :: b :: done := by
  have dead := (drain_iff true false false).mpr (.inl rfl)
  have first := (partial_drain_preserves_pending (pre := [a]) (t := b) (post := c :: rest) r dead).1
  have next := (partial_drain_preserves_pending (pre := [a]) (t := c) (post := rest) first dead).1
  exact ⟨next, (exclusive next).2.2 a (by simp)⟩

abbrev Status := core.result.Result I32 I32

theorem unlock_iff (drained restored draining : Bool) (before after : Status)
    (out : lifecycle.finish (drained && restored) before = ok (draining, after)) :
    (draining = false ↔ drained = true ∧ restored = true) ∧
    (draining = false → after = before) := by
  cases drained <;> cases restored <;> cases before <;>
    simp [lifecycle.finish] at out ⊢ <;> (try split at out) <;> simp_all

theorem rx_precedence (rx : I32) (failed : rx ≠ 0#i32) (clean : Bool) :
    lifecycle.finish clean (.Ok rx) = ok (!clean, .Ok rx) := by
  cases clean <;> simp [lifecycle.finish]
  split
  · exact (failed rfl).elim
  · simp

theorem cleanup_pending (e : I32) :
    lifecycle.finish false (.Err e) = ok (true, .Err ((-5)#i32)) ∧
    lifecycle.finish false (.Ok 0#i32) = ok (true, .Ok ((-5)#i32)) := by
  simp [lifecycle.finish, abi.EIO]
  split <;> simp_all
  contradiction

-- The modifier cannot grant execute to RW data. A live target keeps execute
-- through write and restore; quiescent reclamation alone uses RW.
theorem write_flags (live restore guarded : Bool) :
    (do let f ← abi.text_write live restore; abi.linux_flags f guarded) =
      ok (if live then if guarded then 23#usize else 7#usize else 3#usize) := by
  cases live <;> cases guarded
  all_goals simp [abi.text_write, abi.linux_flags, abi.RW, abi.RWX, abi.PROT_BTI]
  decide +kernel

theorem rx_flags (guarded : Bool) :
    abi.linux_flags abi.RX guarded = ok (if guarded then 21#usize else 5#usize) ∧
    abi.linux_flags abi.READ guarded = ok 1#usize := by
  cases guarded <;> simp [abi.linux_flags, abi.RX, abi.READ, abi.PROT_BTI]
  rfl

theorem unique_status (first : core.option.Option (Slice U8)) (duplicate : Bool) (v : Slice U8) :
    maps.unique_field first duplicate = ok (.Ok v) ↔ first = .Some v ∧ duplicate = false := by
  cases first <;> cases duplicate <;> simp [maps.unique_field]

theorem vma_boundary (pending hit : Bool) :
    maps.next_vma pending hit =
      ok (if pending then .Err ((-95)#i32) else .Ok hit) := by
  cases pending <;> simp [maps.next_vma, abi.EOPNOTSUPP]

theorem exact_bti (t : Slice U8) (found : maps.bti_token t = ok true) :
    t.length = 2 ∧ Slice.index_usize t 0#usize = ok 98#u8 ∧
      Slice.index_usize t 1#usize = ok 116#u8 := by
  simp only [maps.bti_token, core.slice.Slice.len, rust_primitives.slice.slice_length,
    bind_ok] at found
  split at found
  case isFalse => simp at found
  obtain ⟨b,hb,found⟩ := unbind found
  split at found
  case isFalse => simp at found
  obtain ⟨c,hc,found⟩ := unbind found
  simp at found
  refine ⟨by scalar_tac, ?_, ?_⟩ <;> simp_all

-- The two iterator observations in status() suffice for any number of
-- matching lines, including duplicates with identical values.
def selectField : List (Slice U8) → RustM (core.result.Result (Slice U8) I32)
  | [] => maps.unique_field .None false
  | x :: xs => maps.unique_field (.Some x) (!xs.isEmpty)

theorem status_iff (fields : List (Slice U8)) (v : Slice U8) :
    selectField fields = ok (.Ok v) ↔ fields = [v] := by
  cases fields with
  | nil => simp [selectField, unique_status]
  | cons x xs => cases xs <;> simp [selectField, unique_status]

-- Project smaps to the records consumed by guarded(), dropping unrelated
-- metadata. A header's Boolean is the result of the address lookup.
inductive Line where
  | header (hit : Bool)
  | flags (tokens : List (Slice U8))

inductive Selected : Bool → List Line → List (Slice U8) → Prop where
  | found {xs rest} : Selected true (.flags xs :: rest) xs
  | skip {xs rest out} : Selected false rest out → Selected false (.flags xs :: rest) out
  | header {p hit next rest out} : maps.next_vma p hit = ok (.Ok next) →
      Selected next rest out → Selected p (.header hit :: rest) out

theorem local_flags {p lines tokens} (run : Selected p lines tokens) :
    if p then ∃ rest, lines = Line.flags tokens :: rest
    else ∃ pre rest, lines = pre ++ Line.header true :: Line.flags tokens :: rest := by
  induction run with
  | found => simp
  | @skip xs _ _ _ ih =>
    obtain ⟨pre,rest,eq⟩ := ih
    exact ⟨Line.flags xs :: pre,rest,by simp [eq]⟩
  | @header p hit next _ _ step _ ih =>
    cases p <;> simp [maps.next_vma] at step
    subst next
    cases hit
    · obtain ⟨pre,rest,eq⟩ := ih
      exact ⟨Line.header false :: pre,rest,by simp [eq]⟩
    · obtain ⟨rest,eq⟩ := ih
      exact ⟨[],rest,by simp [eq]⟩

-- Reuse requires a complete drain. The release loop may encounter an
-- arbitrary number of stale mask observations before retiring each slot.
structure Observation where
  dead : Bool
  leaving : Bool
  clear : Bool

def safe (o : Observation) : Prop :=
  o.dead = true ∨ (o.leaving = true ∧ o.clear = true)

inductive Drain : List (List Observation) → Prop where
  | empty : Drain []
  | retire {polls last rest} :
      lifecycle.drained last.dead last.leaving last.clear = ok true →
      Drain rest → Drain ((polls ++ [last]) :: rest)

theorem all_retired {slots} (run : Drain slots) :
    ∀ history ∈ slots, ∃ polls last, history = polls ++ [last] ∧ safe last := by
  induction run with
  | empty => simp
  | retire checked _ ih =>
    intro history mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,_,rfl,(drain_iff _ _ _).mp checked⟩
    · exact ih _ tail

-- Executable value proofs for the procfs parsing and quiesce-slot predicates
-- lifted from `src/quiesce.rs` into `#![forbid(unsafe_code)]` `src/engine/`.

private lemma leaving_bit_eq :
    lifecycle.LEAVING_BIT = ok 2147483648#usize := by
  have h1 : (31#i32).bv.toInt ≥ 0 := by decide
  have h3 : (31#i32).toNat = 31 := by decide
  have hlt : (31 : Nat) < System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> omega
  unfold lifecycle.LEAVING_BIT
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    IScalar.val, UScalarTy.Usize_numBits_eq, h1, h3, hlt, ite_true]
  congr 1
  apply UScalar.eq_of_val_eq
  cases System.Platform.numBits_eq with
  | inl h32 =>
    change ((1#usize.bv <<< 31).toNat) = 2147483648
    simp [BitVec.toNat_shiftLeft, h32]
  | inr h64 =>
    change ((1#usize.bv <<< 31).toNat) = 2147483648
    simp [BitVec.toNat_shiftLeft, h64]

theorem slot_parked_outside_spec (state pc start finish : Std.Usize) :
    lifecycle.slot_parked_outside state pc start finish =
      ok (decide (state ≠ 0#usize ∧ (state &&& 2147483648#usize) = 0#usize ∧
          pc ≠ 0#usize ∧ (pc < start ∨ finish ≤ pc))) := by
  unfold lifecycle.slot_parked_outside
  by_cases hs : state = 0#usize
  · simp [hs]
  · simp only [hs, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, leaving_bit_eq,
      lift, bind_ok]
    by_cases hl : (state &&& 2147483648#usize) = 0#usize
    · simp only [hl, ↓reduceIte]
      by_cases hpc : pc = 0#usize
      · simp [hpc]
      · simp only [hpc, not_false_eq_true, ↓reduceIte, lifecycle.pc_disjoint]
        by_cases hlt : pc < start
        · simp [hlt]
        · by_cases hge : pc >= finish
          · simp [hlt, hge]
          · simp [hlt, hge]
    · simp [hl]

theorem slot_invite_action_spec (state tid : Std.Usize) :
    lifecycle.slot_invite_action state tid =
      ok (if (state &&& ~~~2147483648#usize) ≠ tid then 0#i32
          else if (state &&& 2147483648#usize) ≠ 0#usize then abi.EBUSY
          else 1#i32) := by
  unfold lifecycle.slot_invite_action
  simp only [leaving_bit_eq, lift, bind_ok, bne_iff_ne, ne_eq]
  split_ifs <;> rfl

theorem signal_is_blocked_spec (hbits : System.Platform.numBits = 64)
    (mask sig : Std.Usize) :
    ∃ b, maps.signal_is_blocked mask sig = ok b ∧
      ((sig = 0#usize ∨ sig > 64#usize) → b = true) ∧
      (1 ≤ sig.val → sig.val ≤ 64 →
        b = ((mask &&& UScalar.mk (1#usize.bv <<< (sig.val - 1))) != 0#usize)) := by
  unfold maps.signal_is_blocked
  by_cases h0 : sig = 0#usize
  · exact ⟨true, by simp [h0], fun _ => rfl, fun h1 _ => by scalar_tac⟩
  · by_cases h64 : sig > 64#usize
    · exact ⟨true, by simp [h0, h64], fun _ => rfl, fun _ hle => by scalar_tac⟩
    · have hge1 : (1#usize).val ≤ sig.val := by scalar_tac
      have hle64 : sig.val ≤ 64 := by scalar_tac
      obtain ⟨s, hs, hsval⟩ := usize_sub_ok hge1
      have hlt : s.bv.toNat < System.Platform.numBits := by
        change s.val < System.Platform.numBits
        rw [hbits]; scalar_tac
      have hsh : 1#usize <<< s = ok (UScalar.mk (1#usize.bv <<< s.bv)) := by
        simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
          UScalarTy.Usize_numBits_eq, UScalar.val, hlt, ite_true]
      have hbv_eq : (1#usize.bv <<< s.bv) = (1#usize.bv <<< (sig.val - 1)) := by
        have hsv : s.bv.toNat = sig.val - 1 := by
          change s.val = sig.val - 1
          scalar_tac
        simpa [BitVec.shiftLeft_eq] using congrArg (1#usize.bv <<< ·) hsv
      refine ⟨(mask &&& UScalar.mk (1#usize.bv <<< (sig.val - 1))) != 0#usize, ?_,
        fun h => by rcases h with rfl | h <;> contradiction,
        fun _ _ => rfl⟩
      simp only [h0, h64, ↓reduceIte, hs, hsh, hbv_eq, lift, bind_ok]

end inline_hook_core.Live
