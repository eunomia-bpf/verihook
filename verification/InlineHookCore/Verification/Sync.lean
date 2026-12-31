import InlineHookCore.Verification.Retention

namespace inline_hook_core.Sync
open inline_hook_core CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

set_option maxHeartbeats 4000000

private lemma uscalar_eq_of_bv {ty : UScalarTy} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; congr

private lemma ok_eq_inj {α : Type} {a b : α} (h : (ok a : RustM α) = ok b) : a = b := by
  simpa using h

private lemma u32_shl2_eq (x : U32) :
    x <<< 2#i32 = ok (UScalar.mk (ty := .U32) (x.bv <<< 2)) := by
  have h1 : (2#i32).bv.toInt ≥ 0 := by decide
  have h3 : (2#i32).toNat = 2 := by decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    IScalar.val, UScalarTy.U32_numBits_eq, h1, h3, ite_true]
  rfl

private lemma u32_shr2_eq (x : U32) :
    x >>> 2#i32 = ok (UScalar.mk (ty := .U32) (x.bv >>> 2)) := by
  have h1 : (2#i32).bv.toInt ≥ 0 := by decide
  have h3 : (2#i32).toNat = 2 := by decide
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight,
    IScalar.val, UScalarTy.U32_numBits_eq, h1, h3, ite_true]
  rfl

private lemma u64_shl32_eq (x : U64) :
    x <<< 32#i32 = ok (UScalar.mk (ty := .U64) (x.bv <<< 32)) := by
  have h1 : (32#i32).bv.toInt ≥ 0 := by decide
  have h3 : (32#i32).toNat = 32 := by decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    IScalar.val, UScalarTy.U64_numBits_eq, h1, h3, ite_true]
  rfl

private lemma u64_shr32_eq (x : U64) :
    x >>> 32#i32 = ok (UScalar.mk (ty := .U64) (x.bv >>> 32)) := by
  have h1 : (32#i32).bv.toInt ≥ 0 := by decide
  have h3 : (32#i32).toNat = 32 := by decide
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight,
    IScalar.val, UScalarTy.U64_numBits_eq, h1, h3, ite_true]
  rfl

private lemma usize_sub_ok (a b : Usize) (hle : b.val ≤ a.val) :
    ∃ r : Usize, a - b = ok r ∧ r.val = a.val - b.val := by
  refine ⟨⟨BitVec.ofNat _ (a.val - b.val)⟩, ?_, ?_⟩
  · simp [HSub.hSub, UScalar.sub, show ¬ a.val < b.val by omega]
  · simp only [UScalar.val, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := a.hBounds; omega)

private lemma bv_pack_roundtrip (pid flags : BitVec 32)
    (hpid : pid.toNat ≤ 1073741822) (hflags : flags.toNat < 4) :
    ((pid <<< 2) ||| flags) >>> 2 = pid := by
  ext i hi
  rw [BitVec.getElem_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i + 2 < 32
  · have hlt' : 2 + i < 32 := by omega
    have hgt1 : ¬ (2 + i ≤ 1) := by omega
    have hsub : 2 + i - 2 = i := by omega
    have hf : flags[2 + i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      apply Nat.testBit_lt_two_pow
      have hpow : 4 ≤ 2 ^ (2 + i) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hlt', hgt1, hsub, hf, BitVec.getLsbD_eq_getElem hi]
  · have hge32 : ¬ (2 + i < 32) := by omega
    have hfl : flags.getLsbD (2 + i) = false := BitVec.getLsbD_of_ge flags (2 + i) (by omega)
    have hp0 : pid[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hge32, hfl, hp0]

private lemma bv64_pack_lo (tid low : BitVec 32) :
    BitVec.zeroExtend 32 ((tid.zeroExtend 64 <<< 32) ||| low.zeroExtend 64) = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hi64 : i < 64 := by omega
    simp [hi, hi64]
  · simp [hi, BitVec.getLsbD_of_ge low i (by omega)]

private lemma bv64_pack_hi (tid low : BitVec 32) :
    BitVec.zeroExtend 32 (((tid.zeroExtend 64 <<< 32) ||| low.zeroExtend 64) >>> 32) = tid := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    have hi64 : i < 64 := by omega
    have hlt64 : 32 + i < 64 := by omega
    have hge32 : 32 ≤ 32 + i := by omega
    have hnotlt32 : ¬ (32 + i < 32) := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp [hi, hi64, hlt64, hge32, hnotlt32, hsub]
  · simp [hi, BitVec.getLsbD_of_ge tid i (by omega)]

private lemma flags_bv_val (waiters dirty : Bool) :
    let w : U32 := if waiters then sync.WAITERS else 0#u32
    let d : U32 := if dirty then sync.DIRTY else 0#u32
    (w ||| d).val < 4 ∧
    (((w ||| d) &&& sync.WAITERS) != 0#u32) = waiters ∧
    (((w ||| d) &&& sync.DIRTY) != 0#u32) = dirty := by
  cases waiters <;> cases dirty
  · simp [sync.WAITERS, sync.DIRTY]
  · simp [sync.WAITERS, sync.DIRTY]; decide
  · simp [sync.WAITERS, sync.DIRTY]; decide
  · simp [sync.WAITERS, sync.DIRTY]

private lemma poisoned_val : sync.POISONED.val = 4294967295 := by
  simp [sync.POISONED, core.num.U32.MAX, U32.rMax]

private lemma zero_ne_poisoned : (0#u32 : U32) ≠ sync.POISONED := by
  intro h
  have := congrArg UScalar.val h
  rw [poisoned_val] at this
  simp at this

private lemma zero_u64_ne_poisoned_u64 : (0#u64 : U64) ≠ sync.POISONED_U64 := by
  intro h
  have := congrArg UScalar.val h
  simp [sync.POISONED_U64, core.num.U64.MAX, U64.rMax] at this

private lemma cast_u32_zero_u64 : UScalar.cast .U32 0#u64 = 0#u32 := by
  apply uscalar_eq_of_bv
  decide

private lemma cast_u32_poisoned_u64 : UScalar.cast .U32 sync.POISONED_U64 = sync.POISONED := by
  have h1 : sync.POISONED_U64 = 18446744073709551615#u64 := by
    apply UScalar.eq_of_val_eq
    simp [sync.POISONED_U64, core.num.U64.MAX, U64.rMax]
  have h2 : sync.POISONED = 4294967295#u32 := by
    apply UScalar.eq_of_val_eq
    exact poisoned_val
  rw [h1, h2]
  apply uscalar_eq_of_bv
  decide

theorem encode_owner_spec (pid : U32) (waiters dirty : Bool) :
    ((pid = 0#u32 ∨ sync.MAX_PID.val < pid.val) →
      sync.encode_owner pid waiters dirty = ok .None) ∧
    (0 < pid.val → pid.val ≤ sync.MAX_PID.val →
      ∃ word : U32,
        sync.encode_owner pid waiters dirty = ok (.Some word) ∧
        word ≠ 0#u32 ∧
        word ≠ sync.POISONED ∧
        word >>> 2#i32 = ok pid ∧
        ((word &&& sync.WAITERS) != 0#u32) = waiters ∧
        ((word &&& sync.DIRTY) != 0#u32) = dirty) := by
  constructor
  · intro hbad
    unfold sync.encode_owner
    rcases hbad with rfl | hgt
    · simp
    · have hne : pid ≠ 0#u32 := by
        intro hz
        subst hz
        simp [sync.MAX_PID] at hgt
      have hcmp : pid > sync.MAX_PID := by scalar_tac
      simp [hne, hcmp]
  · intro hpos hle
    have hne0 : pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ pid > sync.MAX_PID := by scalar_tac
    let w : U32 := if waiters then sync.WAITERS else 0#u32
    let d : U32 := if dirty then sync.DIRTY else 0#u32
    let fl : U32 := w ||| d
    let sh : U32 := UScalar.mk (ty := .U32) (pid.bv <<< 2)
    let word : U32 := sh ||| fl
    have hfl := flags_bv_val waiters dirty
    have hmax : pid.bv.toNat ≤ 1073741822 := by
      have hmp : sync.MAX_PID.val = 1073741822 := by simp [sync.MAX_PID]
      have : pid.val ≤ 1073741822 := by omega
      exact this
    have hfl_lt : fl.bv.toNat < 4 := hfl.1
    have hword_bv : word.bv = (pid.bv <<< 2) ||| fl.bv := rfl
    have hword_shr : word >>> 2#i32 = ok pid := by
      rw [u32_shr2_eq]
      congr 1
      apply uscalar_eq_of_bv
      change word.bv >>> 2 = pid.bv
      rw [hword_bv]
      exact bv_pack_roundtrip pid.bv fl.bv hmax hfl_lt
    have hword_ne0 : word ≠ 0#u32 := by
      intro hz
      rw [hz, u32_shr2_eq] at hword_shr
      simp at hword_shr
      have h0bv : pid.bv = (0#u32 : U32).bv := by
        rw [← hword_shr]; decide
      exact hne0 (uscalar_eq_of_bv h0bv)
    have hword_ne_poison : word ≠ sync.POISONED := by
      intro hp
      rw [hp, u32_shr2_eq] at hword_shr
      simp at hword_shr
      have hpval : pid.val = 1073741823 := by
        have h1 : pid.bv = sync.POISONED.bv >>> 2 := by rw [← hword_shr]
        have h2 : sync.POISONED.bv.toNat = 4294967295 := poisoned_val
        calc pid.val = pid.bv.toNat := rfl
          _ = (sync.POISONED.bv >>> 2).toNat := by rw [h1]
          _ = sync.POISONED.bv.toNat >>> 2 := BitVec.toNat_ushiftRight sync.POISONED.bv 2
          _ = 1073741823 := by rw [h2]; rfl
      have hmp : sync.MAX_PID.val = 1073741822 := by simp [sync.MAX_PID]
      omega
    have hlow_and (m : U32) (hm : m.bv.toNat < 4) : word &&& m = fl &&& m := by
      apply uscalar_eq_of_bv
      change word.bv &&& m.bv = fl.bv &&& m.bv
      rw [hword_bv]
      ext i hi
      rw [BitVec.getElem_and, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
      by_cases hi2 : i < 2
      · simp [hi2]
      · have hm0 : m.bv[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat]
          apply Nat.testBit_lt_two_pow
          have hpow : 4 ≤ 2 ^ i := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hm0]
    have hw_eq : ((word &&& sync.WAITERS) != 0#u32) = waiters := by
      rw [hlow_and sync.WAITERS (by simp [sync.WAITERS])]
      exact hfl.2.1
    have hd_eq : ((word &&& sync.DIRTY) != 0#u32) = dirty := by
      rw [hlow_and sync.DIRTY (by simp [sync.DIRTY])]
      exact hfl.2.2
    refine ⟨word, ?_, hword_ne0, hword_ne_poison, hword_shr, hw_eq, hd_eq⟩
    unfold sync.encode_owner
    simp only [ite_eq_right hne0, ite_eq_right hnotgt, lift, bind_ok, u32_shl2_eq]
    cases waiters <;> cases dirty <;> simp [w, d, fl, sh, word, bind_ok]

theorem encode_mutex_spec (pid tid : U32) (waiters dirty : Bool) :
    ((pid = 0#u32 ∨ sync.MAX_PID.val < pid.val ∨ tid = 0#u32) →
      sync.encode_mutex pid tid waiters dirty = ok .None) ∧
    (0 < pid.val → pid.val ≤ sync.MAX_PID.val → tid ≠ 0#u32 →
      ∃ word : U64,
        sync.encode_mutex pid tid waiters dirty = ok (.Some word) ∧
        word ≠ 0#u64 ∧
        word ≠ sync.POISONED_U64 ∧
        UScalar.cast .U32 word ≠ 0#u32 ∧
        UScalar.cast .U32 word ≠ sync.POISONED ∧
        (UScalar.cast .U32 word) >>> 2#i32 = ok pid ∧
        (do let hi ← word >>> 32#i32; ok (UScalar.cast .U32 hi)) = ok tid ∧
        (((UScalar.cast .U32 word) &&& sync.WAITERS) != 0#u32) = waiters ∧
        (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = dirty) := by
  constructor
  · intro hbad
    unfold sync.encode_mutex
    rcases hbad with rfl | hgt | rfl
    · simp
    · have hne : pid ≠ 0#u32 := by
        intro hz; subst hz; simp [sync.MAX_PID] at hgt
      have hcmp : pid > sync.MAX_PID := by scalar_tac
      simp [hne, hcmp]
    · by_cases hp0 : pid = 0#u32
      · simp [hp0]
      by_cases hgt : pid > sync.MAX_PID
      · simp [hp0, hgt]
      simp [hp0, hgt]
  · intro hpos hle htid
    have hne0 : pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ pid > sync.MAX_PID := by scalar_tac
    obtain ⟨low, hlow_eq, hlow_ne0, hlow_np, hlow_shr, hlow_w, hlow_d⟩ :=
      (encode_owner_spec pid waiters dirty).2 hpos hle
    let w : U32 := if waiters then sync.WAITERS else 0#u32
    let d : U32 := if dirty then sync.DIRTY else 0#u32
    let low_expr : U32 := UScalar.mk (ty := .U32) (pid.bv <<< 2) ||| (w ||| d)
    have hlow_is : low_expr = low := by
      unfold sync.encode_owner at hlow_eq
      simp only [ite_eq_right hne0, ite_eq_right hnotgt, lift, bind_ok, u32_shl2_eq] at hlow_eq
      cases waiters <;> cases dirty <;> (
        simp only [Bool.false_eq_true, ite_true, ite_false, bind_ok] at hlow_eq
        have hsome := ok_eq_inj hlow_eq
        injection hsome with hval)
    let word : U64 := (UScalar.mk (ty := .U64) ((UScalar.cast .U64 tid).bv <<< 32)) ||| (UScalar.cast .U64 low)
    have hword_bv : word.bv = (tid.bv.zeroExtend 64 <<< 32) ||| low.bv.zeroExtend 64 := rfl
    have hlo_eq : UScalar.cast .U32 word = low := by
      apply uscalar_eq_of_bv
      change BitVec.zeroExtend 32 word.bv = low.bv
      rw [hword_bv]
      exact bv64_pack_lo tid.bv low.bv
    have hhi_eq : (do let hi ← word >>> 32#i32; ok (UScalar.cast .U32 hi)) = ok tid := by
      rw [u64_shr32_eq]
      simp only [bind_ok]
      congr 1
      apply uscalar_eq_of_bv
      change BitVec.zeroExtend 32 (word.bv >>> 32) = tid.bv
      rw [hword_bv]
      exact bv64_pack_hi tid.bv low.bv
    have hw_ne0 : word ≠ 0#u64 := by
      intro hz
      have := congrArg (UScalar.cast .U32) hz
      rw [hlo_eq, cast_u32_zero_u64] at this
      exact hlow_ne0 this
    have hw_np : word ≠ sync.POISONED_U64 := by
      intro hp
      have := congrArg (UScalar.cast .U32) hp
      rw [hlo_eq, cast_u32_poisoned_u64] at this
      exact hlow_np this
    refine ⟨word, ?_, hw_ne0, hw_np, hlo_eq ▸ hlow_ne0, hlo_eq ▸ hlow_np,
      hlo_eq ▸ hlow_shr, hhi_eq, hlo_eq ▸ hlow_w, hlo_eq ▸ hlow_d⟩
    unfold sync.encode_mutex
    simp only [ite_eq_right hne0, ite_eq_right hnotgt, ite_eq_right htid, lift, bind_ok,
      u32_shl2_eq, u64_shl32_eq]
    cases waiters <;> cases dirty <;> (
      simp only [Bool.false_eq_true, ite_true, ite_false, bind_ok]
      have hl : (UScalar.mk (ty := .U32) (pid.bv <<< 2) ||| ((if _ then sync.WAITERS else 0#u32) ||| (if _ then sync.DIRTY else 0#u32))) = low := hlow_is
      simp only [Bool.false_eq_true, ite_true, ite_false] at hl
      rw [hl])

theorem needs_wake_spec (previous : U32) :
    sync.needs_wake previous =
      ok (decide (previous ≠ sync.POISONED ∧ (previous &&& sync.WAITERS) ≠ 0#u32)) ∧
    sync.needs_wake sync.POISONED = ok false ∧
    sync.needs_wake 0#u32 = ok false := by
  refine ⟨?_, by simp [sync.needs_wake], ?_⟩
  · unfold sync.needs_wake
    by_cases hp : previous = sync.POISONED
    · simp [hp]
    · simp only [bne_iff_ne, ne_eq, hp, not_false_eq_true, ite_true, lift, bind_ok]
      by_cases hw : previous &&& sync.WAITERS = 0#u32
      · simp [hw]
      · simp [hw]
  · unfold sync.needs_wake
    simp [zero_ne_poisoned, sync.WAITERS, lift]

theorem darwin_wait_micros_bounds (timeout_ns : Usize) :
    ∃ us : U32,
      sync.darwin_wait_micros timeout_ns = ok us ∧
      1 ≤ us.val ∧ us.val ≤ 100000 := by
  unfold sync.darwin_wait_micros
  have hslice : sync.CONTROL_SLICE_NS.val = 100000000 := by simp [sync.CONTROL_SLICE_NS]
  have hclamped : ∃ c : Usize,
      (if timeout_ns > sync.CONTROL_SLICE_NS then ok sync.CONTROL_SLICE_NS else ok timeout_ns) = ok c ∧
      c.val ≤ 100000000 := by
    split_ifs with hgt
    · exact ⟨sync.CONTROL_SLICE_NS, rfl, by omega⟩
    · refine ⟨timeout_ns, rfl, ?_⟩
      have : ¬ sync.CONTROL_SLICE_NS.val < timeout_ns.val := by simpa [GT.gt] using hgt
      omega
  obtain ⟨c, hc, hcle⟩ := hclamped
  rw [hc, bind_ok]
  have hdiv : ∃ m : Usize, c / 1000#usize = ok m ∧ m.val = c.val / 1000 := by
    have hnz : (1000#usize : Usize).val ≠ 0 := by decide
    obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (x := c) (y := 1000#usize) hnz
    exact ⟨m, hm, hmv⟩
  obtain ⟨m, hm, hmv⟩ := hdiv
  rw [hm, bind_ok]
  have hmle : m.val ≤ 100000 := by omega
  split_ifs with hm0
  · exact ⟨1#u32, rfl, by decide, by decide⟩
  · have hmpos : 1 ≤ m.val := by
      have : m.val ≠ 0 := fun h => hm0 (UScalar.eq_of_val_eq h)
      omega
    refine ⟨UScalar.cast .U32 m, rfl, ?_, ?_⟩
    · scalar_tac
    · scalar_tac

-- Every result is tied to the observed word or to a permitted failure.
def StepResult (word : U64) (pid tid : U32) (attempt : Usize) : sync.MutexStep → Prop
  | .Fail rc => rc = abi.EOPNOTSUPP ∨ rc = abi.EBUSY
  | .TryClaim old fresh => old = word ∧ sync.encode_mutex pid tid false false = ok (some fresh)
  | .TryPoison old => old = word ∧ ((UScalar.cast .U32 word &&& sync.DIRTY) != 0#u32) = true
  | .Yield => attempt < sync.YIELD_LIMIT
  | .MarkWaiters old new => old = word ∧ UScalar.cast .U32 word &&& sync.WAITERS = 0#u32 ∧
      new = word ||| UScalar.cast .U64 sync.WAITERS
  | .Sleep lo _ => lo = UScalar.cast .U32 word ∧ lo &&& sync.WAITERS ≠ 0#u32

theorem mutex_step_result (word : U64) (my_pid my_tid : U32) (attempt : Usize)
    (elapsed_ns : core.option.Option Usize) (timeout_ns : Usize) :
    ∃ step, sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok step ∧
      StepResult word my_pid my_tid attempt step := by
  unfold sync.mutex_step
  by_cases hp0 : my_pid = 0#u32
  · simp only [hp0, ite_true]; exact ⟨_, rfl, Or.inl rfl⟩
  simp only [hp0, ite_false]
  by_cases hpgt : my_pid > sync.MAX_PID
  · simp only [hpgt, ite_true]; exact ⟨_, rfl, Or.inl rfl⟩
  simp only [hpgt, ite_false]
  by_cases htid : my_tid = 0#u32
  · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
    exact ⟨_, rfl, Or.inr rfl⟩
  have hpos : 0 < my_pid.val := by scalar_tac
  have hle : my_pid.val ≤ sync.MAX_PID.val := by scalar_tac
  obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
  rw [hfresh, bind_ok]
  simp only [lift, bind_ok]
  by_cases hpois64 : word = sync.POISONED_U64
  · simp only [hpois64, ite_true]; exact ⟨_, rfl, Or.inr rfl⟩
  simp only [hpois64, ite_false]
  by_cases hpois32 : UScalar.cast .U32 word = sync.POISONED
  · simp only [hpois32, ite_true]; exact ⟨_, rfl, Or.inr rfl⟩
  simp only [hpois32, ite_false]
  by_cases hzero : word = 0#u64
  · simp only [hzero, ite_true]; exact ⟨_, rfl, ⟨rfl, hfresh⟩⟩
  simp only [hzero, ite_false, u32_shr2_eq, bind_ok]
  by_cases hdiff : ((UScalar.mk (ty := .U32) ((UScalar.cast .U32 word).bv >>> 2)) != my_pid) = true
  · simp only [hdiff, ite_true]
    by_cases hd : (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = true
    · simp only [hd, ite_true]; exact ⟨_, rfl, ⟨rfl, hd⟩⟩
    · simp only [hd]; exact ⟨_, rfl, ⟨rfl, hfresh⟩⟩
  simp only [hdiff, Bool.false_eq_true, ite_false, u64_shr32_eq, bind_ok]
  by_cases hre : UScalar.cast .U32 (UScalar.mk (ty := .U64) (word.bv >>> 32)) = my_tid
  · simp only [hre, ite_true]; exact ⟨_, rfl, Or.inr rfl⟩
  simp only [hre, ite_false]
  by_cases hmax : attempt >= sync.MAX_CONTROL_ATTEMPTS
  · simp only [hmax, ite_true]; exact ⟨_, rfl, Or.inr rfl⟩
  simp only [hmax, ite_false]
  by_cases hyield : attempt < sync.YIELD_LIMIT
  · simp only [hyield, ite_true]; exact ⟨_, rfl, hyield⟩
  simp only [hyield, ite_false]
  cases elapsed_ns with
  | none =>
    by_cases hfb : attempt >= sync.FALLBACK_ITERS
    · simp only [hfb, ite_true]; exact ⟨_, rfl, Or.inr rfl⟩
    simp only [hfb, ite_false]
    by_cases hw : (UScalar.cast .U32 word) &&& sync.WAITERS = 0#u32
    · simp only [hw, ite_true]; exact ⟨_, rfl, ⟨rfl, hw, rfl⟩⟩
    · simp only [hw, ite_false]
      split <;> exact ⟨_, rfl, ⟨rfl, hw⟩⟩
  | some elapsed =>
    by_cases hexp : elapsed >= timeout_ns
    · simp only [hexp, ite_true]; exact ⟨_, rfl, Or.inr rfl⟩
    simp only [hexp, ite_false]
    have hlt : elapsed.val < timeout_ns.val := by
      have : ¬ timeout_ns.val ≤ elapsed.val := by simpa [GE.ge] using hexp
      omega
    obtain ⟨rem, hrem, _⟩ := usize_sub_ok timeout_ns elapsed (by omega)
    rw [hrem, bind_ok]
    by_cases hw : (UScalar.cast .U32 word) &&& sync.WAITERS = 0#u32
    · simp only [hw, ite_true]; exact ⟨_, rfl, ⟨rfl, hw, rfl⟩⟩
    · simp only [hw, ite_false]
      split <;> exact ⟨_, rfl, ⟨rfl, hw⟩⟩

theorem mutex_step_safety (word : U64) (my_pid my_tid : U32) (attempt : Usize)
    (elapsed_ns : core.option.Option Usize) (timeout_ns : Usize) :
    ((my_pid = 0#u32 ∨ sync.MAX_PID.val < my_pid.val) →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.Fail abi.EOPNOTSUPP)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      (my_tid = 0#u32 ∨ word = sync.POISONED_U64 ∨ UScalar.cast .U32 word = sync.POISONED) →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.Fail abi.EBUSY)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 → word = 0#u64 →
      ∃ fresh, sync.encode_mutex my_pid my_tid false false = ok (.Some fresh) ∧
        sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
          ok (.TryClaim 0#u64 fresh)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 →
      word ≠ 0#u64 → word ≠ sync.POISONED_U64 → UScalar.cast .U32 word ≠ sync.POISONED →
      ∀ hp, (UScalar.cast .U32 word) >>> 2#i32 = ok hp → hp ≠ my_pid →
      ((UScalar.cast .U32 word) &&& sync.DIRTY) = 0#u32 →
      ∃ fresh, sync.encode_mutex my_pid my_tid false false = ok (.Some fresh) ∧
        sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
          ok (.TryClaim word fresh)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 →
      word ≠ 0#u64 → word ≠ sync.POISONED_U64 → UScalar.cast .U32 word ≠ sync.POISONED →
      ∀ hp, (UScalar.cast .U32 word) >>> 2#i32 = ok hp → hp ≠ my_pid →
      ((UScalar.cast .U32 word) &&& sync.DIRTY) ≠ 0#u32 →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.TryPoison word)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 →
      word ≠ 0#u64 → word ≠ sync.POISONED_U64 → UScalar.cast .U32 word ≠ sync.POISONED →
      (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
      (do let hi ← word >>> 32#i32; ok (UScalar.cast .U32 hi)) = ok my_tid →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.Fail abi.EBUSY)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbad
    unfold sync.mutex_step
    rcases hbad with rfl | hgt
    · simp
    · have hne : my_pid ≠ 0#u32 := by intro hz; subst hz; simp [sync.MAX_PID] at hgt
      have hcmp : my_pid > sync.MAX_PID := by scalar_tac
      simp [hne, hcmp]
  · intro hpos hle hfail
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt]
    rcases hfail with rfl | hpois64 | hpois32
    · rw [(encode_mutex_spec my_pid 0#u32 false false).1 (.inr (.inr rfl)), bind_ok]
    · by_cases htid : my_tid = 0#u32
      · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
      · obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
        simp [hfresh, hpois64, lift]
    · by_cases htid : my_tid = 0#u32
      · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
      · obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
        simp [hfresh, hpois32, lift]
  · intro hpos hle htid hzero
    subst hzero
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    refine ⟨fresh, hfresh, ?_⟩
    unfold sync.mutex_step
    simp [hne0, hnotgt, hfresh, lift, zero_u64_ne_poisoned_u64, cast_u32_zero_u64, zero_ne_poisoned]
  · intro hpos hle htid hnz hnp64 hnp32 hp hhp hdiff hclean
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    refine ⟨fresh, hfresh, ?_⟩
    have hdiff_b : (hp != my_pid) = true := bne_iff_ne.mpr hdiff
    have hclean_b : (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = false := by simp [hclean]
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt, hfresh, bind_ok, lift,
      ite_eq_right hnp64, ite_eq_right hnp32, ite_eq_right hnz, hhp, hdiff_b, ite_true,
      hclean_b, Bool.false_eq_true, ite_false]
  · intro hpos hle htid hnz hnp64 hnp32 hp hhp hdiff hdirty
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    have hdiff_b : (hp != my_pid) = true := bne_iff_ne.mpr hdiff
    have hdirty_b : (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = true := bne_iff_ne.mpr hdirty
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt, hfresh, bind_ok, lift,
      ite_eq_right hnp64, ite_eq_right hnp32, ite_eq_right hnz, hhp, hdiff_b, ite_true, hdirty_b]
  · intro hpos hle htid hnz hnp64 hnp32 hhp hsame
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    rw [u64_shr32_eq, bind_ok] at hsame
    have hsame_eq := ok_eq_inj hsame
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt, hfresh, bind_ok, lift,
      ite_eq_right hnp64, ite_eq_right hnp32, ite_eq_right hnz, hhp, bne_self_eq_false,
      Bool.false_eq_true, ite_false, u64_shr32_eq, hsame_eq, ite_true]

theorem mutex_step_bounded (word : U64) (my_pid my_tid : U32) (attempt : Usize)
    (elapsed_ns : core.option.Option Usize) (timeout_ns : Usize) :
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u64 → (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
      sync.MAX_CONTROL_ATTEMPTS.val ≤ attempt.val →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.Fail abi.EBUSY)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u64 → (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
      sync.YIELD_LIMIT.val ≤ attempt.val →
      ∀ e, elapsed_ns = .Some e → timeout_ns.val ≤ e.val →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.Fail abi.EBUSY)) ∧
    ((sync.FALLBACK_ITERS.val - sync.YIELD_LIMIT.val) * sync.CONTROL_SLICE_NS.val = 3200000000 ∧
      (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
        word ≠ 0#u64 → (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
        elapsed_ns = .None → sync.FALLBACK_ITERS.val ≤ attempt.val →
        sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
          ok (.Fail abi.EBUSY))) ∧
    (∀ exp_lo slice,
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns =
        ok (.Sleep exp_lo slice) →
      exp_lo = UScalar.cast .U32 word ∧
      (exp_lo &&& sync.WAITERS) ≠ 0#u32 ∧
      0 < slice.val ∧
      slice.val ≤ sync.CONTROL_SLICE_NS.val ∧
      attempt.val < sync.MAX_CONTROL_ATTEMPTS.val ∧
      (∀ e, elapsed_ns = .Some e → e.val + slice.val ≤ timeout_ns.val)) := by
  refine ⟨?_, ?_, ⟨by simp [sync.FALLBACK_ITERS, sync.YIELD_LIMIT, sync.CONTROL_SLICE_NS], ?_⟩, ?_⟩
  · intro hpos hle hnz hhp hmax
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt]
    by_cases htid : my_tid = 0#u32
    · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    rw [hfresh, bind_ok]
    simp only [lift, bind_ok]
    by_cases hp64 : word = sync.POISONED_U64
    · simp [hp64]
    by_cases hp32 : UScalar.cast .U32 word = sync.POISONED
    · simp [hp64, hp32]
    have hge : attempt >= sync.MAX_CONTROL_ATTEMPTS := by scalar_tac
    by_cases hre : UScalar.cast .U32 (UScalar.mk (ty := .U64) (word.bv >>> 32)) = my_tid
    · simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hre]
    · simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hge]
  · intro hpos hle hnz hhp hyield e hel hto
    subst hel
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt]
    by_cases htid : my_tid = 0#u32
    · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    rw [hfresh, bind_ok]
    simp only [lift, bind_ok]
    by_cases hp64 : word = sync.POISONED_U64
    · simp [hp64]
    by_cases hp32 : UScalar.cast .U32 word = sync.POISONED
    · simp [hp64, hp32]
    by_cases hre : UScalar.cast .U32 (UScalar.mk (ty := .U64) (word.bv >>> 32)) = my_tid
    · simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hre]
    by_cases hmax : attempt >= sync.MAX_CONTROL_ATTEMPTS
    · simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hmax]
    have hnoty : ¬ attempt < sync.YIELD_LIMIT := by scalar_tac
    have hge : e >= timeout_ns := by scalar_tac
    simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hmax, hnoty, hge]
  · intro hpos hle hnz hhp hnone hfb
    subst hnone
    have hne0 : my_pid ≠ 0#u32 := by scalar_tac
    have hnotgt : ¬ my_pid > sync.MAX_PID := by scalar_tac
    unfold sync.mutex_step
    simp only [ite_eq_right hne0, ite_eq_right hnotgt]
    by_cases htid : my_tid = 0#u32
    · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    rw [hfresh, bind_ok]
    simp only [lift, bind_ok]
    by_cases hp64 : word = sync.POISONED_U64
    · simp [hp64]
    by_cases hp32 : UScalar.cast .U32 word = sync.POISONED
    · simp [hp64, hp32]
    by_cases hre : UScalar.cast .U32 (UScalar.mk (ty := .U64) (word.bv >>> 32)) = my_tid
    · simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hre]
    by_cases hmax : attempt >= sync.MAX_CONTROL_ATTEMPTS
    · simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hmax]
    have hnoty : ¬ attempt < sync.YIELD_LIMIT := by
      have hy : sync.YIELD_LIMIT.val = 64 := by simp [sync.YIELD_LIMIT]
      have hf : sync.FALLBACK_ITERS.val = 96 := by simp [sync.FALLBACK_ITERS]
      scalar_tac
    have hge : attempt >= sync.FALLBACK_ITERS := by scalar_tac
    simp [hp64, hp32, hnz, hhp, u64_shr32_eq, hmax, hnoty, hge]
  · intro exp_lo slice hstep
    unfold sync.mutex_step at hstep
    by_cases hp0 : my_pid = 0#u32
    · simp [hp0] at hstep
    simp only [hp0, ite_false] at hstep
    by_cases hpgt : my_pid > sync.MAX_PID
    · simp [hpgt] at hstep
    simp only [hpgt, ite_false] at hstep
    by_cases htid : my_tid = 0#u32
    · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok] at hstep
      simp at hstep
    have hpos : 0 < my_pid.val := by scalar_tac
    have hle : my_pid.val ≤ sync.MAX_PID.val := by scalar_tac
    obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
    rw [hfresh, bind_ok] at hstep
    simp only [lift, bind_ok] at hstep
    by_cases hp64 : word = sync.POISONED_U64
    · simp [hp64] at hstep
    simp only [hp64, ite_false] at hstep
    by_cases hp32 : UScalar.cast .U32 word = sync.POISONED
    · simp [hp32] at hstep
    simp only [hp32, ite_false] at hstep
    by_cases hzero : word = 0#u64
    · simp [hzero] at hstep
    simp only [hzero, ite_false, u32_shr2_eq, bind_ok] at hstep
    by_cases hdiff : ((UScalar.mk (ty := .U32) ((UScalar.cast .U32 word).bv >>> 2)) != my_pid) = true
    · simp only [hdiff, ite_true] at hstep
      by_cases hd : (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = true
      · simp [hd] at hstep
      · simp [hd] at hstep
    simp only [hdiff, u64_shr32_eq, bind_ok] at hstep
    by_cases hre : UScalar.cast .U32 (UScalar.mk (ty := .U64) (word.bv >>> 32)) = my_tid
    · simp [hre] at hstep
    simp only [hre, ite_false] at hstep
    by_cases hmax : attempt >= sync.MAX_CONTROL_ATTEMPTS
    · simp [hmax] at hstep
    simp only [hmax, ite_false] at hstep
    have hltmax : attempt.val < sync.MAX_CONTROL_ATTEMPTS.val := by
      have : ¬ sync.MAX_CONTROL_ATTEMPTS.val ≤ attempt.val := by simpa [GE.ge] using hmax
      omega
    by_cases hyield : attempt < sync.YIELD_LIMIT
    · simp [hyield] at hstep
    simp only [hyield, ite_false] at hstep
    cases elapsed_ns with
    | none =>
      by_cases hfb : attempt >= sync.FALLBACK_ITERS
      · simp [hfb] at hstep
      simp only [hfb, ite_false] at hstep
      by_cases hwait : (UScalar.cast .U32 word) &&& sync.WAITERS = 0#u32
      · simp [hwait] at hstep
      simp only [hwait, ite_false] at hstep
      have hslice_pos : 0 < sync.CONTROL_SLICE_NS.val := by simp [sync.CONTROL_SLICE_NS]
      by_cases hc : sync.CONTROL_SLICE_NS < sync.CONTROL_SLICE_NS
      · simp only [hc, ite_true] at hstep
        have hstep' := ok_eq_inj hstep; injection hstep' with h1 h2; subst h1; subst h2
        exact ⟨rfl, hwait, hslice_pos, le_rfl, hltmax, fun _ h => by cases h⟩
      · simp only [hc, ite_false] at hstep
        have hstep' := ok_eq_inj hstep; injection hstep' with h1 h2; subst h1; subst h2
        exact ⟨rfl, hwait, hslice_pos, le_rfl, hltmax, fun _ h => by cases h⟩
    | some elapsed =>
      by_cases hexp : elapsed >= timeout_ns
      · simp [hexp] at hstep
      simp only [hexp, ite_false] at hstep
      have hlt : elapsed.val < timeout_ns.val := by
        have : ¬ timeout_ns.val ≤ elapsed.val := by simpa [GE.ge] using hexp
        omega
      obtain ⟨rem, hrem, hremv⟩ := usize_sub_ok timeout_ns elapsed (by omega)
      rw [hrem, bind_ok] at hstep
      by_cases hwait : (UScalar.cast .U32 word) &&& sync.WAITERS = 0#u32
      · simp [hwait] at hstep
      simp only [hwait, ite_false] at hstep
      by_cases hrem_lt : rem < sync.CONTROL_SLICE_NS
      · simp only [hrem_lt, ite_true] at hstep
        have hstep' := ok_eq_inj hstep; injection hstep' with h1 h2; subst h1; subst h2
        have hrem_ltv : rem.val < sync.CONTROL_SLICE_NS.val := hrem_lt
        refine ⟨rfl, hwait, by omega, by omega, hltmax, fun e he => ?_⟩
        cases he; omega
      · simp only [hrem_lt, ite_false] at hstep
        have hstep' := ok_eq_inj hstep; injection hstep' with h1 h2; subst h1; subst h2
        have hrem_ge : sync.CONTROL_SLICE_NS.val ≤ rem.val := by
          have : ¬ rem.val < sync.CONTROL_SLICE_NS.val := hrem_lt
          omega
        have hslice_pos : 0 < sync.CONTROL_SLICE_NS.val := by simp [sync.CONTROL_SLICE_NS]
        refine ⟨rfl, hwait, hslice_pos, le_rfl, hltmax, fun e he => ?_⟩
        cases he; omega

theorem gate_acquire_spec (word my_pid : U32) :
    ((my_pid = 0#u32 ∨ sync.MAX_PID.val < my_pid.val) →
      sync.gate_acquire word my_pid = ok .Busy) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → word = 0#u32 →
      ∃ fresh, sync.encode_owner my_pid false false = ok (.Some fresh) ∧
        sync.gate_acquire word my_pid = ok (.TryClaim 0#u32 fresh false false)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u32 → word >>> 2#i32 = ok my_pid →
      (word &&& sync.DIRTY) = 0#u32 →
      sync.gate_acquire word my_pid = ok .Busy) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u32 → word >>> 2#i32 = ok my_pid →
      (word &&& sync.DIRTY) ≠ 0#u32 →
      ∃ fresh, sync.encode_owner my_pid false false = ok (.Some fresh) ∧
        sync.gate_acquire word my_pid = ok (.TryClaim word fresh false true)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u32 → ∀ hp, word >>> 2#i32 = ok hp → hp ≠ my_pid →
      ∃ fresh, sync.encode_owner my_pid false false = ok (.Some fresh) ∧
        sync.gate_acquire word my_pid = ok (.TryClaim word fresh true false)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hbad
    unfold sync.gate_acquire
    rw [(encode_owner_spec my_pid false false).1 hbad, bind_ok]
  · intro hpos hle hzero
    subst hzero
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    refine ⟨fresh, hfresh, ?_⟩
    unfold sync.gate_acquire
    simp [hfresh]
  · intro hpos hle hnz hhp hclean
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    unfold sync.gate_acquire
    simp [hfresh, hnz, hhp, hclean, lift]
  · intro hpos hle hnz hhp hdirty
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    refine ⟨fresh, hfresh, ?_⟩
    unfold sync.gate_acquire
    simp [hfresh, hnz, hhp, lift]
    exact fun h => hdirty (UScalar.eq_of_val_eq (by simpa using h))
  · intro hpos hle hnz hp hhp hdiff
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    refine ⟨fresh, hfresh, ?_⟩
    unfold sync.gate_acquire
    simp only [hfresh, bind_ok, ite_eq_right hnz, hhp, ite_eq_right hdiff]

def ValidPid (p : U32) : Prop := 0 < p.val ∧ p.val ≤ sync.MAX_PID.val

theorem gate_release_spec (draining keep : Bool) (p : U32) :
    (draining = false → keep = false → sync.gate_release draining keep p = ok 0#u32) ∧
    (ValidPid p → (draining = true ∨ keep = true) →
      ∃ w, sync.encode_owner p false draining = ok (.Some w) ∧
        sync.gate_release draining keep p = ok w) ∧
    ((p = 0#u32 ∨ sync.MAX_PID.val < p.val) →
      sync.gate_release draining keep p = ok 0#u32) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl rfl; rfl
  · intro hp h
    obtain ⟨w, enc, _⟩ := (encode_owner_spec p false draining).2 hp.1 hp.2
    refine ⟨w, enc, ?_⟩
    cases draining <;> cases keep <;> simp_all [sync.gate_release, core.option.Option.unwrap_or]
  · intro bad
    have enc := (encode_owner_spec p false draining).1 bad
    cases draining <;> cases keep <;> simp [sync.gate_release, enc, core.option.Option.unwrap_or]

-- The PID index changes at fork while the copied gate word stays intact.
-- A successful CAS consumes the observed word. Busy and lost races do not write.
inductive GateTrace : U32 → U32 → Prop where
  | start (p) : GateTrace p 0#u32
  | fork {p w child} : GateTrace p w → child ≠ p → ValidPid child → GateTrace child w
  | observe {p w step} : GateTrace p w → sync.gate_acquire w p = ok step → GateTrace p w
  | claim {p w next reset drain} : GateTrace p w → ValidPid p →
      sync.gate_acquire w p = ok (.TryClaim w next reset drain) → GateTrace p next
  | finish {p w d k next} : GateTrace p w → ValidPid p →
      sync.encode_owner p false false = ok (.Some w) →
      sync.gate_release d k p = ok next → GateTrace p next

def GateSafe (w : U32) : Prop :=
  w ≠ sync.POISONED ∧ (w = 0#u32 ∨ ∃ p d, ValidPid p ∧
    sync.encode_owner p false d = ok (.Some w))

private theorem gate_encoded {p w d} (hp : ValidPid p)
    (enc : sync.encode_owner p false d = ok (.Some w)) : GateSafe w := by
  obtain ⟨v, ev, _, np, _⟩ := (encode_owner_spec p false d).2 hp.1 hp.2
  rw [enc] at ev
  cases ok_eq_inj ev
  exact ⟨np, .inr ⟨p, d, hp, enc⟩⟩

theorem gate_trace_never_poisons {p w} (trace : GateTrace p w) : GateSafe w := by
  have free : GateSafe 0#u32 := ⟨zero_ne_poisoned, .inl rfl⟩
  induction trace with
  | start => exact free
  | fork _ _ _ ih | observe _ _ ih => exact ih
  | @claim p w next reset drain _ hp step _ =>
    obtain ⟨v, enc, _⟩ := (encode_owner_spec p false false).2 hp.1 hp.2
    unfold sync.gate_acquire at step
    simp only [enc, bind_ok, lift, u32_shr2_eq] at step
    have eq : v = next := by
      split_ifs at step <;> simp_all only [RustM.ok.injEq, sync.GateAcquire.TryClaim.injEq]
      tauto
    exact eq ▸ gate_encoded hp enc
  | @finish p w d k next _ hp _ step _ =>
    have spec := gate_release_spec d k p
    by_cases h : d = true ∨ k = true
    · obtain ⟨v, enc, eq⟩ := spec.2.1 hp h
      exact (ok_eq_inj (eq.symm.trans step)) ▸ gate_encoded hp enc
    · simp only [not_or, Bool.not_eq_true] at h
      rw [spec.1 h.1 h.2] at step
      exact (ok_eq_inj step) ▸ free

def GateClaim (w p : U32) (reset drain : Bool) : Prop :=
  ∃ fresh, sync.encode_owner p false false = ok (.Some fresh) ∧
    sync.gate_acquire w p = ok (.TryClaim w fresh reset drain) ∧
    sync.gate_release false false p = ok 0#u32

private theorem gate_free (p) (hp : ValidPid p) : GateClaim 0#u32 p false false := by
  obtain ⟨v, enc, step⟩ := (gate_acquire_spec 0#u32 p).2.1 hp.1 hp.2 rfl
  exact ⟨v, enc, step, rfl⟩

private theorem gate_draining {p w} (hp : ValidPid p)
    (enc : sync.encode_owner p false true = ok (.Some w)) : GateClaim w p false true := by
  obtain ⟨v, ev, nz, _, pid, _, dirty⟩ := (encode_owner_spec p false true).2 hp.1 hp.2
  rw [enc] at ev
  cases ok_eq_inj ev
  obtain ⟨fresh, ef, step⟩ := (gate_acquire_spec w p).2.2.2.1 hp.1 hp.2 nz pid
    (bne_iff_ne.mp dirty)
  exact ⟨fresh, ef, step, rfl⟩

-- A retained lock is still active. A holder ending its round can either
-- release cleanly or hand cleanup to the next claimant.
def GateRecoverable (w : U32) : Prop :=
  (w = 0#u32 ∧ ∀ p, ValidPid p → GateClaim w p false false) ∨
  ∃ p d, ValidPid p ∧ sync.encode_owner p false d = ok (.Some w) ∧
    (∀ child, ValidPid child → p ≠ child → GateClaim w child true false) ∧
    (d = true → GateClaim w p false true) ∧
    (d = false → sync.gate_acquire w p = ok .Busy ∧
      ∀ drain, ∃ next, sync.gate_release drain false p = ok next ∧
        (if drain then sync.encode_owner p false true = ok (.Some next) else next = 0#u32) ∧
        GateClaim next p false drain)

theorem gate_trace_always_recoverable {current w} (trace : GateTrace current w) :
    GateRecoverable w := by
  rcases (gate_trace_never_poisons trace).2 with rfl | ⟨p, d, hp, enc⟩
  · exact .inl ⟨rfl, gate_free⟩
  obtain ⟨v, ev, nz, _, pid, _, dirty⟩ := (encode_owner_spec p false d).2 hp.1 hp.2
  rw [enc] at ev
  cases ok_eq_inj ev
  refine .inr ⟨p, d, hp, enc, ?_, ?_, ?_⟩
  · intro child hc diff
    obtain ⟨fresh, ef, step⟩ := (gate_acquire_spec w child).2.2.2.2 hc.1 hc.2 nz p pid diff
    exact ⟨fresh, ef, step, rfl⟩
  · rintro rfl
    exact gate_draining hp enc
  · rintro rfl
    refine ⟨(gate_acquire_spec w p).2.2.1 hp.1 hp.2 nz pid (by simpa using dirty), ?_⟩
    intro drain
    cases drain
    · exact ⟨0#u32, rfl, rfl, gate_free p hp⟩
    · obtain ⟨next, en, eq⟩ := (gate_release_spec true false p).2.1 hp (.inl rfl)
      exact ⟨next, eq, en, gate_draining hp en⟩

-- A successful write can only have one of these effects. In particular,
-- a claim cannot replace a word owned by another thread in this process.
private def MutexEffect (w : U64) (p t : U32) : sync.MutexStep → Prop
  | .TryClaim _ next => sync.encode_mutex p t false false = ok (.Some next) ∧
      (w = 0#u64 ∨ (UScalar.cast .U32 w) >>> 2#i32 ≠ ok p)
  | .TryPoison _ => w ≠ 0#u64 ∧ (UScalar.cast .U32 w) >>> 2#i32 ≠ ok p
  | .MarkWaiters _ next => w ≠ 0#u64 ∧ next = w ||| UScalar.cast .U64 sync.WAITERS
  | _ => True

private theorem mutex_effect {w p t a e limit step} (hp : ValidPid p) (ht : t ≠ 0#u32)
    (run : sync.mutex_step w p t a e limit = ok step) : MutexEffect w p t step := by
  obtain ⟨pos, le⟩ := hp
  have hn : p ≠ 0#u32 := by scalar_tac
  have hm : ¬ p > sync.MAX_PID := by scalar_tac
  obtain ⟨v, enc, _⟩ := (encode_mutex_spec p t false false).2 pos le ht
  unfold sync.mutex_step at run
  simp only [ite_eq_right hn, ite_eq_right hm, enc, bind_ok, lift, u32_shr2_eq,
    u64_shr32_eq] at run
  split at run
  · cases ok_eq_inj run; trivial
  split at run
  · cases ok_eq_inj run; trivial
  split at run
  · rename_i zero
    cases ok_eq_inj run
    exact ⟨enc, .inl zero⟩
  rename_i zero
  split at run
  · rename_i foreign
    have diff : (UScalar.cast .U32 w) >>> 2#i32 ≠ ok p := by
      rw [u32_shr2_eq]
      exact fun h => bne_iff_ne.mp foreign (ok_eq_inj h)
    split at run <;> cases ok_eq_inj run
    · exact ⟨zero, diff⟩
    · exact ⟨enc, .inr diff⟩
  split at run
  · cases ok_eq_inj run; trivial
  split at run
  · cases ok_eq_inj run; trivial
  split at run
  · cases ok_eq_inj run; trivial
  cases e with
  | none =>
    simp only at run
    split_ifs at run <;> cases ok_eq_inj run <;> trivial
  | some elapsed =>
    by_cases expired : elapsed >= limit
    · simp only [expired, ite_true] at run
      cases ok_eq_inj run; trivial
    have hlt : ¬ limit.val ≤ elapsed.val := expired
    obtain ⟨rem, sub, _⟩ := usize_sub_ok limit elapsed (by omega)
    simp only [expired, ite_false, sub, bind_ok] at run
    split_ifs at run <;> cases ok_eq_inj run <;> trivial

private lemma mark_bits (hi : U64) (lo d : U32) (b : Bool) :
    hi ||| UScalar.cast .U64 (lo ||| (sync.WAITERS ||| d)) =
      (hi ||| UScalar.cast .U64 (lo ||| ((if b then sync.WAITERS else 0#u32) ||| d))) |||
        UScalar.cast .U64 sync.WAITERS := by
  apply uscalar_eq_of_bv
  change hi.bv ||| ((lo.bv ||| (sync.WAITERS.bv ||| d.bv)).setWidth 64) =
    (hi.bv ||| ((lo.bv ||| ((if b then sync.WAITERS else 0#u32).bv ||| d.bv)).setWidth 64)) |||
      sync.WAITERS.bv.setWidth 64
  have hz : (0#u32 : U32).bv.setWidth 64 = 0#64 := by decide
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.setWidth_or,
    BitVec.or_assoc, hz, BitVec.zero_or]
  · rw [BitVec.or_comm (d.bv.setWidth 64)]
  · rw [BitVec.or_comm (d.bv.setWidth 64), ← BitVec.or_assoc (sync.WAITERS.bv.setWidth 64),
      BitVec.or_self]

private theorem mark_encoded {p t wait dirty w} (hp : ValidPid p) (ht : t ≠ 0#u32)
    (enc : sync.encode_mutex p t wait dirty = ok (.Some w)) :
    sync.encode_mutex p t true dirty = ok (.Some (w ||| UScalar.cast .U64 sync.WAITERS)) := by
  obtain ⟨pos, le⟩ := hp
  have hn : p ≠ 0#u32 := by scalar_tac
  have hm : ¬ p > sync.MAX_PID := by scalar_tac
  let flag := if dirty then sync.DIRTY else 0#u32
  have hflag : (if dirty then ok sync.DIRTY else ok 0#u32) = ok flag := by cases dirty <;> rfl
  unfold sync.encode_mutex at enc ⊢
  have hw : (if wait then ok sync.WAITERS else ok 0#u32) =
      ok (if wait then sync.WAITERS else 0#u32) := by cases wait <;> rfl
  simp only [ite_eq_right hn, ite_eq_right hm, ite_eq_right ht, hflag, hw, ite_true,
    lift, bind_ok, u32_shl2_eq, u64_shl32_eq] at enc ⊢
  have eq := ok_eq_inj enc
  injection eq with val
  rw [← val, mark_bits _ _ _ wait]

-- Ghost list of outstanding successful claims, independent of the packed
-- word. Claims append even if the list is nonempty. Fork copies only the
-- word, discarding parent guards. The Boolean records whether a fork occurred.
inductive MutexTrace : Bool → U32 → U64 → List (U32 × U32) → Prop where
  | start (p) : MutexTrace false p 0#u64 []
  | fork {f p w owners child} : MutexTrace f p w owners → child ≠ p →
      MutexTrace true child w []
  | observe {f p w owners t a e limit step} : MutexTrace f p w owners →
      sync.mutex_step w p t a e limit = ok step → MutexTrace f p w owners
  | claim {f p w owners t a e limit next} : MutexTrace f p w owners →
      ValidPid p → t ≠ 0#u32 → sync.mutex_step w p t a e limit = ok (.TryClaim w next) →
      MutexTrace f p next ((p,t) :: owners)
  | poison {f p w owners t a e limit} : MutexTrace f p w owners →
      ValidPid p → t ≠ 0#u32 → sync.mutex_step w p t a e limit = ok (.TryPoison w) →
      MutexTrace f p sync.POISONED_U64 owners
  | mark {f p w owners t a e limit next} : MutexTrace f p w owners →
      ValidPid p → t ≠ 0#u32 → sync.mutex_step w p t a e limit = ok (.MarkWaiters w next) →
      MutexTrace f p next owners
  | mutate {f p w owners t wait dirty next} : MutexTrace f p w owners → (p,t) ∈ owners →
      sync.encode_mutex p t wait dirty = ok (.Some w) →
      sync.encode_mutex p t wait (!dirty) = ok (.Some next) → MutexTrace f p next owners
  | unlock {f p w owners t wake} : MutexTrace f p w ((p,t) :: owners) →
      sync.needs_wake (UScalar.cast .U32 w) = ok wake → MutexTrace f p 0#u64 owners

-- Inherited words without a local guard can include a torn parent mutation.
private inductive MutexInv : Bool → U32 → U64 → List (U32 × U32) → Prop where
  | free {f p} : MutexInv f p 0#u64 []
  | inherited {p w} : MutexInv true p w []
  | held {f p t w wait dirty} : ValidPid p → t ≠ 0#u32 →
      sync.encode_mutex p t wait dirty = ok (.Some w) → MutexInv f p w [(p,t)]

private lemma held_word {p t w wait dirty} (hp : ValidPid p) (ht : t ≠ 0#u32)
    (enc : sync.encode_mutex p t wait dirty = ok (.Some w)) :
    w ≠ 0#u64 ∧ w ≠ sync.POISONED_U64 ∧ UScalar.cast .U32 w ≠ sync.POISONED ∧
    (UScalar.cast .U32 w) >>> 2#i32 = ok p ∧
    (do let hi ← w >>> 32#i32; ok (UScalar.cast .U32 hi)) = ok t := by
  obtain ⟨v, ev, nz, np, _, low, pid, tid, _⟩ :=
    (encode_mutex_spec p t wait dirty).2 hp.1 hp.2 ht
  rw [enc] at ev
  cases ok_eq_inj ev
  exact ⟨nz, np, low, pid, tid⟩

private theorem mutex_invariant {f p w owners} (trace : MutexTrace f p w owners) :
    MutexInv f p w owners := by
  induction trace with
  | start => exact .free
  | fork => exact .inherited
  | observe _ _ ih => exact ih
  | claim _ hp ht step ih =>
    obtain ⟨enc, can⟩ := mutex_effect hp ht step
    cases ih with
    | free | inherited => exact .held hp ht enc
    | held valid tid old =>
      obtain ⟨nz, _, _, pid, _⟩ := held_word valid tid old
      exact (can.elim nz (fun diff => diff pid)).elim
  | poison _ hp ht step ih =>
    obtain ⟨nz, diff⟩ := mutex_effect hp ht step
    cases ih with
    | free => exact (nz rfl).elim
    | inherited => exact .inherited
    | held valid tid old => exact (diff (held_word valid tid old).2.2.2.1).elim
  | mark _ hp ht step ih =>
    obtain ⟨nz, rfl⟩ := mutex_effect hp ht step
    cases ih with
    | free => exact (nz rfl).elim
    | inherited => exact .inherited
    | held valid tid old => exact .held valid tid (mark_encoded valid tid old)
  | mutate _ mem _ enc ih =>
    cases ih with
    | free | inherited => simp at mem
    | held valid tid old =>
      simp at mem
      subst_vars
      exact .held valid tid enc
  | unlock _ _ ih => cases ih; exact .free

theorem mutex_trace_mutual_exclusion {f p w owners} (trace : MutexTrace f p w owners) :
    owners.length ≤ 1 := by
  cases mutex_invariant trace <;> simp

theorem mutex_trace_same_pid_never_poisons {p w owners} (trace : MutexTrace false p w owners) :
    w ≠ sync.POISONED_U64 := by
  cases mutex_invariant trace with
  | free => exact zero_u64_ne_poisoned_u64
  | held hp ht enc => exact (held_word hp ht enc).2.1

theorem mutex_trace_reentry_fails_immediately {f p w owners t}
    (trace : MutexTrace f p w owners) (mem : (p,t) ∈ owners) (e limit) :
    sync.mutex_step w p t 0#usize e limit = ok (.Fail abi.EBUSY) := by
  cases mutex_invariant trace with
  | free | inherited => simp at mem
  | held hp ht enc =>
    simp at mem
    subst_vars
    obtain ⟨nz, np, low, pid, tid⟩ := held_word hp ht enc
    exact (mutex_step_safety _ _ _ _ _ _).2.2.2.2.2 hp.1 hp.2 ht nz np low pid tid

theorem mutex_trace_unlock_wakes_waiters {f p w owners t}
    (trace : MutexTrace f p w ((p,t) :: owners))
    (waiters : (UScalar.cast .U32 w &&& sync.WAITERS) ≠ 0#u32) :
    sync.needs_wake (UScalar.cast .U32 w) = ok true ∧ MutexTrace f p 0#u64 owners := by
  have wake : sync.needs_wake (UScalar.cast .U32 w) = ok true := by
    cases mutex_invariant trace with
    | held hp ht enc =>
      have low := (held_word hp ht enc).2.2.1
      rw [(needs_wake_spec _).1, decide_eq_true ⟨low, waiters⟩]
  exact ⟨wake, .unlock trace wake⟩

theorem event_should_wait_spec (signaled : U32) (writer_alive : Bool)
    (waits max_waits : Usize) :
    sync.event_should_wait signaled writer_alive waits max_waits =
      ok (decide (signaled = 0#u32 ∧ writer_alive = true ∧ waits.val < max_waits.val)) := by
  by_cases hs : signaled = 0#u32 <;> cases writer_alive <;>
    simp [sync.event_should_wait, hs]

theorem poll_should_continue_spec (iter max_iters now_ns deadline_ns : Usize) :
    sync.poll_should_continue iter max_iters now_ns deadline_ns =
      ok (decide (iter.val < max_iters.val ∧ now_ns.val < deadline_ns.val)) := by
  unfold sync.poll_should_continue
  by_cases hi : iter < max_iters
  · have hiv : iter.val < max_iters.val := hi
    by_cases hn : now_ns < deadline_ns
    · have hnv : now_ns.val < deadline_ns.val := hn
      simp [hi, hiv, hn, hnv]
    · have hnv : ¬ now_ns.val < deadline_ns.val := hn
      simp [hi, hiv, hn, hnv]
  · have hiv : ¬ iter.val < max_iters.val := hi
    simp [hi, hiv]

open ControlFlow

abbrev Iter := core.ops.range.Range Usize
abbrev advance := core.IteratorRange.next core.Usize.Insts.CoreIterRangeStep

theorem advance_cases (r : Iter) :
    (∃ j : Usize, r.start.val < r.end.val ∧ j.val = r.start.val + 1 ∧
      advance r = ok (some r.start, ⟨j,r.end⟩)) ∨
    (r.start.val ≥ r.end.val ∧ advance r = ok (none,r)) := by
  obtain ⟨p,h,hp⟩ := (triple_iff_exists_ok (P := fun p =>
    (∃ j : Usize, r.start.val < r.end.val ∧ j.val = r.start.val + 1 ∧
      p = (some r.start, (⟨j,r.end⟩ : Iter))) ∨
    (r.start.val ≥ r.end.val ∧ p = (none,r)))).mp
      (core.Usize.Insts.CoreIterRangeStep.next_spec r
        (fun h j he => Or.inl ⟨j,h,he,rfl⟩) (fun h => Or.inr ⟨h,rfl⟩))
  rcases hp with ⟨j,lt,eq,rfl⟩ | ⟨ge,rfl⟩
  · exact .inl ⟨j,lt,eq,h⟩
  · exact .inr ⟨ge,h⟩

def remaining (r : Iter) := r.end.val - r.start.val

variable {S B : Type}

-- Every continuation consumes fuel. The exhausted iterator performs no work.
inductive Runs (f : S → RustM (ControlFlow S B)) : S → Nat → B → Prop where
  | stop {x n y} : f x = ok (.done y) → Runs f x n y
  | more {x x' n m y} : f x = ok (.cont x') → m < n → Runs f x' m y → Runs f x n y

def Bounded (f : S → RustM (ControlFlow S B)) (x : S) (n : Nat) (result : RustM B) :=
  ∃ y, result = ok y ∧ Runs f x n y

theorem bounded {f : S → RustM (ControlFlow S B)} (rank : S → Nat)
    (step : ∀ x, ∃ a, f x = ok a ∧ ∀ y, a = .cont y → rank y < rank x)
    (x : S) : Bounded f x (rank x) (loop f x) := by
  obtain ⟨a,h,next⟩ := step x
  rw [loop, h, bind_ok]
  cases a with
  | done v => exact ⟨v,rfl,.stop h⟩
  | cont y =>
    have lt := next y rfl
    obtain ⟨v,hv,run⟩ := bounded rank step y
    exact ⟨v,hv,.more h lt run⟩
termination_by rank x

def Total {A : Type} (m : RustM A) := ∃ a, m = ok a

abbrev first (n : Usize) : Iter := ⟨0#usize,n⟩
theorem first_next (n : Usize) (pos : 0 < n.val) :
    ∃ j, advance (first n) = ok (some 0#usize,j) := by
  rcases advance_cases (first n) with ⟨j,_,_,h⟩ | ⟨h,_⟩
  · exact ⟨_,h⟩
  · exact False.elim (Nat.not_le.mpr pos h)

def MutexTotal (o : sync.MutexOs S) :=
  (∀ s, Total (o.load s)) ∧ (∀ s, Total (o.elapsed s)) ∧
  (∀ s a b c, Total (o.cas_u64 s a b c)) ∧ (∀ s, Total (o.yield_now s)) ∧
  (∀ s a b, Total (o.futex_wait s a b))

abbrev lockBody (o : sync.MutexOs S) (p t : U32) (d : Usize) :=
  fun x : Iter × S => sync.lock_ops_loop.body o p t d x.1 x.2

theorem lock_bound (o : sync.MutexOs S) (s : S) (p t : U32) (d : Usize)
    (ht : MutexTotal o) :
    Bounded (lockBody o p t d) (first sync.MAX_CONTROL_ATTEMPTS,s)
      sync.MAX_CONTROL_ATTEMPTS.val (sync.lock_ops o s p t d) := by
  apply bounded (fun x => remaining x.1) _ (first sync.MAX_CONTROL_ATTEMPTS,s)
  rintro ⟨r,u⟩

  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩
  · unfold advance at hn
    have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    obtain ⟨⟨w,v⟩,hl⟩ := ht.1 u
    by_cases hp : UScalar.cast .U32 w = sync.POISONED
    all_goals simp only [lockBody,sync.lock_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,core.option.Option,hn,bind_ok,hl,lift]
    all_goals dsimp! only
    all_goals simp only [hp,ite_true,ite_false]
    · exact ⟨_,rfl,by simp⟩
    have timing : Total (if r.start < sync.YIELD_LIMIT then ok (v,none)
        else do let (a,b) ← o.elapsed v; ok (b,a)) := by
      obtain ⟨⟨a,b⟩,he⟩ := ht.2.1 v
      split <;> simp [Total,he]
    obtain ⟨⟨v',e⟩,he⟩ := timing
    obtain ⟨step,hs,_⟩ := mutex_step_result w p t r.start e d
    simp only [he,bind_ok]
    dsimp! only
    rw [hs, bind_ok]
    cases step <;> dsimp! only
    case TryClaim a b _ =>
      obtain ⟨⟨c,z⟩,hc⟩ := ht.2.2.1 v' a b true
      rw [hc,bind_ok]
      cases c <;> exact ⟨_,rfl,by simp [dec]⟩
    case TryPoison a _ =>
      obtain ⟨⟨c,z⟩,hc⟩ := ht.2.2.1 v' a sync.POISONED_U64 false
      rw [hc,bind_ok]
      exact ⟨_,rfl,by simp⟩
    case MarkWaiters a b _ =>
      obtain ⟨⟨c,z⟩,hc⟩ := ht.2.2.1 v' a b false
      rw [hc,bind_ok]
      exact ⟨_,rfl,by simp [dec]⟩
    case Yield =>
      obtain ⟨z,hz⟩ := ht.2.2.2.1 v'
      rw [hz,bind_ok]
      exact ⟨_,rfl,by simp [dec]⟩
    case Sleep a b _ =>
      obtain ⟨⟨c,z⟩,hc⟩ := ht.2.2.2.2 v' a b
      obtain ⟨z',hz⟩ := ht.2.2.2.1 z
      simp! only [hc,bind_ok,hz]
      cases c <;> exact ⟨_,rfl,by simp [dec]⟩
    case Fail => exact ⟨_,rfl,by simp⟩
  · unfold advance at hn
    simp only [lockBody,sync.lock_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok]
    exact ⟨_,rfl,by simp⟩

theorem lock_poisoned (o : sync.MutexOs S) (s v : S) (p t : U32) (d : Usize) (w : U64)
    (load : o.load s = ok (w,v)) (bad : UScalar.cast .U32 w = sync.POISONED) :
    sync.lock_ops o s p t d = ok (.Err abi.EBUSY,v) := by
  obtain ⟨j,h⟩ := first_next sync.MAX_CONTROL_ATTEMPTS (by unfold sync.MAX_CONTROL_ATTEMPTS; decide)
  unfold advance first at h
  rw [sync.lock_ops,sync.lock_ops_loop,loop]
  simp! only [sync.lock_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    h,bind_ok,load,lift,bad,ite_true]

theorem lock_failure (o : sync.MutexOs S) (s v : S) (p t : U32) (d : Usize) (w : U64)
    (load : o.load s = ok (w,v)) (clean : UScalar.cast .U32 w ≠ sync.POISONED)
    (fail : sync.mutex_step w p t 0#usize none d = ok (.Fail abi.EBUSY)) :
    sync.lock_ops o s p t d = ok (.Err abi.EBUSY,v) := by
  obtain ⟨j,h⟩ := first_next sync.MAX_CONTROL_ATTEMPTS (by unfold sync.MAX_CONTROL_ATTEMPTS; decide)
  have lt : 0#usize < sync.YIELD_LIMIT := by unfold sync.YIELD_LIMIT; decide
  unfold advance first at h
  rw [sync.lock_ops,sync.lock_ops_loop,loop]
  simp! only [sync.lock_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    h,bind_ok,load,lift,clean,ite_false,lt,ite_true,fail]

def action (o : sync.MutexOs S) (s : S) (j : Iter) (m : sync.MutexStep) :
    RustM (ControlFlow (Iter × S) (core.result.Result Unit I32 × S)) := do
  match m with
  | .TryClaim a b =>
    let (yes,v) ← o.cas_u64 s a b true
    if yes then ok (.done (.Ok (),v)) else ok (.cont (j,v))
  | .TryPoison a =>
    let (_,v) ← o.cas_u64 s a sync.POISONED_U64 false
    ok (.done (.Err abi.EBUSY,v))
  | .MarkWaiters a b =>
    let (_,v) ← o.cas_u64 s a b false
    ok (.cont (j,v))
  | .Yield => do let z ← o.yield_now s; ok (.cont (j,z))
  | .Sleep lo ns =>
    let (yes,v) ← o.futex_wait s lo ns
    if yes then ok (.cont (j,v)) else do let z ← o.yield_now v; ok (.cont (j,z))
  | .Fail err => ok (.done (.Err err,s))

theorem lock_data (o : sync.MutexOs S) (s v z : S) (p t : U32) (d : Usize) (w : U64)
    (r j : Iter) (e : Option Usize) (m : sync.MutexStep)
    (hn : advance r = ok (some r.start,j))
    (hl : o.load s = ok (w,v)) (clean : UScalar.cast .U32 w ≠ sync.POISONED)
    (he : (if r.start < sync.YIELD_LIMIT then ok (v,none)
      else do let (a,b) ← o.elapsed v; ok (b,a)) = ok (z,e))
    (hs : sync.mutex_step w p t r.start e d = ok m) :
    sync.lock_ops_loop.body o p t d r s = action o z j m := by
  unfold advance at hn
  simp! only [sync.lock_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,hl,lift,clean,ite_false,he,hs]
  cases m <;> rfl

theorem unlock_data (o : sync.MutexOs S) (s v : S) (w : U64) (b : Bool)
    (swap : o.swap s 0#u64 = ok (w,v)) (wake : sync.needs_wake (UScalar.cast .U32 w) = ok b) :
    sync.unlock_ops o s = if b then o.futex_wake v else ok v := by
  simp! only [sync.unlock_ops,swap,lift,bind_ok,wake]

theorem finish_data (o : sync.GateOs S) (s : S) (drain keep : Bool) (p word : U32)
    (h : sync.gate_release drain keep p = ok word) :
    sync.gate_finish_ops o s drain keep p = o.store s word := by
  rw [sync.gate_finish_ops,h,bind_ok]

theorem gate_data (o : sync.GateOs S) (s v : S) (p w : U32) (r j : Iter) (m : sync.GateAcquire)
    (hn : advance r = ok (some r.start,j)) (load : o.load s = ok (w,v))
    (step : sync.gate_acquire w p = ok m) :
    sync.gate_acquire_ops_loop.body o p r s =
      (match m with
      | .Busy => ok (.done (.Err abi.EBUSY,v))
      | .TryClaim a b reset drain => do
        let (yes,z) ← o.cas_u32 v a b
        if yes then ok (.done (.Ok (reset,drain),z)) else ok (.cont (j,z))) := by
  unfold advance at hn
  simp! only [sync.gate_acquire_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,load,step]
  cases m <;> rfl

theorem gate_total (w p : U32) : Total (sync.gate_acquire w p) := by
  by_cases bad : p = 0#u32 ∨ sync.MAX_PID.val < p.val
  · exact ⟨_,(gate_acquire_spec w p).1 bad⟩
  push Not at bad
  obtain ⟨a,h,_⟩ := (encode_owner_spec p false false).2 (by scalar_tac) bad.2
  unfold Total sync.gate_acquire
  simp only [h,bind_ok,u32_shr2_eq,lift]
  split <;> repeat' first | split | exact ⟨_,rfl⟩

theorem gate_bound (o : sync.GateOs S) (s : S) (p : U32)
    (load : ∀ u, Total (o.load u)) (cas : ∀ u a b, Total (o.cas_u32 u a b)) :
    Bounded (fun x : Iter × S => sync.gate_acquire_ops_loop.body o p x.1 x.2)
      (first sync.GATE_MAX_RETRIES,s) sync.GATE_MAX_RETRIES.val (sync.gate_acquire_ops o s p) := by
  apply bounded (fun x => remaining x.1) _ (first sync.GATE_MAX_RETRIES,s)
  rintro ⟨r,u⟩
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    obtain ⟨⟨w,v⟩,hl⟩ := load u
    obtain ⟨m,hm⟩ := gate_total w p
    simp only [gate_data o u v p w _ _ m hn hl hm]
    cases m with
    | Busy => exact ⟨_,rfl,by simp⟩
    | TryClaim a b reset drain =>
      obtain ⟨⟨c,z⟩,hc⟩ := cas v a b
      simp! only [hc,bind_ok]
      cases c <;> exact ⟨_,rfl,by simp [dec]⟩
  · unfold advance at hn
    simp! only [sync.gate_acquire_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok]
    exact ⟨_,rfl,by simp⟩

theorem event_signal (o : sync.EventOs S) (s v : S) (slice n : Usize) (w : U32)
    (r j : Iter) (hn : advance r = ok (some r.start,j))
    (hl : o.signaled s = ok (w,v)) (on : w ≠ 0#u32) :
    sync.event_wait_ops_loop.body o slice n r s = ok (.done v) := by
  unfold advance at hn
  simp! only [sync.event_wait_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,hl,bne_iff_ne]
  simp [on]

theorem event_data (o : sync.EventOs S) (s v z : S) (slice n : Usize) (alive : Bool)
    (r j : Iter) (hn : advance r = ok (some r.start,j))
    (hl : o.signaled s = ok (0#u32,v))
    (ha : (if r.start = 0#usize then ok (v,true)
      else do let (a,b) ← o.writer_alive v; ok (b,a)) = ok (z,alive)) :
    sync.event_wait_ops_loop.body o slice n r s =
      if alive = true ∧ r.start.val < n.val then
        (do let x ← o.wait z slice; ok (cont (j,x)))
      else ok (.done z) := by
  unfold advance at hn
  simp! [sync.event_wait_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,hl,ha,event_should_wait_spec]

theorem event_bound (o : sync.EventOs S) (s : S) (slice n : Usize)
    (load : ∀ u, Total (o.signaled u)) (alive : ∀ u, Total (o.writer_alive u))
    (wait : ∀ u, Total (o.wait u slice)) :
    Bounded (fun x : Iter × S => sync.event_wait_ops_loop.body o slice n x.1 x.2)
      (first n,s) n.val (sync.event_wait_ops o s slice n) := by
  apply bounded (fun x => remaining x.1) _ (first n,s)
  rintro ⟨r,u⟩
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    obtain ⟨⟨w,v⟩,hl⟩ := load u
    by_cases hw : w = 0#u32
    · subst w
      have test : Total (if r.start = 0#usize then ok (v,true)
          else do let (a,b) ← o.writer_alive v; ok (b,a)) := by
        obtain ⟨⟨a,b⟩,he⟩ := alive v
        split <;> simp [Total,he]
      obtain ⟨⟨z,b⟩,ha⟩ := test
      obtain ⟨v',hw⟩ := wait z
      simp only [event_data o u v z slice n b _ _ hn hl ha,hw,bind_ok]
      by_cases hb : b = true ∧ r.start.val < n.val
      · simp only [hb]; exact ⟨_,rfl,by simp [dec]⟩
      · simp only [hb,ite_false]; exact ⟨_,rfl,by simp⟩
    · exact ⟨_,event_signal o u v slice n w _ _ hn hl hw,by simp⟩
  · unfold advance at hn
    simp! only [sync.event_wait_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok]
    exact ⟨_,rfl,by simp⟩

theorem poll_data (o : sync.PollOs S) (s v : S) (d n : Usize) (r j : Iter)
    (res : core.result.Result Bool I32) (hn : advance r = ok (some r.start,j))
    (check : o.check s = ok (res,v)) :
    sync.wait_until_ops_loop.body o d n r s =
      (match res with
      | .Err e => ok (.done (.Err e,v))
      | .Ok true => ok (.done (.Ok (),v))
      | .Ok false => do
        let (time,z) ← o.now v
        let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch time
        match cf with
        | .Continue now =>
          let b ← sync.poll_should_continue r.start n now d
          if b then
            let y ← o.yield_now z
            ok (.cont (j,y))
          else ok (.done (.Err abi.EBUSY,z))
        | .Break err =>
          let e ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            Unit (core.convert.From.Blanket I32) err
          ok (.done (e,z))) := by
  unfold advance at hn
  simp! only [sync.wait_until_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,check]
  rcases res with (_|_) | _ <;> simp! [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
  rfl

theorem poll_bound (o : sync.PollOs S) (s : S) (d n : Usize)
    (check : ∀ u, Total (o.check u)) (now : ∀ u, Total (o.now u))
    (yieldOp : ∀ u, Total (o.yield_now u)) :
    Bounded (fun x : Iter × S => sync.wait_until_ops_loop.body o d n x.1 x.2)
      (first n,s) n.val (sync.wait_until_ops o s d n) := by
  apply bounded (fun x => remaining x.1) _ (first n,s)
  rintro ⟨r,u⟩
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    obtain ⟨⟨res,v⟩,hc⟩ := check u
    simp only [poll_data o u v d n _ _ res hn hc]
    rcases res with (_|_) | err
    · obtain ⟨⟨time,z⟩,ht⟩ := now v
      obtain ⟨z',hy⟩ := yieldOp z
      cases time with
      | Err =>
        simp! [ht,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
      | Ok t =>
        simp! [ht,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
          poll_should_continue_spec,hy]
        split <;> simp [dec]
    · exact ⟨_,rfl,by simp⟩
    · exact ⟨_,rfl,by simp⟩
  · unfold advance at hn
    simp! only [sync.wait_until_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok]
    exact ⟨_,rfl,by simp⟩

theorem decrement_data (o : sync.DepthOs S) (s : S) (current : Usize) (r j : Iter)
    (hn : advance r = ok (some r.start,j)) :
    sync.decrement_ops_loop.body o r s current = (do
      let step ← return_stack.release_step current
      match step with
      | none => ok (.done s)
      | some next =>
        let (result,v) ← o.cas_depth s current next
        match result with
        | .Ok _ => ok (.done v)
        | .Err observed => ok (.cont (j,v,observed))) := by
  unfold advance at hn
  simp! only [sync.decrement_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok]
  rfl

theorem decrement_bound (o : sync.DepthOs S) (s : S) (current : Usize)
    (cas : ∀ u a b, Total (o.cas_depth u a b)) :
    Bounded (fun (r,u,d) => sync.decrement_ops_loop.body o r u d)
      (first sync.DEPTH_MAX_RETRIES,s,current) sync.DEPTH_MAX_RETRIES.val
      (sync.decrement_ops o s current) := by
  apply bounded (fun x => remaining x.1) _ (first sync.DEPTH_MAX_RETRIES,s,current)
  rintro ⟨r,u,d⟩
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    simp only [decrement_data o u d _ _ hn]
    obtain ⟨stop,step⟩ := Retention.release_spec d
    by_cases bad : d.val = 0 ∨ 22 < d.val
    · rw [stop.mpr bad,bind_ok]
      exact ⟨_,rfl,by simp⟩
    obtain ⟨next,hs,_⟩ := step (by omega) (by omega)
    obtain ⟨⟨result,v⟩,hc⟩ := cas u d next
    simp! only [hs,bind_ok,hc]
    cases result <;> exact ⟨_,rfl,by simp [dec]⟩
  · unfold advance at hn
    simp! only [sync.decrement_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
      hn,bind_ok]
    exact ⟨_,rfl,by simp⟩

theorem depth_zero (o : sync.DepthOs S) (s : S)
    (hz : return_stack.release_step 0#usize = ok none) :
    sync.decrement_ops o s 0#usize = ok s := by
  obtain ⟨j,h⟩ := first_next sync.DEPTH_MAX_RETRIES (by unfold sync.DEPTH_MAX_RETRIES; decide)
  unfold advance first at h
  rw [sync.decrement_ops,sync.decrement_ops_loop,loop]
  simp! only [sync.decrement_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    h,bind_ok,hz]

theorem lock_reentry {f p w owners t} (trace : MutexTrace f p w owners)
    (mem : (p,t) ∈ owners) (o : sync.MutexOs S) (s v : S) (d : Usize)
    (hl : o.load s = ok (w,v)) :
    sync.lock_ops o s p t d = ok (.Err abi.EBUSY,v) := by
  apply lock_failure o s v p t d w hl _ (mutex_trace_reentry_fails_immediately trace mem _ _)
  cases mutex_invariant trace with
  | free | inherited => simp at mem
  | held hp ht enc => exact (held_word hp ht enc).2.2.1


theorem gate_busy (o : sync.GateOs S) (s v : S) (p w : U32)
    (hl : o.load s = ok (w,v)) (busy : sync.gate_acquire w p = ok .Busy) :
    sync.gate_acquire_ops o s p = ok (.Err abi.EBUSY,v) := by
  obtain ⟨j,hn⟩ := first_next sync.GATE_MAX_RETRIES (by unfold sync.GATE_MAX_RETRIES; decide)
  have h := gate_data o s v p w (first sync.GATE_MAX_RETRIES) j .Busy hn hl busy
  unfold first at h
  rw [sync.gate_acquire_ops,sync.gate_acquire_ops_loop,loop]
  simp! only [h,bind_ok]

theorem first_wait (o : sync.EventOs S) (s v : S) (ns n : Usize) (j : Iter)
    (hn : advance (first n) = ok (some 0#usize,j)) (pos : 0 < n.val)
    (hl : o.signaled s = ok (0#u32,v)) :
    sync.event_wait_ops_loop.body o ns n (first n) s =
      (do let z ← o.wait v ns; ok (cont (j,z))) := by
  rw [event_data o s v v ns n true _ _ hn hl (by simp)]
  exact ite_eq_left ⟨rfl,pos⟩

theorem poll_clock (o : sync.PollOs S) (s v z : S) (d n t : Usize) (r j : Iter)
    (hn : advance r = ok (some r.start,j))
    (hc : o.check s = ok (.Ok false,v)) (ht : o.now v = ok (.Ok t,z))
    (stop : sync.poll_should_continue r.start n t d = ok false) :
    sync.wait_until_ops_loop.body o d n r s = ok (.done (.Err abi.EBUSY,z)) := by
  rw [poll_data o s v d n r j _ hn hc]
  simp! [ht,stop,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

-- Any outstanding guard identifies the exact word copied at fork,
-- including both low flags after concurrent waiter publication.
theorem held_encoding {f p w owners t} (trace : MutexTrace f p w owners)
    (mem : (p,t) ∈ owners) :
    ∃ wait dirty, ValidPid p ∧ t ≠ 0#u32 ∧
      sync.encode_mutex p t wait dirty = ok (.Some w) := by
  cases mutex_invariant trace with
  | free | inherited => simp at mem
  | held hp ht enc =>
    simp at mem
    subst_vars
    exact ⟨_,_,hp,ht,enc⟩

end inline_hook_core.Sync
