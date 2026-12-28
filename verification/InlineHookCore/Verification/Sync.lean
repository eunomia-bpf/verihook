import InlineHookCore.Verification.Boundary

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

theorem mutex_step_total (word : U64) (my_pid my_tid : U32) (attempt : Usize)
    (elapsed_ns : core.option.Option Usize) (timeout_ns : Usize) :
    ∃ step, sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok step := by
  unfold sync.mutex_step
  by_cases hp0 : my_pid = 0#u32
  · simp only [hp0, ite_true]; exact ⟨_, rfl⟩
  simp only [hp0, ite_false]
  by_cases hpgt : my_pid > sync.MAX_PID
  · simp only [hpgt, ite_true]; exact ⟨_, rfl⟩
  simp only [hpgt, ite_false]
  by_cases htid : my_tid = 0#u32
  · rw [(encode_mutex_spec my_pid my_tid false false).1 (.inr (.inr htid)), bind_ok]
    exact ⟨_, rfl⟩
  have hpos : 0 < my_pid.val := by scalar_tac
  have hle : my_pid.val ≤ sync.MAX_PID.val := by scalar_tac
  obtain ⟨fresh, hfresh, _⟩ := (encode_mutex_spec my_pid my_tid false false).2 hpos hle htid
  rw [hfresh, bind_ok]
  simp only [lift, bind_ok]
  by_cases hpois64 : word = sync.POISONED_U64
  · simp only [hpois64, ite_true]; exact ⟨_, rfl⟩
  simp only [hpois64, ite_false]
  by_cases hpois32 : UScalar.cast .U32 word = sync.POISONED
  · simp only [hpois32, ite_true]; exact ⟨_, rfl⟩
  simp only [hpois32, ite_false]
  by_cases hzero : word = 0#u64
  · simp only [hzero, ite_true]; exact ⟨_, rfl⟩
  simp only [hzero, ite_false, u32_shr2_eq, bind_ok]
  by_cases hdiff : ((UScalar.mk (ty := .U32) ((UScalar.cast .U32 word).bv >>> 2)) != my_pid) = true
  · simp only [hdiff, ite_true]
    by_cases hd : (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = true
    · simp only [hd, ite_true]; exact ⟨_, rfl⟩
    · simp only [hd]; exact ⟨_, rfl⟩
  simp only [hdiff, u64_shr32_eq, bind_ok]
  by_cases hre : UScalar.cast .U32 (UScalar.mk (ty := .U64) (word.bv >>> 32)) = my_tid
  · simp only [hre, ite_true]; exact ⟨_, rfl⟩
  simp only [hre, ite_false]
  by_cases hmax : attempt >= sync.MAX_CONTROL_ATTEMPTS
  · simp only [hmax, ite_true]; exact ⟨_, rfl⟩
  simp only [hmax, ite_false]
  by_cases hyield : attempt < sync.YIELD_LIMIT
  · simp only [hyield, ite_true]; exact ⟨_, rfl⟩
  simp only [hyield, ite_false]
  cases elapsed_ns with
  | none =>
    by_cases hfb : attempt >= sync.FALLBACK_ITERS
    · simp only [hfb, ite_true]; exact ⟨_, rfl⟩
    simp only [hfb, ite_false]
    by_cases hw : (UScalar.cast .U32 word) &&& sync.WAITERS = 0#u32
    · simp only [hw, ite_true]; exact ⟨_, rfl⟩
    · simp only [hw, ite_false]
      split_ifs <;> exact ⟨_, rfl⟩
  | some elapsed =>
    by_cases hexp : elapsed >= timeout_ns
    · simp only [hexp, ite_true]; exact ⟨_, rfl⟩
    simp only [hexp, ite_false]
    have hlt : elapsed.val < timeout_ns.val := by
      have : ¬ timeout_ns.val ≤ elapsed.val := by simpa [GE.ge] using hexp
      omega
    obtain ⟨rem, hrem, _⟩ := usize_sub_ok timeout_ns elapsed (by omega)
    rw [hrem, bind_ok]
    by_cases hw : (UScalar.cast .U32 word) &&& sync.WAITERS = 0#u32
    · simp only [hw, ite_true]; exact ⟨_, rfl⟩
    · simp only [hw, ite_false]
      split_ifs <;> exact ⟨_, rfl⟩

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
    (word = sync.POISONED → sync.gate_acquire word my_pid = ok .Busy) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → word = 0#u32 →
      ∃ fresh, sync.encode_owner my_pid false false = ok (.Some fresh) ∧
        sync.gate_acquire word my_pid = ok (.TryClaim 0#u32 fresh false)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u32 → word ≠ sync.POISONED →
      word >>> 2#i32 = ok my_pid →
      sync.gate_acquire word my_pid = ok .Busy) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u32 → word ≠ sync.POISONED →
      ∀ hp, word >>> 2#i32 = ok hp → hp ≠ my_pid →
      ∃ fresh, sync.encode_owner my_pid false false = ok (.Some fresh) ∧
        sync.gate_acquire word my_pid = ok (.TryClaim word fresh true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hbad
    unfold sync.gate_acquire
    rw [(encode_owner_spec my_pid false false).1 hbad, bind_ok]
  · intro hpois
    subst hpois
    unfold sync.gate_acquire
    by_cases hbad : my_pid = 0#u32 ∨ sync.MAX_PID.val < my_pid.val
    · rw [(encode_owner_spec my_pid false false).1 hbad, bind_ok]
    · have hpos : 0 < my_pid.val := by
        have hne : my_pid ≠ 0#u32 := fun h => hbad (.inl h)
        scalar_tac
      obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos (by omega)
      simp [hfresh]
  · intro hpos hle hzero
    subst hzero
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    refine ⟨fresh, hfresh, ?_⟩
    unfold sync.gate_acquire
    simp [hfresh, zero_ne_poisoned]
  · intro hpos hle hnz hnp hhp
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    unfold sync.gate_acquire
    simp [hfresh, hnz, hnp, hhp]
  · intro hpos hle hnz hnp hp hhp hdiff
    obtain ⟨fresh, hfresh, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    refine ⟨fresh, hfresh, ?_⟩
    unfold sync.gate_acquire
    simp only [hfresh, bind_ok, ite_eq_right hnp, ite_eq_right hnz, hhp, ite_eq_right hdiff]

theorem gate_release_spec (poison keep_lock : Bool) (my_pid : U32) :
    (poison = true → sync.gate_release poison keep_lock my_pid = ok sync.POISONED) ∧
    (poison = false → keep_lock = false → sync.gate_release poison keep_lock my_pid = ok 0#u32) ∧
    (poison = false → keep_lock = true → 0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      ∃ owner, sync.encode_owner my_pid false false = ok (.Some owner) ∧
        owner ≠ 0#u32 ∧ owner ≠ sync.POISONED ∧
        sync.gate_release poison keep_lock my_pid = ok owner) ∧
    (poison = false → keep_lock = true → (my_pid = 0#u32 ∨ sync.MAX_PID.val < my_pid.val) →
      sync.gate_release poison keep_lock my_pid = ok sync.POISONED) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp; subst hp; simp [sync.gate_release]
  · intro hp hk; subst hp; subst hk; simp [sync.gate_release]
  · intro hp hk hpos hle
    subst hp; subst hk
    obtain ⟨owner, hown, hnz, hnp, _⟩ := (encode_owner_spec my_pid false false).2 hpos hle
    exact ⟨owner, hown, hnz, hnp, by simp [sync.gate_release, hown]⟩
  · intro hp hk hbad
    subst hp; subst hk
    simp [sync.gate_release, (encode_owner_spec my_pid false false).1 hbad]

theorem event_should_wait_spec (signaled : U32) (waits max_waits fallback_waits : Usize)
    (elapsed_ns : core.option.Option Usize) (timeout_ns : Usize) :
    (signaled ≠ 0#u32 →
      sync.event_should_wait signaled waits max_waits fallback_waits elapsed_ns timeout_ns = ok false) ∧
    (max_waits.val ≤ waits.val →
      sync.event_should_wait signaled waits max_waits fallback_waits elapsed_ns timeout_ns = ok false) ∧
    (∀ e, elapsed_ns = .Some e → timeout_ns.val ≤ e.val →
      sync.event_should_wait signaled waits max_waits fallback_waits elapsed_ns timeout_ns = ok false) ∧
    (elapsed_ns = .None → fallback_waits.val ≤ waits.val →
      sync.event_should_wait signaled waits max_waits fallback_waits elapsed_ns timeout_ns = ok false) ∧
    (sync.event_should_wait signaled waits max_waits fallback_waits elapsed_ns timeout_ns = ok true →
      signaled = 0#u32 ∧ waits.val < max_waits.val ∧
      (∀ e, elapsed_ns = .Some e → e.val < timeout_ns.val) ∧
      (elapsed_ns = .None → waits.val < fallback_waits.val)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hs; simp [sync.event_should_wait, hs]
  · intro hw
    unfold sync.event_should_wait
    by_cases hs : signaled ≠ 0#u32
    · simp [hs]
    · have hge : waits >= max_waits := by scalar_tac
      simp [hs, hge]
  · intro e hel hto
    subst hel
    unfold sync.event_should_wait
    by_cases hs : signaled ≠ 0#u32
    · simp [hs]
    by_cases hw : waits >= max_waits
    · simp [hs, hw]
    have hnotlt : ¬ e < timeout_ns := by scalar_tac
    simp [hs, hw, hnotlt]
  · intro hnone hfb
    subst hnone
    unfold sync.event_should_wait
    by_cases hs : signaled ≠ 0#u32
    · simp [hs]
    by_cases hw : waits >= max_waits
    · simp [hs, hw]
    have hnotlt : ¬ waits < fallback_waits := by scalar_tac
    simp [hs, hw, hnotlt]
  · intro htrue
    unfold sync.event_should_wait at htrue
    split_ifs at htrue with hs hw
    · simp at htrue
    · simp at htrue
    · have hs0 : signaled = 0#u32 := by
        have hsv : signaled.val = 0 := by simpa using hs
        exact UScalar.eq_of_val_eq hsv
      have hwlt : waits.val < max_waits.val := by
        have : ¬ max_waits.val ≤ waits.val := by simpa [GE.ge] using hw
        omega
      refine ⟨hs0, hwlt, ?_, ?_⟩
      · intro e he
        subst he
        simp at htrue
        exact htrue
      · intro hnone
        subst hnone
        simp at htrue
        exact htrue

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

theorem budget_allows_spec (step limit : Usize) :
    sync.budget_allows step limit = ok (decide (step.val < limit.val)) := by
  unfold sync.budget_allows
  by_cases h : step < limit
  · have hv : step.val < limit.val := h
    simp [h, hv]
  · have hv : ¬ step.val < limit.val := h
    simp [h, hv]

end inline_hook_core.Sync
