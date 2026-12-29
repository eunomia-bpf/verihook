import InlineHookCore.Verification.ProofObligations

namespace inline_hook_core
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace StackArgs

set_option maxHeartbeats 1200000

/-- Well-formedness invariant maintained at every abstract state in `stack_args`:
    * `sp ≤ 0` (stack pointer never rises above entry `SP = 0`),
    * `fp ≤ 0 ∨ fp = 1 ∨ fp = 2` (known stack offset, opaque caller/synthetic FP, or proven non-stack),
    * `saved = 0 ∨ saved ≤ -8` (either no saved caller-FP slot, or a full 8-byte slot `[saved, saved + 8) ⊆ (-∞, 0)`). -/
def StWf (st : stack_args.St) : Prop :=
  st.sp.val ≤ 0 ∧
  (st.fp.val ≤ 0 ∨ st.fp = 1#i32 ∨ st.fp = 2#i32) ∧
  (st.saved = 0#i32 ∨ st.saved.val ≤ -8)

private theorem opt_try_none {α : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option α) =
      ok (core.ops.control_flow.ControlFlow.Break (none : Option core.convert.Infallible)) := rfl

private theorem opt_try_some {α : Type} (v : α) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

private theorem opt_from_res {α : Type} :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual α
      (none : Option core.convert.Infallible) = ok none := by
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

macro "ok_cases" h:ident : tactic => `(tactic| (
  simp only [ok.injEq] at $h:ident
  cases $h:ident))

private theorem option_cases {α : Type} (o : Option α) : o = none ∨ ∃ v, o = some v := by
  cases o <;> simp

private theorem ite_eq_ok {α : Type} {c : Prop} [Decidable c] {a b : RustM α} {r : α}
    (h : (if c then a else b) = ok r) : (c ∧ a = ok r) ∨ (¬c ∧ b = ok r) := by
  by_cases hc : c
  · simp [hc] at h; exact Or.inl ⟨hc, h⟩
  · simp [hc] at h; exact Or.inr ⟨hc, h⟩

macro "opt_step" o:ident ho:ident h:ident : tactic => `(tactic| (
  obtain ⟨val_opt, $ho, $h⟩ := unbind $h
  rcases option_cases val_opt with h_none | ⟨$o, h_some⟩
  · rw [h_none] at $h:ident
    simp only [opt_try_none, bind_ok, opt_from_res] at $h:ident
    ok_cases $h
  rw [h_some] at $ho:ident $h:ident
  simp only [opt_try_some, bind_ok] at $h:ident))

private theorem i32_checked_add_some {a b c : I32}
    (h : core.num.I32.checked_add a b = ok (some c)) :
    c.val = a.val + b.val := by
  simp [core.num.I32.checked_add, core.num.I32.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_i32, IScalar.overflowing_add] at h
  split at h
  · ok_cases h
  · rename_i hno
    ok_cases h
    exact BitVec.toInt_add_of_not_saddOverflow (x := a.bv) (y := b.bv) hno

private theorem i32_checked_sub_some {a b c : I32}
    (h : core.num.I32.checked_sub a b = ok (some c)) :
    c.val = a.val - b.val := by
  simp [core.num.I32.checked_sub, core.num.I32.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_i32, ioverflowing_sub] at h
  split at h
  · ok_cases h
  · rename_i hno
    ok_cases h
    change (BitVec.ofInt 32 (a.val - b.val)).toInt = a.val - b.val
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

private theorem usize_checked_add_some {a b c : Usize}
    (h : core.num.Usize.checked_add a b = ok (some c)) :
    c.val = a.val + b.val := by
  simp only [core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, bind_ok] at h
  have heq := UScalar.overflowing_add_eq a b
  cases hpair : UScalar.overflowing_add a b with
  | mk r ov =>
    rw [hpair] at h heq
    simp at h heq
    split at h
    · ok_cases h
    · rename_i hov
      ok_cases h
      split at heq
      · exact (hov heq.2).elim
      · exact heq.1

private theorem opt_u8_eq_spec (a b : Option U8) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.U8.Insts.CoreCmpPartialEqU8 a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U8.Insts.CoreCmpPartialEqU8]
  · rename_i x y; by_cases h : x = y <;> simp [h]

private theorem opt_i32_eq_spec (a b : Option I32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.I32.Insts.CoreCmpPartialEqI32 a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.I32.Insts.CoreCmpPartialEqI32]
  · rename_i x y; by_cases h : x = y <;> simp [h]

private theorem opt_i32_ne_spec (a b : Option I32) :
    core.cmp.PartialEq.ne.default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.I32.Insts.CoreCmpPartialEqI32) a b =
    ok (decide (a ≠ b)) := by
  simp only [core.cmp.PartialEq.ne.default, opt_i32_eq_spec, bind_ok]
  cases Decidable.em (a = b) with
  | inl heq => simp [heq]
  | inr hne => simp [hne]

private theorem opt_u32_eq_spec (a b : Option U32) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.U32.Insts.CoreCmpPartialEqU32 a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.U32.Insts.CoreCmpPartialEqU32]
  · rename_i x y; by_cases h : x = y <;> simp [h]

private theorem slice_get_u8_some {b : Slice U8} {i : Usize} {v : U8}
    (h : core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) b i = ok (some v)) :
    i.val < b.length := by
  simp only [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, bind_ok] at h
  split at h
  · scalar_tac
  · ok_cases h

private theorem slice_range_from_some {b : Slice U8} {p : Usize} {t : Slice U8}
    (h : core.slice.Slice.get
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      b { start := p } = ok (some t)) :
    p.val ≤ b.length ∧ t.length = b.length - p.val := by
  simp only [core.slice.Slice.get,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, bind_ok] at h
  split at h
  · rename_i hle
    simp only [rust_primitives.slice.slice_slice, Slice.subslice] at h
    split at h
    · simp only [bind_ok] at h
      ok_cases h
      refine ⟨by scalar_tac, ?_⟩
      have hbl : b.len.val = b.length := by scalar_tac
      simp [List.slice, hbl]
    · simp at h
  · ok_cases h

private theorem i32_add_ok (x y : I32) (hlo : I32.min ≤ x.val + y.val) (hhi : x.val + y.val ≤ I32.max) :
    ∃ z : I32, (x + y) = ok z ∧ z.val = x.val + y.val := by
  refine ⟨⟨BitVec.ofInt 32 (x.val + y.val)⟩, ?_, ?_⟩
  · change IScalar.add x y = _
    unfold IScalar.add IScalar.tryMk IScalar.tryMkOpt RustM.ofOption
    split_ifs with hc
    · exact congrArg ok (IScalar.eq_of_val_eq (by
        change (BitVec.ofInt 32 (x.val + y.val)).toInt = (BitVec.ofInt 32 (x.val + y.val)).toInt
        rfl))
    · exfalso; apply hc; scalar_tac
  · change (BitVec.ofInt 32 (x.val + y.val)).toInt = x.val + y.val
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> scalar_tac

private theorem i32_shl_u32_ok (a : I32) (s : U32) (r : I32)
    (hs : s.val < 32) (hb : a.bv <<< s.val = r.bv) :
    (a <<< s) = ok r := by
  change IScalar.shiftLeft_UScalar a s = ok r
  simp [IScalar.shiftLeft_UScalar, IScalar.shiftLeft, hs]
  exact IScalar.eq_of_val_eq (congrArg BitVec.toInt hb)

private theorem i32_div_const_ok (a b r : I32) (hb : b.val ≠ 0)
    (hno : ¬(a.val = IScalar.min .I32 ∧ b.val = -1)) (heq : a.bv.sdiv b.bv = r.bv) :
    (a / b) = ok r := by
  change IScalar.div a b = ok r
  unfold IScalar.div
  have h1 : (b.val != 0) = true := by simp [hb]
  have h2 : ¬((decide (a.val = IScalar.min .I32) && decide (b.val = -1)) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hno
  rw [ite_eq_left h1, ite_eq_left h2]
  exact congrArg ok (IScalar.eq_of_val_eq (congrArg BitVec.toInt heq))

private theorem u32_shr_i32_val (a : U32) (s : I32) (r : U32)
    (h0 : 0 ≤ s.val) (h32 : s.val < 32) (hb : a.bv >>> s.val.toNat = r.bv) :
    (a >>> s) = ok r := by
  change UScalar.shiftRight_IScalar a s = ok r
  simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, h0, h32]
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hb)

private theorem u8_shr_i32_val (a : U8) (s : I32) (r : U8)
    (h0 : 0 ≤ s.val) (h8 : s.val < 8) (hb : a.bv >>> s.val.toNat = r.bv) :
    (a >>> s) = ok r := by
  change UScalar.shiftRight_IScalar a s = ok r
  simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, h0, h8]
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hb)

private theorem u8_shl_i32_val (a : U8) (s : I32) (r : U8)
    (h0 : 0 ≤ s.val) (h8 : s.val < 8) (hb : a.bv <<< s.val.toNat = r.bv) :
    (a <<< s) = ok r := by
  change UScalar.shiftLeft_IScalar a s = ok r
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0, h8]
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hb)

private theorem st_repeat_eq (N : Usize) (z : stack_args.St) (a : Array stack_args.St N)
    (h : core.array.repeat N stack_args.St.Insts.CoreCloneClone z = ok a) :
    a = Array.repeat N z := by
  have hspec := core.array.repeat_spec N stack_args.St.Insts.CoreCloneClone
    (fun y => by
      simp [stack_args.St.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.SPred.entails,
        Std.Do.wp, Std.Do.PredTrans.apply, Std.Do.PostCond.noThrow]) z
  rw [h] at hspec
  simpa [Std.Do.Triple, Std.Do.SPred.entails, Std.Do.wp, Std.Do.PredTrans.apply,
    Std.Do.PostCond.noThrow] using hspec

/-! ### 1. Core state helpers, intervals, and stack-memory access control -/

theorem with_sp_spec (st st' : stack_args.St) (v : Option I32)
    (h : stack_args.St.with_sp st v = ok (some st')) :
    ∃ sp, v = some sp ∧ sp.val ≤ 0 ∧ st' = { st with sp := sp } := by
  unfold stack_args.St.with_sp at h
  cases v with
  | none => ok_cases h
  | some sp =>
    dsimp only at h
    split at h
    · rename_i hle
      ok_cases h
      exact ⟨sp, rfl, by scalar_tac, rfl⟩
    · ok_cases h

theorem with_sp_wf (st st' : stack_args.St) (v : Option I32)
    (hwf : StWf st) (h : stack_args.St.with_sp st v = ok (some st')) :
    StWf st' ∧ st'.fp = st.fp ∧ st'.saved = st.saved ∧ st'.called = st.called ∧ st'.pos = st.pos := by
  obtain ⟨sp, _, hle, rfl⟩ := with_sp_spec st st' v h
  exact ⟨⟨hle, hwf.2.1, hwf.2.2⟩, rfl, rfl, rfl, rfl⟩

theorem with_fp_spec (st : stack_args.St) (fp : I32) :
    stack_args.St.with_fp st fp = ok { st with fp := fp } := by
  rfl

theorem overlap_iff (a_lo a_hi b_lo b_hi : I32) :
    stack_args.overlap a_lo a_hi b_lo b_hi = ok true ↔
    a_lo.val < b_hi.val ∧ b_lo.val < a_hi.val := by
  simp only [stack_args.overlap, ok.injEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

theorem hits_saved_spec (st : stack_args.St) (lo hi : I32) (hwf : StWf st) :
    ∃ b, stack_args.hits_saved st lo hi = ok b ∧
      (b = true ↔ lo.val < hi.val ∧ st.saved.val < 0 ∧
        lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val) := by
  unfold stack_args.hits_saved
  split
  · rename_i hcond
    have hlt : lo.val < hi.val ∧ st.saved.val < 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      scalar_tac
    have hsaved : st.saved.val ≤ -8 := by
      rcases hwf.2.2 with hz | hle
      · rw [hz] at hlt; scalar_tac
      · exact hle
    obtain ⟨s8, hs8, hs8val⟩ := i32_add_ok st.saved 8#i32 (by scalar_tac) (by scalar_tac)
    simp only [hs8, bind_ok, stack_args.overlap]
    refine ⟨(lo < s8) && (st.saved < hi), rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> scalar_tac
  · rename_i hcond
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro h
    apply hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by scalar_tac, by scalar_tac⟩

theorem range_ok_sound (base disp width min_off lo hi : I32)
    (h : stack_args.range_ok base disp width min_off = ok (some (lo, hi))) :
    0 < width.val ∧ lo.val = base.val + disp.val ∧ hi.val = lo.val + width.val ∧
    min_off.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0 := by
  unfold stack_args.range_ok at h
  opt_step v1 hv1 h
  have h1 := i32_checked_add_some hv1
  opt_step v2 hv2 h
  have h2 := i32_checked_add_some hv2
  split at h
  · rename_i hc
    ok_cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨by scalar_tac, h1, h2, by scalar_tac, by scalar_tac, by scalar_tac⟩
  · ok_cases h

theorem mem_access_sound (st : stack_args.St) (base index : Option U8)
    (disp width : I32) (sp_reg fp_reg : U8) (min_off : I32) (seg : Bool) (lo hi : I32)
    (h : stack_args.mem_access st base index disp width sp_reg fp_reg min_off seg =
      ok (some (lo, hi))) :
    0 < width.val ∧
    (∀ i, index = some i → i ≠ sp_reg ∧ (i = fp_reg → st.fp = 2#i32)) ∧
    (base = some sp_reg →
      seg = false ∧ index = none ∧
      lo.val = st.sp.val + disp.val ∧ hi.val = lo.val + width.val ∧
      min_off.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0) ∧
    (base = some fp_reg → base ≠ some sp_reg →
      (st.fp = 2#i32 ∧ lo = 0#i32 ∧ hi = 0#i32) ∨
      (seg = false ∧ index = none ∧ st.fp.val ≤ 0 ∧
        lo.val = st.fp.val + disp.val ∧ hi.val = lo.val + width.val ∧
        min_off.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0)) ∧
    ((lo = 0#i32 ∧ hi = 0#i32) ∨ (min_off.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0)) := by
  unfold stack_args.mem_access at h
  split at h
  · ok_cases h
  rename_i hw
  have hwpos : 0 < width.val := by scalar_tac
  cases index with
  | none =>
    simp only [bind_ok, opt_u8_eq_spec] at h
    split at h
    · rename_i hsp
      simp only [decide_eq_true_eq] at hsp
      split at h
      · ok_cases h
      · rename_i hseg
        have hr := range_ok_sound _ _ _ _ _ _ h
        simp only [Bool.or_false, Bool.not_eq_true] at hseg
        refine ⟨hwpos, (fun _ hi' => by cases hi'), (fun _ => ⟨hseg, rfl, hr.2⟩),
          (fun _ hne => (hne hsp).elim), Or.inr ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩⟩
    · rename_i hsp
      simp only [decide_eq_true_eq] at hsp
      split at h
      · rename_i hfp
        simp only [decide_eq_true_eq] at hfp
        split at h
        · rename_i hfp2
          ok_cases h
          exact ⟨hwpos, (fun _ hi' => by cases hi'), (fun h' => (hsp h').elim),
            (fun _ _ => Or.inl ⟨hfp2, rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
        · split at h
          · ok_cases h
          · rename_i hnot
            have hr := range_ok_sound _ _ _ _ _ _ h
            simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
            have hsegf : seg = false := by cases seg <;> simp_all
            refine ⟨hwpos, (fun _ hi' => by cases hi'), (fun h' => (hsp h').elim),
              (fun _ _ => Or.inr ⟨hsegf, rfl, by scalar_tac, hr.2⟩),
              Or.inr ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩⟩
      · rename_i hfp
        simp only [decide_eq_true_eq] at hfp
        ok_cases h
        exact ⟨hwpos, (fun _ hi' => by cases hi'), (fun h' => (hsp h').elim),
          (fun h' _ => (hfp h').elim), Or.inl ⟨rfl, rfl⟩⟩
  | some idx =>
    dsimp only at h
    split at h
    · ok_cases h
    rename_i hidx
    have hidx_ok : idx ≠ sp_reg ∧ (idx = fp_reg → st.fp = 2#i32) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_and,
        Classical.not_not] at hidx
      exact ⟨hidx.1, hidx.2⟩
    simp only [bind_ok, opt_u8_eq_spec] at h
    split at h
    · simp only [Bool.or_true, ite_true] at h; ok_cases h
    · rename_i hsp
      simp only [decide_eq_true_eq] at hsp
      split at h
      · rename_i hfp
        simp only [decide_eq_true_eq] at hfp
        split at h
        · rename_i hfp2
          ok_cases h
          refine ⟨hwpos, (fun i hi' => by cases hi'; exact hidx_ok),
            (fun h' => (hsp h').elim), (fun _ _ => Or.inl ⟨hfp2, rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
        · simp only [Bool.or_true, ite_true] at h; ok_cases h
      · rename_i hfp
        simp only [decide_eq_true_eq] at hfp
        ok_cases h
        refine ⟨hwpos, (fun i hi' => by cases hi'; exact hidx_ok),
          (fun h' => (hsp h').elim), (fun h' _ => (hfp h').elim), Or.inl ⟨rfl, rfl⟩⟩

theorem mem_load_sound (st st' : stack_args.St) (lo hi : I32) (is_fp full : Bool)
    (hwf : StWf st) (h : stack_args.mem_load st lo hi is_fp full = ok (some st')) :
    StWf st' ∧ st'.sp = st.sp ∧ st'.saved = st.saved ∧ st'.called = st.called ∧ st'.pos = st.pos ∧
    (is_fp = false → st' = st ∧
      (lo.val < hi.val → ¬(st.saved.val < 0 ∧ lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val))) ∧
    (is_fp = true → full = true ∧
      (lo.val < hi.val → st'.fp = 1#i32 ∧
        ((st.saved.val < 0 ∧ lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val) →
          lo = st.saved ∧ hi.val = lo.val + 8)) ∧
      (¬(lo.val < hi.val) → st'.fp = 2#i32)) := by
  unfold stack_args.mem_load at h
  split at h
  · rename_i hlt
    have hlt' : lo.val < hi.val := by scalar_tac
    obtain ⟨hit, hhit_eq, hhit_iff⟩ := hits_saved_spec st lo hi hwf
    rw [hhit_eq] at h
    simp only [bind_ok] at h
    cases is_fp with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · ok_cases h
      · rename_i hno
        ok_cases h
        have hnh : ¬(st.saved.val < 0 ∧ lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val) := by
          intro hc; exact hno (hhit_iff.mpr ⟨hlt', hc⟩)
        exact ⟨hwf, rfl, rfl, rfl, rfl, (fun _ => ⟨rfl, fun _ => hnh⟩), (fun hf => by cases hf)⟩
    | true =>
      simp only [ite_true] at h
      obtain ⟨o, ho, h⟩ := unbind h
      simp only [opt_i32_ne_spec, bind_ok] at h
      split at h
      · ok_cases h
      · rename_i hguard
        simp only [stack_args.St.with_fp, bind_ok] at h
        ok_cases h
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
          decide_eq_true_eq, not_or, not_and] at hguard
        have hfull : full = true := by cases full <;> simp_all
        refine ⟨⟨hwf.1, Or.inr (Or.inl rfl), hwf.2.2⟩, rfl, rfl, rfl, rfl,
          (fun hf => by cases hf),
          (fun _ => ⟨hfull, fun _ => ⟨rfl, fun hhit => ?_⟩, fun hn => (hn hlt').elim⟩)⟩
        have hht : hit = true := hhit_iff.mpr ⟨hlt', hhit⟩
        have hspec := hguard.2 hht
        have hlo : lo = st.saved := Classical.byContradiction hspec.1
        have ho_eq : o = some hi := Classical.byContradiction hspec.2
        rw [ho_eq] at ho
        exact ⟨hlo, i32_checked_add_some ho⟩
  · rename_i hge
    have hge' : ¬(lo.val < hi.val) := by scalar_tac
    cases is_fp with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      ok_cases h
      exact ⟨hwf, rfl, rfl, rfl, rfl, (fun _ => ⟨rfl, fun hl => (hge' hl).elim⟩), (fun hf => by cases hf)⟩
    | true =>
      simp only [ite_true] at h
      split at h
      · rename_i hfull
        simp only [stack_args.St.with_fp, bind_ok] at h
        ok_cases h
        exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, rfl, rfl,
          (fun hf => by cases hf), (fun _ => ⟨hfull, fun hl => (hge' hl).elim, fun _ => rfl⟩)⟩
      · ok_cases h

theorem mem_store_sound (st st' : stack_args.St) (lo hi : I32) (is_fp w8 : Bool)
    (hwf : StWf st) (hhi : lo.val < hi.val → hi.val ≤ 0)
    (h : stack_args.mem_store st lo hi is_fp w8 = ok (some st')) :
    StWf st' ∧ st'.sp = st.sp ∧ st'.fp = st.fp ∧ st'.called = st.called ∧ st'.pos = st.pos ∧
    (is_fp = true → st.fp ≠ 2#i32 →
      st.fp = 1#i32 ∧ w8 = true ∧ lo.val < hi.val ∧ hi.val = lo.val + 8 ∧
      (st.saved = 0#i32 ∨ st.saved = lo) ∧ st'.saved = lo) ∧
    ((is_fp = false ∨ st.fp = 2#i32) →
      (lo.val < hi.val ∧ st.saved.val < 0 ∧ lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val →
        lo.val ≤ st.saved.val ∧ st.saved.val + 8 ≤ hi.val ∧ st'.saved = 0#i32) ∧
      (¬(lo.val < hi.val ∧ st.saved.val < 0 ∧ lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val) →
        st'.saved = st.saved)) := by
  unfold stack_args.mem_store at h
  split at h
  · rename_i hfp
    have hfp_and : is_fp = true ∧ st.fp ≠ 2#i32 := by
      simp only [Bool.and_eq_true, bne_iff_ne] at hfp
      exact hfp
    obtain ⟨o, ho, h⟩ := unbind h
    simp only [opt_i32_eq_spec, bind_ok] at h
    split at h
    · rename_i hok
      ok_cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨hfp1, hw8⟩, hlt⟩, ho_eq⟩, hsav⟩ := hok
      rw [ho_eq] at ho
      have hadd := i32_checked_add_some ho
      have hhi0 := hhi (by scalar_tac)
      have hlo8 : lo.val ≤ -8 := by scalar_tac
      refine ⟨⟨hwf.1, hwf.2.1, Or.inr hlo8⟩, rfl, rfl, rfl, rfl,
        (fun _ _ => ⟨hfp1, hw8, by scalar_tac, hadd, hsav, rfl⟩), ?_⟩
      intro hdis
      rcases hdis with hf | hf
      · rw [hf] at hfp_and; cases hfp_and.1
      · exact (hfp_and.2 hf).elim
    · ok_cases h
  · rename_i hnotfp
    obtain ⟨hit, hhit_eq, hhit_iff⟩ := hits_saved_spec st lo hi hwf
    rw [hhit_eq] at h
    simp only [bind_ok] at h
    have hnot : ¬(is_fp = true ∧ st.fp ≠ 2#i32) := by
      intro ⟨h1, h2⟩; apply hnotfp; simp [h1, h2]
    split at h
    · rename_i hhit_t
      obtain ⟨s8, hs8, h⟩ := unbind h
      have hs8v := value I32.add_spec hs8
      split at h
      · rename_i hcov
        ok_cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        refine ⟨⟨hwf.1, hwf.2.1, Or.inl rfl⟩, rfl, rfl, rfl, rfl,
          (fun h1 h2 => (hnot ⟨h1, h2⟩).elim), ?_⟩
        intro _
        exact ⟨fun _ => ⟨by scalar_tac, by scalar_tac, rfl⟩,
          fun hno => (hno (hhit_iff.mp hhit_t)).elim⟩
      · ok_cases h
    · rename_i hhit_f
      ok_cases h
      refine ⟨hwf, rfl, rfl, rfl, rfl, (fun h1 h2 => (hnot ⟨h1, h2⟩).elim), ?_⟩
      intro _
      exact ⟨fun hov => (hhit_f (hhit_iff.mpr hov)).elim, fun _ => rfl⟩

def byteAt (b : Slice U8) (i : Usize) (v : U8) : Prop :=
  core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8) b i = ok (some v)

def littleWord (a b c d : U8) : BitVec 32 :=
  a.bv.zeroExtend 32 ||| (b.bv.zeroExtend 32 <<< 8) |||
    (c.bv.zeroExtend 32 <<< 16) ||| (d.bv.zeroExtend 32 <<< 24)

theorem read_u32_spec (b : Slice U8) (off : Usize) (v : U32)
    (h : stack_args.read_u32 b off = ok (some v)) :
    off.val + 4 ≤ b.length ∧ ∃ i j k a x y z,
      i.val = off.val + 1 ∧ j.val = off.val + 2 ∧ k.val = off.val + 3 ∧
      byteAt b off a ∧ byteAt b i x ∧ byteAt b j y ∧ byteAt b k z ∧
      v.bv = littleWord a x y z := by
  simp only [stack_args.read_u32, lift, bind_ok] at h
  opt_step v0 hv0 h
  opt_step i1 hi1 h
  opt_step v1 hv1 h
  opt_step i2 hi2 h
  opt_step v2 hv2 h
  opt_step i3 hi3 h
  opt_step v3 hv3 h
  have hsum := usize_checked_add_some hi3
  have hlt := slice_get_u8_some hv3
  have h1 := usize_checked_add_some hi1
  have h2 := usize_checked_add_some hi2
  refine ⟨by scalar_tac, i1, i2, i3, v0, v1, v2, v3, by scalar_tac, by scalar_tac, by scalar_tac,
    hv0, hv1, hv2, hv3, ?_⟩
  obtain ⟨_, hx, h⟩ := unbind h
  obtain ⟨_, hy, h⟩ := unbind h
  obtain ⟨_, hz, h⟩ := unbind h
  ok_cases h
  have shift (a : U32) (n : I32) (lo : 0 ≤ n.val) (hi : n.val < 32) :
      a <<< n = ok (UScalar.mk (ty := .U32) (a.bv <<< n.val.toNat)) := by
    change UScalar.shiftLeft_IScalar a n = _
    simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, lo, hi]
  rw [shift _ _ (by decide) (by decide)] at hx hy hz
  ok_cases hx
  ok_cases hy
  ok_cases hz
  rfl

/-! ### 2. x86-64 predicate specs, access width, SIB, LEA, MOV, and transfer soundness -/

def x86Group (op : U8) : Bool :=
  decide (
    op ∈ [128#u8,129#u8,131#u8,192#u8,193#u8,198#u8,199#u8] ∨
    (208#u8 ≤ op ∧ op ≤ 211#u8) ∨ op ∈ [246#u8,247#u8,254#u8])

theorem is_x86_grp_spec (op : U8) :
    stack_args.is_x86_grp op = ok (x86Group op) := by
  simp [x86Group, stack_args.is_x86_grp, Bool.or_assoc]

def x86Vector (op : U8) : Bool :=
  decide (
    (16#u8 ≤ op ∧ op ≤ 24#u8) ∨ op ∈ [40#u8,41#u8,43#u8,46#u8,47#u8] ∨
    (81#u8 ≤ op ∧ op ≤ 109#u8) ∨ (111#u8 ≤ op ∧ op ≤ 118#u8) ∨
    op ∈ [127#u8,194#u8,198#u8] ∨ (208#u8 ≤ op ∧ op ≤ 214#u8) ∨ 216#u8 ≤ op)

theorem is_x86_vec_spec (op : U8) :
    stack_args.is_x86_vec op = ok (x86Vector op) := by
  simp [x86Vector, stack_args.is_x86_vec, Bool.or_assoc]

def x86Noop (op : U8) : Bool :=
  decide (
    op ∈ [144#u8,152#u8,153#u8,168#u8,169#u8,245#u8] ∨
    (248#u8 ≤ op ∧ op ≤ 253#u8) ∨ (op < 64#u8 ∧ (op &&& 7#u8) ∈ [4#u8,5#u8]))

theorem is_x86_noop_spec (op : U8) :
    stack_args.is_x86_noop op = ok (x86Noop op) := by
  simp [x86Noop, stack_args.is_x86_noop, lift, Bool.or_assoc]

def x86Byte (op : U8) : Bool :=
  decide (
    (op ≤ 63#u8 ∧ op &&& 1#u8 = 0#u8) ∨
    op ∈ [128#u8,132#u8,136#u8,138#u8,198#u8,246#u8,254#u8])

theorem is_x86_byte_op_spec (op : U8) :
    stack_args.is_x86_byte_op op = ok (x86Byte op) := by
  simp [x86Byte, stack_args.is_x86_byte_op, lift, Bool.or_assoc]

theorem x86_access_width_spec (map op rex : U8) (op16 : Bool) (vex : U8) :
    ∃ w, stack_args.x86_access_width map op rex op16 vex = ok w ∧
      0 ≤ w.val ∧ w.val ≤ 64 ∧
      (vex = 2#u8 → w = 64#i32) ∧
      (vex = 1#u8 → w = 32#i32) ∧
      (vex = 0#u8 → map = 1#u8 →
        (op = 174#u8 ∨ op = 163#u8 ∨ op = 171#u8 ∨ op = 178#u8 ∨
         op = 179#u8 ∨ op = 180#u8 ∨ op = 181#u8 ∨ op = 187#u8) → w = 0#i32) := by
  unfold stack_args.x86_access_width
  split
  · rename_i hv2
    exact ⟨64#i32, rfl, by decide, by decide, (fun _ => rfl),
      (fun hv1 => by rw [hv2] at hv1; cases hv1), (fun hv0 => by rw [hv2] at hv0; cases hv0)⟩
  · rename_i hv2
    split
    · rename_i hv1
      exact ⟨32#i32, rfl, by decide, by decide, (fun h2 => (hv2 h2).elim),
        (fun _ => rfl), (fun hv0 => by rw [hv1] at hv0; cases hv0)⟩
    · rename_i hv1
      simp only [lift, bind_ok]
      have hgpr : ∃ g : I32,
          (if (rex &&& 8#u8) != 0#u8 then ok 8#i32 else if op16 = true then ok 2#i32 else ok 4#i32) = ok g ∧
          0 ≤ g.val ∧ g.val ≤ 64 := by
        split_ifs
        · exact ⟨8#i32, rfl, by decide, by decide⟩
        · exact ⟨2#i32, rfl, by decide, by decide⟩
        · exact ⟨4#i32, rfl, by decide, by decide⟩
      obtain ⟨g, hg_eq, hg0, hg64⟩ := hgpr
      rw [hg_eq]
      simp only [bind_ok]
      split
      · rename_i hm0
        simp only [is_x86_byte_op_spec, bind_ok]
        split_ifs
        all_goals
          refine ⟨_, rfl, by scalar_tac, by scalar_tac, (fun h2 => (hv2 h2).elim),
            (fun h1 => (hv1 h1).elim), (fun _ hm1 => by rw [hm0] at hm1; cases hm1)⟩
      · rename_i hm0
        split
        · rename_i hm1
          split_ifs
          all_goals
            first
            | exact ⟨0#i32, rfl, by decide, by decide, (fun h2 => (hv2 h2).elim),
                (fun h1 => (hv1 h1).elim), (fun _ _ _ => rfl)⟩
            | refine ⟨_, rfl, by scalar_tac, by scalar_tac, (fun h2 => (hv2 h2).elim),
                (fun h1 => (hv1 h1).elim), (fun _ _ hop => by
                  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all)⟩
        · rename_i hm1
          exact ⟨16#i32, rfl, by decide, by decide, (fun h2 => (hv2 h2).elim),
            (fun h1 => (hv1 h1).elim), (fun _ hm => (hm1 hm).elim)⟩

def sibRegisters (md rmf rm sib rex : U8) : Option U8 × Option U8 :=
  let low := sib &&& 7#u8
  let base := low ||| (UScalar.mk ((rex &&& 1#u8).bv <<< 3) : U8)
  let index := ((UScalar.mk (sib.bv >>> 3) : U8) &&& 7#u8) |||
    (UScalar.mk ((rex &&& 2#u8).bv <<< 2) : U8)
  if md = 3#u8 then (none, none)
  else if rmf = 4#u8 then
    (if md = 0#u8 ∧ low = 5#u8 then none else some base,
     if index = 4#u8 then none else some index)
  else (if md = 0#u8 ∧ rmf = 5#u8 then none else some rm, none)

theorem x86_sib_spec (md rmf rm sib rex : U8) :
    stack_args.x86_sib md rmf rm sib rex = ok (sibRegisters md rmf rm sib rex) := by
  have hr := u8_shr_i32_val sib 3#i32 ⟨sib.bv >>> 3⟩ (by decide) (by decide) rfl
  have hb := u8_shl_i32_val (rex &&& 1#u8) 3#i32 ⟨(rex &&& 1#u8).bv <<< 3⟩ (by decide) (by decide) rfl
  have hi := u8_shl_i32_val (rex &&& 2#u8) 2#i32 ⟨(rex &&& 2#u8).bv <<< 2⟩ (by decide) (by decide) rfl
  simp [stack_args.x86_sib, sibRegisters, lift, hr, hb, hi]
  split_ifs <;> simp

theorem x86_lea_sound (st st' : stack_args.St) (reg : U8)
    (base index : Option U8) (disp : I32) (rw op16 : Bool)
    (hwf : StWf st)
    (h : stack_args.x86_lea st reg base index disp rw op16 = ok (some st')) :
    StWf st' ∧ st'.saved = st.saved ∧ st'.called = st.called ∧ st'.pos = st.pos ∧
    (reg ≠ 4#u8 → reg ≠ 5#u8 →
      base ≠ some 4#u8 ∧ index ≠ some 4#u8 ∧
      (st.fp ≠ 2#i32 → base ≠ some 5#u8 ∧ index ≠ some 5#u8)) := by
  unfold stack_args.x86_lea at h
  simp only [opt_u8_eq_spec, bind_ok] at h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hno_s, h⟩
  · -- uses_s = true
    cases index with
    | some _ =>
      simp only [bind_ok, Bool.or_true, ite_true] at h
      ok_cases h
    | none =>
      simp only [bind_ok, Bool.or_false] at h
      rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · opt_step v hv h
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          · rcases ite_eq_ok h with ⟨hr4, h⟩ | ⟨_, h⟩
            · obtain ⟨hwf', _, hs, hc, hp⟩ := with_sp_wf st st' (some v) hwf h
              exact ⟨hwf', hs, hc, hp, (fun hn4 _ => (hn4 hr4).elim)⟩
            · rcases ite_eq_ok h with ⟨hr5, h⟩ | ⟨_, h⟩
              · simp only [stack_args.St.with_fp, bind_ok] at h
                ok_cases h
                exact ⟨⟨hwf.1, Or.inl (by scalar_tac), hwf.2.2⟩, rfl, rfl, rfl,
                  (fun _ hn5 => (hn5 hr5).elim)⟩
              · ok_cases h
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · opt_step v hv h
            rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
            · ok_cases h
            · rcases ite_eq_ok h with ⟨hr4, h⟩ | ⟨_, h⟩
              · obtain ⟨hwf', _, hs, hc, hp⟩ := with_sp_wf st st' (some v) hwf h
                exact ⟨hwf', hs, hc, hp, (fun hn4 _ => (hn4 hr4).elim)⟩
              · rcases ite_eq_ok h with ⟨hr5, h⟩ | ⟨_, h⟩
                · simp only [stack_args.St.with_fp, bind_ok] at h
                  ok_cases h
                  exact ⟨⟨hwf.1, Or.inl (by scalar_tac), hwf.2.2⟩, rfl, rfl, rfl,
                    (fun _ hn5 => (hn5 hr5).elim)⟩
                · ok_cases h
          · ok_cases h
  · -- uses_s = false
    have hns : base ≠ some 4#u8 ∧ index ≠ some 4#u8 ∧
        (st.fp ≠ 2#i32 → base ≠ some 5#u8 ∧ index ≠ some 5#u8) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
        not_or, not_and] at hno_s
      exact ⟨hno_s.1.1, hno_s.1.2, hno_s.2⟩
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · simp only [stack_args.St.with_fp, bind_ok] at h
          ok_cases h
          exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, rfl, (fun _ _ => hns)⟩
      · ok_cases h
        exact ⟨hwf, rfl, rfl, rfl, (fun _ _ => hns)⟩

theorem x86_mov_rr_sound (st st' : stack_args.St) (dst src : U8) (rw op16 : Bool)
    (hwf : StWf st)
    (h : stack_args.x86_mov_rr st dst src rw op16 = ok (some st')) :
    StWf st' ∧ st'.saved = st.saved ∧ st'.called = st.called ∧ st'.pos = st.pos ∧
    (src = 4#u8 → dst = 4#u8 ∨ (dst = 5#u8 ∧ rw = true ∧ st'.fp = st.sp)) ∧
    (src = 5#u8 → st.fp ≠ 2#i32 →
      dst = 5#u8 ∨ (dst = 4#u8 ∧ rw = true ∧ st.fp.val ≤ 0 ∧ st'.sp = st.fp)) := by
  unfold stack_args.x86_mov_rr at h
  split at h
  · rename_i hs4
    split at h
    · rename_i hrwt
      split at h
      · rename_i hd4
        ok_cases h
        exact ⟨hwf, rfl, rfl, rfl, (fun _ => Or.inl hd4),
          (fun hs5 => by rw [hs4] at hs5; cases hs5)⟩
      · split at h
        · rename_i hd5
          simp only [stack_args.St.with_fp, bind_ok] at h
          ok_cases h
          exact ⟨⟨hwf.1, Or.inl hwf.1, hwf.2.2⟩, rfl, rfl, rfl,
            (fun _ => Or.inr ⟨hd5, hrwt, rfl⟩),
            (fun hs5 => by rw [hs4] at hs5; cases hs5)⟩
        · ok_cases h
    · ok_cases h
  · rename_i hs4
    split at h
    · rename_i hs5
      split at h
      · rename_i hrwt
        split at h
        · rename_i hd5
          ok_cases h
          exact ⟨hwf, rfl, rfl, rfl, (fun h4 => (hs4 h4).elim), (fun _ _ => Or.inl hd5)⟩
        · split at h
          · rename_i hd4
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hd4
            obtain ⟨sp, hsp, hle, rfl⟩ := with_sp_spec st st' (some st.fp) h
            cases hsp
            exact ⟨⟨hle, hwf.2.1, hwf.2.2⟩, rfl, rfl, rfl,
              (fun h4 => (hs4 h4).elim), (fun _ _ => Or.inr ⟨hd4.1, hrwt, hle, rfl⟩)⟩
          · ok_cases h
      · ok_cases h
    · rename_i hns5
      have hn5 : src = 5#u8 → st.fp ≠ 2#i32 → False := by
        intro h1 h2; apply hns5; simp [h1, h2]
      split at h
      · ok_cases h
      · split at h
        · split at h
          · ok_cases h
          · simp only [stack_args.St.with_fp, bind_ok] at h
            ok_cases h
            exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, rfl,
              (fun h4 => (hs4 h4).elim), (fun h5 hne => (hn5 h5 hne).elim)⟩
        · ok_cases h
          exact ⟨hwf, rfl, rfl, rfl, (fun h4 => (hs4 h4).elim), (fun h5 hne => (hn5 h5 hne).elim)⟩

theorem x86_nomodrm_sound (st st' : stack_args.St) (m : x86.Meta) (min_off : I32)
    (cont : Bool) (tgt : Option Usize) (hwf : StWf st)
    (h : stack_args.x86_nomodrm st m min_off = ok (some (st', cont, tgt))) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called ∧ tgt = none ∧
    (cont = false → st'.sp = 0#i32 ∧ st'.fp = 1#i32) := by
  delta stack_args.x86_nomodrm at h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨hret, h⟩ | ⟨_, h⟩
    · ok_cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hret
      exact ⟨hwf, rfl, rfl, rfl, (fun _ => ⟨hret.1.2, hret.2⟩)⟩
    · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h
      · opt_step nsp hnsp h
        opt_step st1 hst1 h
        opt_step st2 hst2 h
        ok_cases h
        have hms := mem_store_sound st st1 nsp st.sp _ true hwf (fun _ => hwf.1) hst1
        have hws := with_sp_wf st1 st' (some nsp) hms.1 hst2
        exact ⟨hws.1, by rw [hws.2.2.2.2, hms.2.2.2.2.1],
          by rw [hws.2.2.2.1, hms.2.2.2.1], rfl, (fun hf => by cases hf)⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · opt_step nsp hnsp h
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          · opt_step st1 hst1 h
            opt_step st2 hst2 h
            ok_cases h
            have hml := mem_load_sound st st1 st.sp nsp _ true hwf hst1
            have hws := with_sp_wf st1 st' (some nsp) hml.1 hst2
            exact ⟨hws.1, by rw [hws.2.2.2.2, hml.2.2.2.2.1],
              by rw [hws.2.2.2.1, hml.2.2.2.1], rfl, (fun hf => by cases hf)⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          · obtain ⟨nsp, _, h⟩ := unbind h
            opt_step st1 hst1 h
            opt_step st2 hst2 h
            ok_cases h
            have hml := mem_load_sound st st1 st.fp nsp true true hwf hst1
            have hws := with_sp_wf st1 st' (some nsp) hml.1 hst2
            exact ⟨hws.1, by rw [hws.2.2.2.2, hml.2.2.2.2.1],
              by rw [hws.2.2.2.1, hml.2.2.2.1], rfl, (fun hf => by cases hf)⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
            · ok_cases h
            · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
              · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                · simp only [stack_args.St.with_fp, bind_ok] at h
                  ok_cases h
                  exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, rfl, (fun hf => by cases hf)⟩
                · ok_cases h
              · ok_cases h
                exact ⟨hwf, rfl, rfl, rfl, (fun hf => by cases hf)⟩
          · obtain ⟨_, _, h⟩ := unbind h
            rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
            · ok_cases h; exact ⟨hwf, rfl, rfl, rfl, (fun hf => by cases hf)⟩
            · ok_cases h
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h; exact ⟨hwf, rfl, rfl, rfl, (fun hf => by cases hf)⟩
      · ok_cases h

theorem x86_plain_modrm_sound (st st' : stack_args.St) (m : x86.Meta) (mm : x86.ModRm)
    (tail : Slice U8) (lo hi : I32) (hwf : StWf st) (hhi : lo.val < hi.val → hi.val ≤ 0)
    (h : stack_args.x86_plain_modrm st m mm tail lo hi = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called ∧ m.op ≠ 143#u8 := by
  delta stack_args.x86_plain_modrm at h
  iterate 13
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hne8f, h⟩
  · ok_cases h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩
        · ok_cases h
      · obtain ⟨_, _, h⟩ := unbind h
        rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h
      · opt_step nsp hnsp h
        rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          · opt_step st1 hst1 h
            have hms := mem_store_sound st st1 nsp st.sp _ true hwf (fun _ => hwf.1) hst1
            have hws := with_sp_wf st1 st' (some nsp) hms.1 h
            exact ⟨hws.1, by rw [hws.2.2.2.2, hms.2.2.2.2.1],
              by rw [hws.2.2.2.1, hms.2.2.2.1], hne8f⟩
        · opt_step st1 hst1 h
          opt_step st2 hst2 h
          have hml := mem_load_sound st st1 lo hi false true hwf hst1
          have hms := mem_store_sound st1 st2 nsp st1.sp false true hml.1 (fun _ => hml.1.1) hst2
          have hws := with_sp_wf st2 st' (some nsp) hms.1 h
          exact ⟨hws.1, by rw [hws.2.2.2.2, hms.2.2.2.2.1, hml.2.2.2.2.1],
            by rw [hws.2.2.2.1, hms.2.2.2.1, hml.2.2.2.1], hne8f⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · opt_step imm himm h
          obtain ⟨_, _, h⟩ := unbind h
          obtain ⟨_, _, h⟩ := unbind h
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · obtain ⟨_, _, h⟩ := unbind h
            have hws := with_sp_wf st st' _ hwf h
            exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1, hne8f⟩
          · opt_step del hdel h
            obtain ⟨_, _, h⟩ := unbind h
            have hws := with_sp_wf st st' _ hwf h
            exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1, hne8f⟩
        · opt_step imm himm h
          obtain ⟨_, _, h⟩ := unbind h
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · obtain ⟨_, _, h⟩ := unbind h
            have hws := with_sp_wf st st' _ hwf h
            exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1, hne8f⟩
          · opt_step del hdel h
            obtain ⟨_, _, h⟩ := unbind h
            have hws := with_sp_wf st st' _ hwf h
            exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1, hne8f⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · obtain ⟨⟨dst, src⟩, _, h⟩ := unbind h
            have hm := x86_mov_rr_sound st st' dst src _ _ hwf h
            exact ⟨hm.1, hm.2.2.2.1, hm.2.2.1, hne8f⟩
          · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
            · ok_cases h
            · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
              · have hms := mem_store_sound st st' lo hi _ _ hwf hhi h
                exact ⟨hms.1, hms.2.2.2.2.1, hms.2.2.2.1, hne8f⟩
              · have hml := mem_load_sound st st' lo hi _ _ hwf h
                exact ⟨hml.1, hml.2.2.2.2.1, hml.2.2.2.1, hne8f⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          · simp only [stack_args.St.with_fp, bind_ok] at h
            ok_cases h
            exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, hne8f⟩
        · obtain ⟨_, _, h⟩ := unbind h
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          · obtain ⟨_, _, h⟩ := unbind h
            rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
            · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
              · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩
              · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                · ok_cases h
                · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                    · simp only [stack_args.St.with_fp, bind_ok] at h
                      ok_cases h
                      exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, hne8f⟩
                    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                      · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩
                      · ok_cases h
                  · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩
            · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
              · ok_cases h
              · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                  · simp only [stack_args.St.with_fp, bind_ok] at h
                    ok_cases h
                    exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl, hne8f⟩
                  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
                    · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩
                    · ok_cases h
                · ok_cases h; exact ⟨hwf, rfl, rfl, hne8f⟩

theorem x86_ext_modrm_sound (st st' : stack_args.St) (m : x86.Meta)
    (md reg rm : U8) (lo hi : I32) (hwf : StWf st)
    (h : stack_args.x86_ext_modrm st m md reg rm lo hi = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  unfold stack_args.x86_ext_modrm at h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  split at h
  · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h
  split at h
  · ok_cases h; exact ⟨hwf, rfl, rfl⟩
  split at h
  · ok_cases h
  split at h
  · split at h
    · simp only [stack_args.St.with_fp, bind_ok] at h
      ok_cases h; exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl⟩
    · split at h
      · ok_cases h; exact ⟨hwf, rfl, rfl⟩
      · ok_cases h
  · ok_cases h; exact ⟨hwf, rfl, rfl⟩

theorem x86_is_trap_spec (tail : Slice U8) (first second : Option U8)
    (headByte : core.slice.Slice.first tail = ok first)
    (nextByte : core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8)
      tail 1#usize = ok second) :
    stack_args.x86_is_trap tail =
      ok (first.map fun b => decide (b = 244#u8 ∨ (b = 15#u8 ∧ second = some 11#u8))) := by
  cases first <;> cases second <;>
    simp [stack_args.x86_is_trap, headByte, nextByte, opt_try_none, opt_try_some, opt_from_res]
  all_goals split_ifs <;> simp_all

theorem x86_min_off_spec (st : stack_args.St) (m : I32)
    (h : stack_args.x86_min_off st = ok m) :
    m.val = if st.called ∨ st.sp.val < -2000000000 then st.sp.val else st.sp.val - 128 := by
  unfold stack_args.x86_min_off at h
  split at h
  · rename_i hc
    ok_cases h
    simp at hc
    rw [ite_eq_left hc]
  · rename_i hc
    have hs := value I32.sub_spec h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    split <;> scalar_tac

-- Fallthrough without a target. Only a memory ModRM operand outside NOP
-- and LEA reaches the explicit interval check. (0,0) denotes non-stack.
def X86Memory (tail : Slice U8) (st : stack_args.St) : Prop :=
  ∃ m, x86.decode_meta tail true = ok (.Ok m) ∧
    (m.modrm = none ∨
     ((m.map = 1#u8) && (m.vex = 0#u8) && (m.op = 31#u8)) = true ∨
     ((m.map = 0#u8) && (m.vex = 0#u8) && (m.op = 141#u8)) = true ∨
     ∃ mm, m.modrm = some mm ∧ ∃ md, mm.mb >>> 6#i32 = ok md ∧
       (md = 3#u8 ∨ ∃ pos ext, ∃ bi : Option U8 × Option U8, ∃ width floor lo hi,
        core.num.Usize.checked_add st.pos m.ins.len = ok (some pos) ∧
        (m.rex &&& 1#u8) <<< 3#i32 = ok ext ∧
        stack_args.x86_sib md (mm.mb &&& 7#u8) ((mm.mb &&& 7#u8) ||| ext) mm.sib m.rex = ok bi ∧
        stack_args.x86_access_width m.map m.op m.rex ((m.flags &&& 4#u8) != 0#u8) m.vex = ok width ∧
        stack_args.x86_min_off st = ok floor ∧
        floor.val = (if st.called ∨ st.sp.val < -2000000000 then st.sp.val else st.sp.val - 128) ∧
        stack_args.mem_access {st with pos := pos} bi.1 bi.2 mm.disp width 4#u8 5#u8 floor
          ((m.flags &&& 2#u8) != 0#u8) = ok (some (lo,hi)) ∧
       ((lo = 0#i32 ∧ hi = 0#i32) ∨ (floor.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0))))

theorem step_x86_sound (tail : Slice U8) (st st' : stack_args.St)
    (cont : Bool) (tgt : Option Usize) (hwf : StWf st)
    (h : stack_args.step_x86 tail st = ok (some (st', cont, tgt))) :
    StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val < st'.pos.val) ∧
    (cont = true → tgt = none → X86Memory tail st) := by
  delta stack_args.step_x86 at h
  opt_step is_trap htrap h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h; exact ⟨hwf, id, (fun hf => by cases hf), fun hf => by cases hf⟩
  obtain ⟨rm, hrm, h⟩ := unbind h
  opt_step m hom h
  have hm_ok : rm = .Ok m := by
    cases rm <;> simp [core.result.Result.ok] at hom
    exact congrArg core.result.Result.Ok hom
  rw [hm_ok] at hrm
  have hmlen := decode_meta_length tail true m hrm
  simp only [lift, bind_ok] at h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  obtain ⟨min_off, hmin, h⟩ := unbind h
  opt_step p1 hp1 h
  have hp1_val := usize_checked_add_some hp1
  have hpos_lt : st.pos.val < p1.val := by omega
  let st1 : stack_args.St := { st with pos := p1 }
  have hwf1 : StWf st1 := hwf
  obtain ⟨⟨_, is_br⟩, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · obtain ⟨_, _, h⟩ := unbind h
      opt_step tv htv h
      ok_cases h
      exact ⟨hwf1, id, fun _ => hpos_lt, fun _ ht => by cases ht⟩
  · cases hmmod : m.modrm with
    | none =>
      rw [hmmod] at h
      have hnm := x86_nomodrm_sound st1 st' m min_off cont tgt hwf1 h
      exact ⟨hnm.1, fun hc => by rw [hnm.2.2.1]; exact hc,
        fun _ => by rw [hnm.2.1]; exact hpos_lt,
        fun _ _ => ⟨m, hrm, Or.inl hmmod⟩⟩
    | some mm =>
      rw [hmmod] at h
      obtain ⟨md, hmd, h⟩ := unbind h
      obtain ⟨_, _, h⟩ := unbind h
      obtain ⟨_, _, h⟩ := unbind h
      obtain ⟨ext, hext, h⟩ := unbind h
      rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h
      rcases ite_eq_ok h with ⟨nop, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · ok_cases h; exact ⟨hwf1, id, fun _ => hpos_lt, fun _ _ => ⟨m, hrm, .inr (.inl nop)⟩⟩
      obtain ⟨bi, hsib, h⟩ := unbind h
      rcases ite_eq_ok h with ⟨lea, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · opt_step stl hstl h
          ok_cases h
          have hl := x86_lea_sound st1 st' _ bi.1 bi.2 mm.disp _ _ hwf1 hstl
          exact ⟨hl.1, fun hc => by rw [hl.2.2.1]; exact hc,
            fun _ => by rw [hl.2.2.2.1]; exact hpos_lt,
            fun _ _ => ⟨m, hrm, .inr (.inr (.inl lea))⟩⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨reg, h⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h
          obtain ⟨width, hwidth, h⟩ := unbind h
          opt_step lohi hlohi h
          rcases lohi with ⟨lo, hi⟩
          have bounds := (mem_access_sound st1 bi.1 bi.2 mm.disp width 4#u8 5#u8 min_off _ lo hi hlohi).2.2.2.2
          have mem : X86Memory tail st :=
            ⟨m, hrm, .inr (.inr (.inr ⟨mm, hmmod, md, hmd, .inr
              ⟨p1, ext, bi, width, min_off, lo, hi, hp1, hext, hsib, hwidth, hmin,
               x86_min_off_spec _ _ hmin, hlohi, bounds⟩⟩))⟩
          have hhi : lo.val < hi.val → hi.val ≤ 0 := by
            rcases bounds with ⟨h0, h1⟩ | ⟨_, _, hle⟩
            · rw [h0, h1]; intro hlt; scalar_tac
            · exact fun _ => hle
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · opt_step st2 hst2 h
            ok_cases h
            have hp := x86_plain_modrm_sound st1 st' _ mm tail lo hi hwf1 hhi hst2
            exact ⟨hp.1, fun hc => by rw [hp.2.2.1]; exact hc,
              fun _ => by rw [hp.2.1]; exact hpos_lt, fun _ _ => mem⟩
          · opt_step st2 hst2 h
            ok_cases h
            have he := x86_ext_modrm_sound st1 st' _ _ _ _ lo hi hwf1 hst2
            exact ⟨he.1, fun hc => by rw [he.2.2]; exact hc,
              fun _ => by rw [he.2.1]; exact hpos_lt, fun _ _ => mem⟩
        · have mem : X86Memory tail st :=
            ⟨m, hrm, .inr (.inr (.inr ⟨mm, hmmod, md, hmd, .inl (UScalar.eq_of_val_eq (by simpa using reg))⟩))⟩
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · opt_step st2 hst2 h
            ok_cases h
            have hp := x86_plain_modrm_sound st1 st' _ mm tail 0#i32 0#i32 hwf1 (fun hlt => by scalar_tac) hst2
            exact ⟨hp.1, fun hc => by rw [hp.2.2.1]; exact hc,
              fun _ => by rw [hp.2.1]; exact hpos_lt, fun _ _ => mem⟩
          · opt_step st2 hst2 h
            ok_cases h
            have he := x86_ext_modrm_sound st1 st' _ _ _ _ 0#i32 0#i32 hwf1 hst2
            exact ⟨he.1, fun hc => by rw [he.2.2]; exact hc,
              fun _ => by rw [he.2.1]; exact hpos_lt, fun _ _ => mem⟩

/-! ### 3. AArch64 decode helpers and transfer soundness -/

theorem arm_pair_info_spec (w : U32) (off width : I32) (valid : Bool)
    (h : stack_args.arm_pair_info w = ok (off, width, valid)) :
    valid = true → width = 8#i32 ∨ width = 16#i32 ∨ width = 32#i32 := by
  intro hv
  unfold stack_args.arm_pair_info at h
  iterate 8
    obtain ⟨_, _, h⟩ := unbind h
  have finish : ∀ (sc : U32), sc = 2#u32 ∨ sc = 3#u32 ∨ sc = 4#u32 →
      (do
        let i6 ← w >>> 15#i32
        let i7 ← lift (i6 &&& 127#u32)
        let i8 ← lift (UScalar.hcast .I32 i7)
        let i9 ← i8 <<< 25#i32
        let imm7 ← i9 >>> 25#i32
        let i10 ← imm7 <<< sc
        let i11 ← 2#i32 <<< sc
        ok (i10, i11, true)) = ok (off, width, valid) →
      width = 8#i32 ∨ width = 16#i32 ∨ width = 32#i32 := by
    intro sc hsc htail
    iterate 6
      obtain ⟨_, _, htail⟩ := unbind htail
    obtain ⟨i11, hi11, htail⟩ := unbind htail
    ok_cases htail
    rcases hsc with rfl | rfl | rfl
    · have h8 := i32_shl_u32_ok 2#i32 2#u32 8#i32 (by decide) (by decide)
      rw [h8] at hi11; ok_cases hi11; exact Or.inl rfl
    · have h16 := i32_shl_u32_ok 2#i32 3#u32 16#i32 (by decide) (by decide)
      rw [h16] at hi11; ok_cases hi11; exact Or.inr (Or.inl rfl)
    · have h32 := i32_shl_u32_ok 2#i32 4#u32 32#i32 (by decide) (by decide)
      rw [h32] at hi11; ok_cases hi11; exact Or.inr (Or.inr rfl)
  split at h
  · split at h
    · exact finish 2#u32 (Or.inl rfl) h
    · split at h
      · exact finish 2#u32 (Or.inl rfl) h
      · split at h
        · exact finish 3#u32 (Or.inr (Or.inl rfl)) h
        · ok_cases h; cases hv
  · split at h
    · obtain ⟨sc, hsc, h⟩ := unbind h
      have hadd := value U32.add_spec hsc
      have : sc = 2#u32 ∨ sc = 3#u32 ∨ sc = 4#u32 := by
        have hval : sc.val = 2 ∨ sc.val = 3 ∨ sc.val = 4 := by scalar_tac
        rcases hval with h2 | h3 | h4
        · exact Or.inl (UScalar.eq_of_val_eq h2)
        · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h3))
        · exact Or.inr (Or.inr (UScalar.eq_of_val_eq h4))
      exact finish sc this h
    · ok_cases h; cases hv

theorem arm_single_info_spec (w : U32) (scale width : I32) (ld valid : Bool)
    (h : stack_args.arm_single_info w = ok (scale, width, ld, valid)) :
    valid = true → 0 < width.val ∧ width.val ≤ 16 := by
  intro hv
  have hsh : ∀ sz : U32, sz.val ≤ 3 → ∀ r : I32, (1#i32 <<< sz) = ok r → 0 < r.val ∧ r.val ≤ 16 := by
    intro sz hle r hr
    have : sz = 0#u32 ∨ sz = 1#u32 ∨ sz = 2#u32 ∨ sz = 3#u32 := by
      have : sz.val = 0 ∨ sz.val = 1 ∨ sz.val = 2 ∨ sz.val = 3 := by omega
      rcases this with h0|h1|h2|h3
      · exact Or.inl (UScalar.eq_of_val_eq h0)
      · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h1))
      · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h2)))
      · exact Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h3)))
    rcases this with rfl|rfl|rfl|rfl
    · rw [i32_shl_u32_ok 1#i32 0#u32 1#i32 (by decide) (by decide)] at hr; ok_cases hr; decide
    · rw [i32_shl_u32_ok 1#i32 1#u32 2#i32 (by decide) (by decide)] at hr; ok_cases hr; decide
    · rw [i32_shl_u32_ok 1#i32 2#u32 4#i32 (by decide) (by decide)] at hr; ok_cases hr; decide
    · rw [i32_shl_u32_ok 1#i32 3#u32 8#i32 (by decide) (by decide)] at hr; ok_cases hr; decide
  unfold stack_args.arm_single_info at h
  obtain ⟨sz0, _, h⟩ := unbind h
  simp only [lift, bind_ok] at h
  have hszle : (sz0 &&& 3#u32).val ≤ 3 := by
    change (sz0.bv &&& (3#u32).bv).toNat ≤ 3
    have hlt : (sz0.bv &&& (3#u32).bv).toNat ≤ (3#u32).bv.toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    exact hlt
  iterate 2
    obtain ⟨_, _, h⟩ := unbind h
  split at h
  · split at h
    · ok_cases h; cases hv
    · obtain ⟨iw, hiw, h⟩ := unbind h
      ok_cases h
      exact hsh _ hszle width hiw
  · split at h
    · ok_cases h; decide
    · split at h
      · obtain ⟨iw, hiw, h⟩ := unbind h
        ok_cases h
        exact hsh _ hszle width hiw
      · ok_cases h; cases hv

private theorem arm_mem_hi_bound {st : stack_args.St} {rn : U8} {disp width minv lo hi : I32}
    (hom : stack_args.mem_access st (some rn) none disp width 31#u8 29#u8 minv false =
      ok (some (lo, hi)))
    (hlt : lo.val < hi.val) : hi.val = lo.val + width.val ∧ hi.val ≤ 0 := by
  have hma := mem_access_sound st (some rn) none disp width 31#u8 29#u8 minv false lo hi hom
  by_cases hsp : rn = 31#u8
  · have hr := hma.2.2.1 (congrArg some hsp)
    exact ⟨hr.2.2.2.1, hr.2.2.2.2.2.2⟩
  · by_cases hfp : rn = 29#u8
    · have hne : some rn ≠ some 31#u8 := by intro heq; cases heq; exact hsp rfl
      rcases hma.2.2.2.1 (congrArg some hfp) hne with ⟨_, h0, h1⟩ | hr
      · rw [h0, h1] at hlt; scalar_tac
      · exact ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
    · exfalso
      unfold stack_args.mem_access at hom
      split at hom
      · ok_cases hom
      simp only [bind_ok, opt_u8_eq_spec] at hom
      have hs' : decide (some rn = some 31#u8) = false := by simp [hsp]
      have hf' : decide (some rn = some 29#u8) = false := by simp [hfp]
      rw [hs', hf'] at hom
      simp only [Bool.false_eq_true, ite_false] at hom
      ok_cases hom
      scalar_tac

def ArmBounds (st : stack_args.St) (rn : U8) (md : U32) (width lo hi nsp : I32) : Prop :=
  nsp.val ≤ 0 ∧ (lo.val < hi.val → hi.val = lo.val + width.val ∧ hi.val ≤ 0) ∧
  let floor := if (rn = 31#u8) && (md = 3#u32) then nsp else st.sp
  ((lo = 0#i32 ∧ hi = 0#i32) ∨ (floor.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0))

theorem arm_wb_sound (st : stack_args.St) (rn : U8) (md : U32) (off width lo hi nsp : I32)
    (hwf : StWf st)
    (h : stack_args.arm_wb st rn md off width = ok (some (lo, hi, nsp))) :
    ArmBounds st rn md width lo hi nsp := by
  delta stack_args.arm_wb at h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · opt_step val hval h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hle, h⟩
    · ok_cases h
    · obtain ⟨minv, hm, h⟩ := unbind h
      obtain ⟨disp, _, h⟩ := unbind h
      opt_step p hp h
      rcases p with ⟨p1, p2⟩
      have h' : ok (some (p1, p2, val)) = ok (some (lo, hi, nsp)) := h
      ok_cases h'
      refine ⟨by scalar_tac, arm_mem_hi_bound hp, ?_⟩
      have bound := (mem_access_sound _ _ _ _ _ _ _ _ _ _ _ hp).2.2.2.2
      split at hm <;> ok_cases hm <;> simp only [*, ite_true]
      exact bound
  · obtain ⟨minv, hm, h⟩ := unbind h
    obtain ⟨disp, _, h⟩ := unbind h
    opt_step p hp h
    rcases p with ⟨p1, p2⟩
    have h' : ok (some (p1, p2, st.sp)) = ok (some (lo, hi, nsp)) := h
    ok_cases h'
    refine ⟨hwf.1, arm_mem_hi_bound hp, ?_⟩
    simp only [ite_self] at hm ⊢
    ok_cases hm
    exact (mem_access_sound _ _ _ _ _ _ _ _ _ _ _ hp).2.2.2.2

theorem arm_apply_wb_sound (st st' : stack_args.St) (rn : U8) (wb : Bool)
    (old_fp off nsp : I32) (hwf : StWf st)
    (h : stack_args.arm_apply_wb st rn wb old_fp off nsp = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  delta stack_args.arm_apply_wb at h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · have hws := with_sp_wf st st' (some nsp) hwf h
    exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · opt_step nfp hnfp h
      rcases ite_eq_ok h with ⟨hle, h⟩ | ⟨_, h⟩
      · simp only [stack_args.St.with_fp, bind_ok] at h
        ok_cases h
        exact ⟨⟨hwf.1, Or.inl (by scalar_tac), hwf.2.2⟩, rfl, rfl⟩
      · ok_cases h
    · ok_cases h; exact ⟨hwf, rfl, rfl⟩

theorem arm_add_imm_sound (st st' : stack_args.St) (w : U32) (rd rn : U8)
    (hwf : StWf st) (h : stack_args.arm_add_imm st w rd rn = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  delta stack_args.arm_add_imm at h
  iterate 10
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · simp only [stack_args.St.with_fp, bind_ok] at h
        ok_cases h; exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl⟩
      · ok_cases h; exact ⟨hwf, rfl, rfl⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨_, _, h⟩ := unbind h
          have hws := with_sp_wf st st' _ hwf h
          exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · opt_step v hv h
            rcases ite_eq_ok h with ⟨hle, h⟩ | ⟨_, h⟩
            · simp only [stack_args.St.with_fp, bind_ok] at h
              ok_cases h; exact ⟨⟨hwf.1, Or.inl (by scalar_tac), hwf.2.2⟩, rfl, rfl⟩
            · ok_cases h
          · ok_cases h
      · ok_cases h
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨_, _, h⟩ := unbind h
          have hws := with_sp_wf st st' _ hwf h
          exact ⟨hws.1, hws.2.2.2.2, hws.2.2.2.1⟩
        · ok_cases h
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · ok_cases h; exact ⟨hwf, rfl, rfl⟩
          · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
            · opt_step v hv h
              rcases ite_eq_ok h with ⟨hle, h⟩ | ⟨_, h⟩
              · simp only [stack_args.St.with_fp, bind_ok] at h
                ok_cases h; exact ⟨⟨hwf.1, Or.inl (by scalar_tac), hwf.2.2⟩, rfl, rfl⟩
              · ok_cases h
            · ok_cases h
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · simp only [stack_args.St.with_fp, bind_ok] at h
            ok_cases h; exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl⟩
          · ok_cases h; exact ⟨hwf, rfl, rfl⟩

theorem arm_pair_mem_sound (st st' : stack_args.St) (lo hi elem : I32)
    (ld has29 : Bool) (rd rt2 : U8) (hwf : StWf st)
    (hbounds : lo.val < hi.val → hi.val = lo.val + 2 * elem.val ∧ 0 < elem.val ∧ hi.val ≤ 0)
    (h : stack_args.arm_pair_mem st lo hi elem ld has29 rd rt2 = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  delta stack_args.arm_pair_mem at h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · simp only [stack_args.St.with_fp, bind_ok] at h
        ok_cases h; exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · obtain ⟨fo, _, h⟩ := unbind h
          obtain ⟨_, _, h⟩ := unbind h
          opt_step st1 hst1 h
          obtain ⟨_, _, h⟩ := unbind h
          have hml1 := mem_load_sound st st1 _ _ false true hwf hst1
          have hml2 := mem_load_sound st1 st' _ _ true true hml1.1 h
          exact ⟨hml2.1, by rw [hml2.2.2.2.2.1, hml1.2.2.2.2.1], by rw [hml2.2.2.2.1, hml1.2.2.2.1]⟩
    · have hml := mem_load_sound st st' lo hi false true hwf h
      exact ⟨hml.1, hml.2.2.2.2.1, hml.2.2.2.1⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hok, h⟩
      · ok_cases h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
          not_or, Classical.not_not] at hok
        have he8 : elem = 8#i32 := hok.1.1
        have hlt : lo.val < hi.val := by scalar_tac
        have ⟨hsum, _, hhi0⟩ := hbounds hlt
        obtain ⟨fo, hfo, h⟩ := unbind h
        have hfo_le : fo.1.val + 8 ≤ 0 ∧ fo.2.val + 8 ≤ 0 := by
          rcases ite_eq_ok hfo with ⟨_, hfo⟩ | ⟨_, hfo⟩
          · obtain ⟨lo8, hlo8, hfo⟩ := unbind hfo
            have := value I32.add_spec hlo8
            ok_cases hfo; rw [he8] at hsum; scalar_tac
          · obtain ⟨lo8, hlo8, hfo⟩ := unbind hfo
            have := value I32.add_spec hlo8
            ok_cases hfo; rw [he8] at hsum; scalar_tac
        obtain ⟨o8, ho8, h⟩ := unbind h
        have ho8v := value I32.add_spec ho8
        opt_step st1 hst1 h
        obtain ⟨f8, hf8, h⟩ := unbind h
        have hf8v := value I32.add_spec hf8
        have hms1 := mem_store_sound st st1 fo.2 o8 false true hwf (fun _ => by scalar_tac) hst1
        have hms2 := mem_store_sound st1 st' fo.1 f8 true true hms1.1 (fun _ => by scalar_tac) h
        exact ⟨hms2.1, by rw [hms2.2.2.2.2.1, hms1.2.2.2.2.1], by rw [hms2.2.2.2.1, hms1.2.2.2.1]⟩
    · have hms := mem_store_sound st st' lo hi false true hwf (fun hl => (hbounds hl).2.2) h
      exact ⟨hms.1, hms.2.2.2.2.1, hms.2.2.2.1⟩

def PairAccess (st : stack_args.St) (w : U32) (rn : U8) : Prop :=
  ∃ off width mode md lo hi nsp, stack_args.arm_pair_info w = ok (off,width,true) ∧
    w >>> 23#i32 = ok mode ∧ md = mode &&& 3#u32 ∧
    stack_args.arm_wb st rn md off width = ok (some (lo,hi,nsp)) ∧ ArmBounds st rn md width lo hi nsp

def singleOffset (w : U32) (scale : I32) (unsigned : Bool) : RustM I32 := do
  if unsigned then
    let raw ← w >>> 10#i32
    let scaled ← (raw &&& 4095#u32) <<< scale
    ok (UScalar.hcast .I32 scaled)
  else
    let raw ← w >>> 12#i32
    let shifted ← UScalar.hcast .I32 (raw &&& 511#u32) <<< 23#i32
    shifted >>> 23#i32

def SingleAccess (st : stack_args.St) (w : U32) (rn : U8) (unsigned : Bool) : Prop :=
  ∃ scale width ld md off lo hi nsp, stack_args.arm_single_info w = ok (scale,width,ld,true) ∧
    (if unsigned then ok 0#u32 else do let raw ← w >>> 10#i32; ok (raw &&& 3#u32)) = ok md ∧
    singleOffset w scale unsigned = ok off ∧
    stack_args.arm_wb st rn md off width = ok (some (lo,hi,nsp)) ∧ ArmBounds st rn md width lo hi nsp

theorem arm_pair_op_sound (st st' : stack_args.St) (w : U32) (rd rn rt2 : U8)
    (hwf : StWf st) (h : stack_args.arm_pair_op st w rd rn rt2 = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called ∧
    PairAccess st w rn := by
  delta stack_args.arm_pair_op at h
  obtain ⟨info, hinfo, h⟩ := unbind h
  obtain ⟨mode, hm, h⟩ := unbind h
  obtain ⟨md, hmd, h⟩ := unbind h
  simp only [lift, ok.injEq] at hmd
  iterate 4
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hval, h⟩
  · ok_cases h
  have hvalid : info.2.2 = true := by
    simp only [Bool.or_eq_true, not_or] at hval
    cases hv : info.2.2 <;> simp_all
  have hw := arm_pair_info_spec w info.1 info.2.1 info.2.2 hinfo hvalid
  change stack_args.arm_pair_info w = ok (info.1, info.2.1, info.2.2) at hinfo
  rw [hvalid] at hinfo
  opt_step wbres hwbres h
  have hwb := arm_wb_sound st rn _ info.1 info.2.1 wbres.1 wbres.2.1 wbres.2.2 hwf hwbres
  obtain ⟨elem, helem, h⟩ := unbind h
  have hbounds : wbres.1.val < wbres.2.1.val →
      wbres.2.1.val = wbres.1.val + 2 * elem.val ∧ 0 < elem.val ∧ wbres.2.1.val ≤ 0 := by
    intro hlt
    have ⟨heq, hle⟩ := hwb.2.1 hlt
    rcases hw with hw8 | hw16 | hw32
    · rw [hw8] at helem heq
      rw [i32_div_const_ok 8#i32 2#i32 4#i32 (by decide) (by intro ⟨_, h2⟩; cases h2) (by decide)] at helem
      ok_cases helem; exact ⟨by scalar_tac, by decide, hle⟩
    · rw [hw16] at helem heq
      rw [i32_div_const_ok 16#i32 2#i32 8#i32 (by decide) (by intro ⟨_, h2⟩; cases h2) (by decide)] at helem
      ok_cases helem; exact ⟨by scalar_tac, by decide, hle⟩
    · rw [hw32] at helem heq
      rw [i32_div_const_ok 32#i32 2#i32 16#i32 (by decide) (by intro ⟨_, h2⟩; cases h2) (by decide)] at helem
      ok_cases helem; exact ⟨by scalar_tac, by decide, hle⟩
  opt_step st1 hst1 h
  have hpm := arm_pair_mem_sound st st1 wbres.1 wbres.2.1 elem _ _ rd rt2 hwf hbounds hst1
  have haw := arm_apply_wb_sound st1 st' rn _ st.fp info.1 wbres.2.2 hpm.1 h
  exact ⟨haw.1, by rw [haw.2.1, hpm.2.1], by rw [haw.2.2, hpm.2.2],
    ⟨info.1, info.2.1, mode, md, _, _, _, hinfo, hm, hmd.symm, hwbres, hwb⟩⟩

theorem arm_single_op_sound (st st' : stack_args.St) (w : U32) (rd rn : U8) (uimm : Bool)
    (hwf : StWf st) (h : stack_args.arm_single_op st w rd rn uimm = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called ∧
    SingleAccess st w rn uimm := by
  delta stack_args.arm_single_op at h
  obtain ⟨info, hinfo, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨md, hmd, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hval, h⟩
  · ok_cases h
  have hv : info.2.2.2 = true := by
    simp only [Bool.or_eq_true, not_or] at hval
    cases hv : info.2.2.2 <;> simp_all
  change stack_args.arm_single_info w = ok (info.1, info.2.1, info.2.2.1, info.2.2.2) at hinfo
  rw [hv] at hinfo
  obtain ⟨off, hoff, h⟩ := unbind h
  opt_step wbres hwbres h
  have hwb := arm_wb_sound st rn md off info.2.1 wbres.1 wbres.2.1 wbres.2.2 hwf hwbres
  have access : SingleAccess st w rn uimm :=
    ⟨info.1, info.2.1, info.2.2.1, md, off, _, _, _, hinfo, hmd, by simpa only [singleOffset, lift, bind_ok] using hoff, hwbres, hwb⟩
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · opt_step s1 hs1 h
    have hml := mem_load_sound st s1 wbres.1 wbres.2.1 _ true hwf hs1
    have haw := arm_apply_wb_sound s1 st' rn _ st.fp off wbres.2.2 hml.1 h
    exact ⟨haw.1, by rw [haw.2.1, hml.2.2.2.2.1], by rw [haw.2.2, hml.2.2.2.1], access⟩
  · opt_step s1 hs1 h
    have hms := mem_store_sound st s1 wbres.1 wbres.2.1 _ _ hwf (fun hl => (hwb.2.1 hl).2) hs1
    have haw := arm_apply_wb_sound s1 st' rn _ st.fp off wbres.2.2 hms.1 h
    exact ⟨haw.1, by rw [haw.2.1, hms.2.2.2.2.1], by rw [haw.2.2, hms.2.2.2.1], access⟩

def armRegAlu (w : U32) : Bool :=
  let op2 := (UScalar.mk (w.bv >>> 10) : U32) &&& 63#u32
  decide (
    w &&& 0x1f000000#u32 = 0x0a000000#u32 ∨ w &&& 0x1f200000#u32 = 0x0b000000#u32 ∨
    w &&& 0x1fe0fc00#u32 = 0x1a000000#u32 ∨ w &&& 0x3fe00800#u32 = 0x1a800000#u32 ∨
    (w &&& 0x7fe00000#u32 = 0x1ac00000#u32 ∧ (op2 ∈ [2#u32,3#u32] ∨
      (8#u32 ≤ op2 ∧ op2 ≤ 11#u32) ∨ (16#u32 ≤ op2 ∧ op2 ≤ 23#u32))) ∨
    (w &&& 0x7fff0000#u32 = 0x5ac00000#u32 ∧ op2 ≤ 8#u32) ∨
    w &&& 0x7f000000#u32 = 0x1b000000#u32 ∨ w &&& 0x3fe00410#u32 = 0x3a400000#u32)

theorem is_arm_reg_alu_spec (w : U32) :
    stack_args.is_arm_reg_alu w = ok (armRegAlu w) := by
  have shift := u32_shr_i32_val w 10#i32 ⟨w.bv >>> 10⟩ (by decide) (by decide) rfl
  simp [armRegAlu, stack_args.is_arm_reg_alu, shift, lift, Bool.or_assoc]

theorem arm_alu_op_sound (st st' : stack_args.St) (w : U32) (rd rn rm rt2 : U8)
    (hwf : StWf st) (h : stack_args.arm_alu_op st w rd rn rm rt2 = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  have finish_fp : ∀ {c : Prop} [Decidable c],
      (if c then (do let s ← st.with_fp 2#i32; ok (core.option.Option.Some s)) else ok (core.option.Option.Some st)) =
      ok (some st') →
      StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
    intro c _ hf
    rcases ite_eq_ok hf with ⟨_, hf⟩ | ⟨_, hf⟩
    · simp only [stack_args.St.with_fp, bind_ok] at hf; ok_cases hf
      exact ⟨⟨hwf.1, Or.inr (Or.inr rfl), hwf.2.2⟩, rfl, rfl⟩
    · ok_cases hf; exact ⟨hwf, rfl, rfl⟩
  delta stack_args.arm_alu_op at h
  obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨⟨_, _, _, _⟩, _, h⟩ := unbind h
    obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · iterate 6
      obtain ⟨_, _, h⟩ := unbind h
    exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h; exact ⟨hwf, rfl, rfl⟩
    · ok_cases h
  iterate 7
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h; exact ⟨hwf, rfl, rfl⟩
    · ok_cases h
  · ok_cases h

-- Mirror dispatch priority for pair and immediate single transfers. Retain
-- the base register from the word and the position after the checked advance.
def ArmMemory (tail : Slice U8) (st : stack_args.St) : Prop :=
  4 ≤ tail.length ∧ ∃ w pos base field, stack_args.read_u32 tail 0#usize = ok (some w) ∧
    core.num.Usize.checked_add st.pos 4#usize = ok (some pos) ∧
    w >>> 5#i32 = ok base ∧ w >>> 10#i32 = ok field ∧
    let rn := UScalar.cast .U8 (base &&& 31#u32)
    let s := {st with pos := pos}
    (((w &&& 4294963231#u32 = 3573751839#u32) || (w &&& 4294963231#u32 = 3573755935#u32)) = true ∨
     w &&& 528482304#u32 = 285212672#u32 ∨
     if w &&& 973078528#u32 = 671088640#u32 then PairAccess s w rn
     else if w &&& 989855744#u32 = 956301312#u32 then SingleAccess s w rn true
     else ((w &&& 991952896#u32 = 939524096#u32) && ((field &&& 3#u32) != 2#u32)) = true →
       SingleAccess s w rn false)

theorem step_arm_sound (tail : Slice U8) (st st' : stack_args.St)
    (cont : Bool) (tgt : Option Usize) (hwf : StWf st)
    (h : stack_args.step_arm tail st = ok (some (st', cont, tgt))) :
    StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val + 4 = st'.pos.val) ∧
    (cont = true → tgt = none → ArmMemory tail st) := by
  delta stack_args.step_arm at h
  opt_step w hw h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h; exact ⟨hwf, id, (fun hf => by cases hf), fun hf => by cases hf⟩
    · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h; exact ⟨hwf, id, (fun hf => by cases hf), fun hf => by cases hf⟩
  opt_step p1 hp1 h
  have hp1_val := usize_checked_add_some hp1
  let st1 : stack_args.St := { st with pos := p1 }
  have hwf1 : StWf st1 := hwf
  simp only [lift, bind_ok] at h
  obtain ⟨base, hb, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨field, hf, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · opt_step tv htv h
    ok_cases h
    exact ⟨hwf1, id, (fun hc => by cases hc), fun hc => by cases hc⟩
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · opt_step tv htv h
      ok_cases h
      exact ⟨hwf1, id, fun _ => hp1_val.symm, fun _ ht => by cases ht⟩
  opt_step st2 hst2 h
  ok_cases h
  have room : 4 ≤ tail.length := by simpa using (read_u32_spec _ _ _ hw).1
  have checked : (StWf st' ∧ st'.pos = p1 ∧ st'.called = st.called) ∧ ArmMemory tail st := by
    rcases ite_eq_ok hst2 with ⟨hint, hst2⟩ | ⟨_, hst2⟩
    · ok_cases hst2
      exact ⟨⟨hwf1, rfl, rfl⟩, room, w, p1, base, field, hw, hp1, hb, hf, .inl hint⟩
    rcases ite_eq_ok hst2 with ⟨add, hst2⟩ | ⟨_, hst2⟩
    · exact ⟨arm_add_imm_sound st1 st' w _ _ hwf1 hst2,
        room, w, p1, base, field, hw, hp1, hb, hf, .inr (.inl add)⟩
    refine ⟨?_, room, w, p1, base, field, hw, hp1, hb, hf, .inr (.inr ?_)⟩
    · rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
      · have hp := arm_pair_op_sound st1 st' w _ _ _ hwf1 hst2
        exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
      rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
      · have hs := arm_single_op_sound st1 st' w _ _ true hwf1 hst2
        exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
      rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
      · have hs := arm_single_op_sound st1 st' w _ _ false hwf1 hst2
        exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
      exact arm_alu_op_sound st1 st' w _ _ _ _ hwf1 hst2
    · split
      · rename_i pair
        rw [ite_eq_left pair] at hst2
        exact (arm_pair_op_sound st1 st' w _ _ _ hwf1 hst2).2.2.2
      · rename_i pair
        rw [ite_eq_right pair] at hst2
        split
        · rename_i single
          rw [ite_eq_left single] at hst2
          exact (arm_single_op_sound st1 st' w _ _ true hwf1 hst2).2.2.2
        · rename_i single
          intro unscaled
          rw [ite_eq_right single, ite_eq_left unscaled] at hst2
          exact (arm_single_op_sound st1 st' w _ _ false hwf1 hst2).2.2.2
  exact ⟨checked.1.1, fun hc => by rw [checked.1.2.2]; exact hc,
    fun _ => by rw [checked.1.2.1]; exact hp1_val.symm, fun _ _ => checked.2⟩

/-! ### 4. Entry, dispatcher, worklist target insertion, and full `register_only` soundness -/

theorem entry_start_spec (code : Slice U8) (entry start : Usize) (arm : Bool)
    (h : stack_args.entry_start code entry arm = ok (some start)) :
    entry.val < code.length ∧
    (start = entry ∨ (arm = false ∧ start.val = entry.val + 4)) := by
  unfold stack_args.entry_start at h
  opt_step val hval h
  have ⟨hle, hlen⟩ := slice_range_from_some hval
  simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok] at h
  split at h
  · ok_cases h
  rename_i hne
  have hlt : entry.val < code.length := by
    have : val.length ≠ 0 := by
      intro hz; apply hne
      simp [show val.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
    omega
  obtain ⟨skip, hskip, h⟩ := unbind h
  have hsum := usize_checked_add_some h
  split at hskip
  · ok_cases hskip
    exact ⟨hlt, Or.inl (UScalar.eq_of_val_eq (by scalar_tac))⟩
  · rename_i hnarm
    have harmf : arm = false := by cases arm <;> simp_all
    obtain ⟨_, _, hskip⟩ := unbind hskip
    simp only [opt_u32_eq_spec, bind_ok] at hskip
    split at hskip
    · ok_cases hskip; exact ⟨hlt, Or.inr ⟨harmf, by scalar_tac⟩⟩
    · ok_cases hskip; exact ⟨hlt, Or.inl (UScalar.eq_of_val_eq (by scalar_tac))⟩

theorem step_one_sound (tail : Slice U8) (st st' : stack_args.St)
    (arm cont : Bool) (tgt : Option Usize) (hwf : StWf st)
    (h : stack_args.step_one tail st arm = ok (some (st', cont, tgt))) :
    StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val < st'.pos.val) ∧
    (cont = true → tgt = none → if arm then ArmMemory tail st else X86Memory tail st) := by
  unfold stack_args.step_one at h
  cases arm <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · exact step_x86_sound tail st st' cont tgt hwf h
  · have ha := step_arm_sound tail st st' cont tgt hwf h
    exact ⟨ha.1, ha.2.1, fun hc => by have := ha.2.2.1 hc; omega, ha.2.2.2⟩

/-- Every active worklist entry up to `wl` is well-formed and inside `code`. -/
def WorkWf (code_len : Nat) (work : Array stack_args.St 32#usize) (wl : Usize) : Prop :=
  wl.val ≤ 32 ∧ ∀ j : Nat, j < wl.val → ∀ (hl : j < work.val.length),
    StWf (work.val[j]'hl) ∧ (work.val[j]'hl).pos.val < code_len

/-- Every seen-table entry up to `sl` is well-formed and inside `code`. -/
def SeenWf (code_len : Nat) (seen : Array stack_args.St 64#usize) (sl : Usize) : Prop :=
  sl.val ≤ 64 ∧ ∀ j : Nat, j < sl.val → ∀ (hl : j < seen.val.length),
    StWf (seen.val[j]'hl) ∧ (seen.val[j]'hl).pos.val < code_len

private theorem get_mut_array_spec {α : Type} {n : Usize}
    (a : Array α n) (i : Usize) :
    ∃ s back_s o back_o,
      core.array.Array.as_mut_slice a = ok (s, back_s) ∧
      core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT α) s i =
        ok (o, back_o) ∧
      (∀ v, (hi : i.val < n.val) →
        (back_s (back_o (some v))).val = a.val.set i.val v ∧
        o = some (a.val[i.val]'(by have := a.property; omega))) ∧
      (n.val ≤ i.val → o = none) := by
  have hlen : a.to_slice.len.val = n.val := by
    have := a.property; simp [Array.to_slice, Slice.len, this]
  by_cases hlt : i.val < n.val
  · have hidx : i.val < a.val.length := by have := a.property; omega
    have hget : a.to_slice.index_usize i = ok (a.val[i.val]'hidx) := by
      simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hidx]
    refine ⟨a.to_slice, _, some (a.val[i.val]'hidx),
      fun o => a.to_slice.set i (match o with | some t2 => t2 | none => a.val[i.val]'hidx),
      rfl, ?_, ?_, fun hge => by omega⟩
    · simp [core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
        rust_primitives.slice.slice_length, hlt,
        rust_primitives.slice.slice_index_mut, Slice.index_mut_usize, hget, bind_ok]
      funext o; cases o <;> rfl
    · intro v _
      refine ⟨?_, rfl⟩
      simp [Array.to_slice, Slice.set, Array.from_slice, Slice.setAtNat]
  · have hcond : ¬(i < a.to_slice.len) := by scalar_tac
    refine ⟨a.to_slice, _, none, fun _ => a.to_slice,
      rfl, ?_, fun _ hlt' => (hlt hlt').elim, fun _ => rfl⟩
    simp only [core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
      rust_primitives.slice.slice_length, bind_ok, hcond, ite_false]

private theorem push_target_loop_sound
    (pos : Usize) (work work' : Array stack_args.St 32#usize)
    (seen seen' : Array stack_args.St 64#usize)
    (wl wl' sl sl' k : Usize) (sp fp saved : I32) (called : Bool) (code_len : Nat)
    (hpos : pos.val < code_len)
    (hst : StWf { pos := pos, sp := sp, fp := fp, saved := saved, called := called })
    (hwork : WorkWf code_len work wl) (hseen : SeenWf code_len seen sl)
    (h : stack_args.push_target_loop pos work seen wl sl pos sp fp saved called k =
      ok (true, work', seen', wl', sl')) :
    WorkWf code_len work' wl' ∧ SeenWf code_len seen' sl' ∧ sl.val ≤ sl'.val := by
  unfold stack_args.push_target_loop loop at h
  obtain ⟨step, hstep, h⟩ := unbind h
  dsimp only at hstep
  unfold stack_args.push_target_loop.body at hstep
  split at hstep
  · rename_i hklt
    have hkl : k.val < sl.val := by scalar_tac
    have hk64 : k.val < (64#usize).val := by have := hseen.1; scalar_tac
    obtain ⟨s, bs, o, bo, hs, ho, hsome, _⟩ := get_mut_array_spec seen k
    obtain ⟨⟨s', bs'⟩, hs', hstep⟩ := unbind hstep
    rw [hs] at hs'; ok_cases hs'
    obtain ⟨⟨o', bo'⟩, ho', hstep⟩ := unbind hstep
    rw [ho] at ho'; ok_cases ho'
    obtain ⟨_, hoval⟩ := hsome { pos := pos, sp := sp, fp := fp, saved := saved, called := called } hk64
    rw [hoval] at hstep
    simp only at hstep
    set x := seen.val[k.val]'(by have := seen.property; scalar_tac)
    rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
    · rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · ok_cases hstep; simp at h
      · rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
        · ok_cases hstep
          simp only at h
          ok_cases h
          have hset := (hsome x hk64).1
          refine ⟨hwork, ⟨hseen.1, fun j hj hl => ?_⟩, le_refl _⟩
          have hlen' : j < (seen.val.set k.val x).length := by rw [← hset]; exact hl
          have : (bs (bo (some x))).val[j]'hl = (seen.val.set k.val x)[j]'hlen' := by simp [hset]
          rw [this]
          by_cases hjk : j = k.val
          · subst hjk; simp [x, hseen.2 k.val hkl]
          · simp [List.getElem_set_ne (Ne.symm hjk), hseen.2 j hj]
        · obtain ⟨sw, bsw, ow, bow, hsw, how, hwsome, hwnone⟩ := get_mut_array_spec work wl
          obtain ⟨⟨sw', bsw'⟩, hsw', hstep⟩ := unbind hstep
          rw [hsw] at hsw'; ok_cases hsw'
          obtain ⟨⟨ow', bow'⟩, how', hstep⟩ := unbind hstep
          rw [how] at how'; ok_cases how'
          by_cases hwl32 : wl.val < (32#usize).val
          · obtain ⟨hwset, hwval⟩ :=
              hwsome { pos := pos, sp := sp, fp := fp, saved := saved, called := called } hwl32
            rw [hwval] at hstep
            obtain ⟨wl1, hwl1, hstep⟩ := unbind hstep
            have hwl1v := value Usize.add_spec hwl1
            ok_cases hstep
            simp only at h
            ok_cases h
            have hsset := (hsome { x with called := true } hk64).1
            refine ⟨⟨by scalar_tac, fun j hj hl => ?_⟩, ⟨hseen.1, fun j hj hl => ?_⟩, le_refl _⟩
            · have hlen' : j < (work.val.set wl.val { pos := pos, sp := sp, fp := fp, saved := saved, called := called }).length := by
                rw [← hwset]; exact hl
              have : (bsw (bow (some { pos := pos, sp := sp, fp := fp, saved := saved, called := called }))).val[j]'hl =
                  (work.val.set wl.val { pos := pos, sp := sp, fp := fp, saved := saved, called := called })[j]'hlen' := by
                simp [hwset]
              rw [this]
              by_cases hjw : j = wl.val
              · subst hjw; simp [hst, hpos]
              · simp [List.getElem_set_ne (Ne.symm hjw), hwork.2 j (by scalar_tac)]
            · have hlen' : j < (seen.val.set k.val { x with called := true }).length := by
                rw [← hsset]; exact hl
              have : (bs (bo (some { x with called := true }))).val[j]'hl =
                  (seen.val.set k.val { x with called := true })[j]'hlen' := by
                simp [hsset]
              rw [this]
              by_cases hjk : j = k.val
              · subst hjk
                have hxwf := hseen.2 k.val hkl (by have := seen.property; scalar_tac)
                simpa [x, StWf] using hxwf
              · simp [List.getElem_set_ne (Ne.symm hjk), hseen.2 j hj]
          · rw [hwnone (by omega)] at hstep
            have hstep' : ok (ControlFlow.done _) = ok step := hstep
            ok_cases hstep'; simp only at h; ok_cases h
    · obtain ⟨k1, hk1, hstep⟩ := unbind hstep
      have hk1v : k1.val = k.val + 1 := by have := value Usize.add_spec hk1; scalar_tac
      ok_cases hstep
      simp only at h
      have hset := (hsome x hk64).1
      have hseen1 : SeenWf code_len (bs (bo (some x))) sl := by
        refine ⟨hseen.1, fun j hj hl => ?_⟩
        have hlen' : j < (seen.val.set k.val x).length := by rw [← hset]; exact hl
        have : (bs (bo (some x))).val[j]'hl = (seen.val.set k.val x)[j]'hlen' := by simp [hset]
        rw [this]
        by_cases hjk : j = k.val
        · subst hjk; simp [x, hseen.2 k.val hkl]
        · simp [List.getElem_set_ne (Ne.symm hjk), hseen.2 j hj]
      exact push_target_loop_sound pos work work' (bs (bo (some x))) seen' wl wl' sl sl' k1
        sp fp saved called code_len hpos hst hwork hseen1 h
  · obtain ⟨s, bs, o, bo, hs, ho, hsome, hnone⟩ := get_mut_array_spec seen sl
    obtain ⟨⟨s', bs'⟩, hs', hstep⟩ := unbind hstep
    rw [hs] at hs'; ok_cases hs'
    obtain ⟨⟨o', bo'⟩, ho', hstep⟩ := unbind hstep
    rw [ho] at ho'; ok_cases ho'
    by_cases hsl64 : sl.val < (64#usize).val
    · obtain ⟨hsset, hsval⟩ :=
        hsome { pos := pos, sp := sp, fp := fp, saved := saved, called := called } hsl64
      rw [hsval] at hstep; simp only at hstep
      obtain ⟨sw, bsw, ow, bow, hsw, how, hwsome, hwnone⟩ := get_mut_array_spec work wl
      obtain ⟨⟨sw', bsw'⟩, hsw', hstep⟩ := unbind hstep
      rw [hsw] at hsw'; ok_cases hsw'
      obtain ⟨⟨ow', bow'⟩, how', hstep⟩ := unbind hstep
      rw [how] at how'; ok_cases how'
      by_cases hwl32 : wl.val < (32#usize).val
      · obtain ⟨hwset, hwval⟩ :=
          hwsome { pos := pos, sp := sp, fp := fp, saved := saved, called := called } hwl32
        rw [hwval] at hstep
        obtain ⟨sl1, hsl1, hstep⟩ := unbind hstep
        have hsl1v := value Usize.add_spec hsl1
        obtain ⟨wl1, hwl1, hstep⟩ := unbind hstep
        have hwl1v := value Usize.add_spec hwl1
        ok_cases hstep
        simp only at h
        ok_cases h
        refine ⟨⟨by scalar_tac, fun j hj hl => ?_⟩, ⟨by scalar_tac, fun j hj hl => ?_⟩, by scalar_tac⟩
        · have hlen' : j < (work.val.set wl.val { pos := pos, sp := sp, fp := fp, saved := saved, called := called }).length := by
            rw [← hwset]; exact hl
          have : (bsw (bow (some { pos := pos, sp := sp, fp := fp, saved := saved, called := called }))).val[j]'hl =
              (work.val.set wl.val { pos := pos, sp := sp, fp := fp, saved := saved, called := called })[j]'hlen' := by
            simp [hwset]
          rw [this]
          by_cases hjw : j = wl.val
          · subst hjw; simp [hst, hpos]
          · simp [List.getElem_set_ne (Ne.symm hjw), hwork.2 j (by scalar_tac)]
        · have hlen' : j < (seen.val.set sl.val { pos := pos, sp := sp, fp := fp, saved := saved, called := called }).length := by
            rw [← hsset]; exact hl
          have : (bs (bo (some { pos := pos, sp := sp, fp := fp, saved := saved, called := called }))).val[j]'hl =
              (seen.val.set sl.val { pos := pos, sp := sp, fp := fp, saved := saved, called := called })[j]'hlen' := by
            simp [hsset]
          rw [this]
          by_cases hjs : j = sl.val
          · subst hjs; simp [hst, hpos]
          · simp [List.getElem_set_ne (Ne.symm hjs), hseen.2 j (by scalar_tac)]
      · rw [hwnone (by omega)] at hstep
        have hstep' : ok (ControlFlow.done _) = ok step := hstep
        ok_cases hstep'; simp only at h; ok_cases h
    · rw [hnone (by omega)] at hstep
      have hstep' : ok (ControlFlow.done _) = ok step := hstep
      ok_cases hstep'; simp only at h; ok_cases h
termination_by sl.val - k.val
decreasing_by omega

theorem push_target_sound
    (pos : Usize) (st : stack_args.St) (code_len : Usize)
    (work work' : Array stack_args.St 32#usize)
    (seen seen' : Array stack_args.St 64#usize)
    (wl wl' sl sl' : Usize)
    (hst : StWf st) (hwork : WorkWf code_len.val work wl) (hseen : SeenWf code_len.val seen sl)
    (h : stack_args.push_target pos st code_len work seen wl sl =
      ok (true, work', seen', wl', sl')) :
    pos.val < code_len.val ∧
    WorkWf code_len.val work' wl' ∧ SeenWf code_len.val seen' sl' ∧ sl.val ≤ sl'.val := by
  unfold stack_args.push_target at h
  split at h
  · ok_cases h
  · rename_i hge
    have hlt : pos.val < code_len.val := by scalar_tac
    have hlp := push_target_loop_sound pos work work' seen seen' wl wl' sl sl' 0#usize
      st.sp st.fp st.saved st.called code_len.val hlt hst hwork hseen h
    exact ⟨hlt, hlp⟩

/-- A single validated analyzer transition strictly inside `code`: preserves `StWf`,
    preserves monotone `called`, advances `pos` on fallthrough, and keeps any branch target
    strictly inside `code`. Note: correspondence between per-opcode abstract transfers and
    hardware ISA semantics remains part of the documented TCB. -/
def SafeStep (code : Slice U8) (arm : Bool)
    (cur next : stack_args.St) (c : Bool) (tgt : Option Usize) : Prop :=
  StWf cur ∧ cur.pos.val < code.length ∧
  ∃ tail,
    core.slice.Slice.get
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      code { start := cur.pos } = ok (some tail) ∧
    0 < tail.length ∧
    stack_args.step_one tail cur arm = ok (some (next, c, tgt)) ∧
    StWf next ∧
    (cur.called = true → next.called = true) ∧
    (c = true → cur.pos.val < next.pos.val) ∧
    (c = true → tgt = none → if arm then ArmMemory tail cur else X86Memory tail cur) ∧
    (∀ pos, tgt = some pos → pos.val < code.length)

/-- Inductive multi-step worklist trace proving that `register_only_loop` explored every
    step up to worklist exhaustion (`cont = false ∧ wl = 0#usize`), with every explored
    instruction satisfying `SafeStep` and every enqueued target accepted by `push_target`
    (preserving `WorkWf` and `SeenWf`). -/
inductive AcceptedRun (code : Slice U8) (arm : Bool) :
    stack_args.St → Bool →
    Array stack_args.St 32#usize → Array stack_args.St 64#usize →
    Usize → Usize → Nat → Prop where
  | done (st work seen sl) :
      AcceptedRun code arm st false work seen 0#usize sl 0
  | step_cont (st next : stack_args.St) (c : Bool) (tgt : Option Usize)
      (work work' : Array stack_args.St 32#usize)
      (seen seen' : Array stack_args.St 64#usize)
      (wl wl' sl sl' : Usize) (steps : Nat) :
      SafeStep code arm st next c tgt →
      (match tgt with
       | none => work' = work ∧ seen' = seen ∧ wl' = wl ∧ sl' = sl
       | some pos =>
           stack_args.push_target pos next code.len work seen wl sl =
             ok (true, work', seen', wl', sl')) →
      WorkWf code.length work' wl' →
      SeenWf code.length seen' sl' →
      AcceptedRun code arm next c work' seen' wl' sl' steps →
      AcceptedRun code arm st true work seen wl sl (steps + 1)
  | step_pop (st init next : stack_args.St) (c : Bool) (tgt : Option Usize)
      (work work' : Array stack_args.St 32#usize)
      (seen seen' : Array stack_args.St 64#usize)
      (wl wl1 wl' sl sl' : Usize) (steps : Nat) :
      wl1.val + 1 = wl.val →
      (hidx : wl1.val < work.val.length) →
      init = work.val[wl1.val]'hidx →
      SafeStep code arm init next c tgt →
      (match tgt with
       | none => work' = work ∧ seen' = seen ∧ wl' = wl1 ∧ sl' = sl
       | some pos =>
           stack_args.push_target pos next code.len work seen wl1 sl =
             ok (true, work', seen', wl', sl')) →
      WorkWf code.length work' wl' →
      SeenWf code.length seen' sl' →
      AcceptedRun code arm next c work' seen' wl' sl' steps →
      AcceptedRun code arm st false work seen wl sl (steps + 1)

private theorem register_only_loop_ind (code : Slice U8) (arm : Bool) :
    ∀ (k : Nat) (work : Array stack_args.St 32#usize) (seen : Array stack_args.St 64#usize)
      (wl sl n : Usize) (st : stack_args.St) (cont : Bool),
    256 - n.val ≤ k →
    StWf st → WorkWf code.length work wl → SeenWf code.length seen sl →
    stack_args.register_only_loop code arm work seen wl sl n st cont = ok true →
    ∃ steps, steps ≤ 256 - n.val ∧ AcceptedRun code arm st cont work seen wl sl steps := by
  intro k
  induction k with
  | zero =>
    intro work seen wl sl n st cont hk hwf hwork hseen h
    have hn256 : 256 ≤ n.val := by omega
    unfold stack_args.register_only_loop loop at h
    obtain ⟨step, hstep, h⟩ := unbind h
    dsimp only at hstep
    unfold stack_args.register_only_loop.body at hstep
    cases cont with
    | true =>
      simp only [ite_true] at hstep
      rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hge, _⟩
      · ok_cases hstep; simp at h
      · exfalso; apply hge; scalar_tac
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hstep
      rcases ite_eq_ok hstep with ⟨hwl0, _⟩ | ⟨_, hstep⟩
      · subst hwl0; exact ⟨0, Nat.zero_le _, AcceptedRun.done st work seen sl⟩
      · obtain ⟨wl1, _, hstep⟩ := unbind hstep
        obtain ⟨_, _, hstep⟩ := unbind hstep
        obtain ⟨o, _, hstep⟩ := unbind hstep
        cases o with
        | none => ok_cases hstep; simp at h
        | some init =>
          rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hge, _⟩
          · ok_cases hstep; simp at h
          · exfalso; apply hge; scalar_tac
  | succ k ih =>
    intro work seen wl sl n st cont hk hwf hwork hseen h
    unfold stack_args.register_only_loop loop at h
    obtain ⟨step, hstep, hrest⟩ := unbind h
    dsimp only at hstep
    unfold stack_args.register_only_loop.body at hstep
    cases cont with
    | true =>
      simp only [ite_true] at hstep
      rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hn, hstep⟩
      · simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
      have hnlt : n.val < 256 := by scalar_tac
      obtain ⟨n1, hn1, hstep⟩ := unbind hstep
      have hn1v : n1.val = n.val + 1 := by have := value Usize.add_spec hn1; scalar_tac
      obtain ⟨ot, hot, hstep⟩ := unbind hstep
      cases ot with
      | none => simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
      | some tail =>
        have ⟨hle, hlen⟩ := slice_range_from_some hot
        simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
          rust_primitives.slice.slice_length, bind_ok] at hstep
        rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hne, hstep⟩
        · simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
        have htpos : 0 < tail.length := by
          have : tail.length ≠ 0 := by
            intro hz; apply hne
            simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
          omega
        have hposlt : st.pos.val < code.length := by omega
        obtain ⟨ost, host, hstep⟩ := unbind hstep
        cases ost with
        | none => simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
        | some res =>
          obtain ⟨next, c, tgt⟩ := res
          have hs1 := step_one_sound tail st next arm c tgt hwf host
          dsimp only at hstep
          cases tgt with
          | none =>
            have hstep' : ok (ControlFlow.cont (work, seen, wl, sl, n1, next, c)) = ok step := hstep
            simp only [ok.injEq] at hstep'
            rw [← hstep'] at hrest
            obtain ⟨steps, hle_s, hrun⟩ := ih work seen wl sl n1 next c (by omega) hs1.1 hwork hseen hrest
            have hss : SafeStep code arm st next c none :=
              ⟨hwf, hposlt, tail, hot, htpos, host, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2, fun _ hp => by cases hp⟩
            exact ⟨steps + 1, by omega,
              AcceptedRun.step_cont st next c none work work seen seen wl wl sl sl steps
                hss ⟨rfl, rfl, rfl, rfl⟩ hwork hseen hrun⟩
          | some pos =>
            obtain ⟨⟨b1, work1, seen1, wl1, sl1⟩, hpt, hstep⟩ := unbind hstep
            rcases ite_eq_ok hstep with ⟨hb1, hstep⟩ | ⟨_, hstep⟩
            · subst hb1
              have hstep' : ok (ControlFlow.cont (work1, seen1, wl1, sl1, n1, next, c)) = ok step := hstep
              simp only [ok.injEq] at hstep'
              rw [← hstep'] at hrest
              have hclen : code.len.val = code.length := by scalar_tac
              have hwork_l : WorkWf code.len.val work wl := by simpa [hclen] using hwork
              have hseen_l : SeenWf code.len.val seen sl := by simpa [hclen] using hseen
              have hpts := push_target_sound pos next code.len work work1 seen seen1 wl wl1 sl sl1
                hs1.1 hwork_l hseen_l hpt
              have hpos_in : pos.val < code.length := by omega
              have hwork1 : WorkWf code.length work1 wl1 := by simpa [hclen] using hpts.2.1
              have hseen1 : SeenWf code.length seen1 sl1 := by simpa [hclen] using hpts.2.2.1
              obtain ⟨steps, hle_s, hrun⟩ := ih work1 seen1 wl1 sl1 n1 next c (by omega) hs1.1 hwork1 hseen1 hrest
              have hss : SafeStep code arm st next c (some pos) :=
                ⟨hwf, hposlt, tail, hot, htpos, host, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2,
                  fun p hp => by cases hp; exact hpos_in⟩
              exact ⟨steps + 1, by omega,
                AcceptedRun.step_cont st next c (some pos) work work1 seen seen1 wl wl1 sl sl1 steps
                  hss hpt hwork1 hseen1 hrun⟩
            · simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hstep
      rcases ite_eq_ok hstep with ⟨hwl0, _⟩ | ⟨hwlne, hstep⟩
      · subst hwl0; exact ⟨0, Nat.zero_le _, AcceptedRun.done st work seen sl⟩
      obtain ⟨wl1, hwl1, hstep⟩ := unbind hstep
      have hwl1v : wl1.val = wl.val - 1 := by
        have := value Usize.sub_spec hwl1; scalar_tac
      have hwl1lt : wl1.val < wl.val := by scalar_tac
      have hwl1_add : wl1.val + 1 = wl.val := by omega
      have hidx : wl1.val < work.val.length := by have := work.property; have := hwork.1; scalar_tac
      have hwork_pop : WorkWf code.length work wl1 :=
        ⟨by have := hwork.1; omega, fun j hj hl => hwork.2 j (by omega) hl⟩
      obtain ⟨s, hs, hstep⟩ := unbind hstep
      obtain ⟨o, ho, hstep⟩ := unbind hstep
      cases o with
      | none => simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
      | some init =>
        have hinit_eq : init = work.val[wl1.val]'hidx := by
          simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice] at hs
          ok_cases hs
          simp only [core.slice.Slice.get,
            core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
            rust_primitives.slice.slice_length, bind_ok] at ho
          split at ho
          · have hget : work.to_slice.index_usize wl1 = ok (work.val[wl1.val]'hidx) := by
              simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hidx]
            simp only [rust_primitives.slice.slice_index, hget, bind_ok] at ho
            ok_cases ho; rfl
          · ok_cases ho
        have hinit_wf : StWf init := by rw [hinit_eq]; exact (hwork.2 wl1.val hwl1lt hidx).1
        rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hn, hstep⟩
        · simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
        have hnlt : n.val < 256 := by scalar_tac
        obtain ⟨n1, hn1, hstep⟩ := unbind hstep
        have hn1v : n1.val = n.val + 1 := by have := value Usize.add_spec hn1; scalar_tac
        obtain ⟨ot, hot, hstep⟩ := unbind hstep
        cases ot with
        | none => simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
        | some tail =>
          have ⟨hle, hlen⟩ := slice_range_from_some hot
          simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
            rust_primitives.slice.slice_length, bind_ok] at hstep
          rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hne, hstep⟩
          · simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
          have htpos : 0 < tail.length := by
            have : tail.length ≠ 0 := by
              intro hz; apply hne
              simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
            omega
          have hposlt : init.pos.val < code.length := by omega
          obtain ⟨ost, host, hstep⟩ := unbind hstep
          cases ost with
          | none => simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest
          | some res =>
            obtain ⟨next, c, tgt⟩ := res
            have hs1 := step_one_sound tail init next arm c tgt hinit_wf host
            dsimp only at hstep
            cases tgt with
            | none =>
              have hstep' : ok (ControlFlow.cont (work, seen, wl1, sl, n1, next, c)) = ok step := hstep
              simp only [ok.injEq] at hstep'
              rw [← hstep'] at hrest
              obtain ⟨steps, hle_s, hrun⟩ := ih work seen wl1 sl n1 next c (by omega) hs1.1 hwork_pop hseen hrest
              have hss : SafeStep code arm init next c none :=
                ⟨hinit_wf, hposlt, tail, hot, htpos, host, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2, fun _ hp => by cases hp⟩
              exact ⟨steps + 1, by omega,
                AcceptedRun.step_pop st init next c none work work seen seen wl wl1 wl1 sl sl steps
                  hwl1_add hidx hinit_eq hss ⟨rfl, rfl, rfl, rfl⟩ hwork_pop hseen hrun⟩
            | some pos =>
              obtain ⟨⟨b1, work1, seen1, wl2, sl1⟩, hpt, hstep⟩ := unbind hstep
              rcases ite_eq_ok hstep with ⟨hb1, hstep⟩ | ⟨_, hstep⟩
              · subst hb1
                have hstep' : ok (ControlFlow.cont (work1, seen1, wl2, sl1, n1, next, c)) = ok step := hstep
                simp only [ok.injEq] at hstep'
                rw [← hstep'] at hrest
                have hclen : code.len.val = code.length := by scalar_tac
                have hwork_l : WorkWf code.len.val work wl1 := by simpa [hclen] using hwork_pop
                have hseen_l : SeenWf code.len.val seen sl := by simpa [hclen] using hseen
                have hpts := push_target_sound pos next code.len work work1 seen seen1 wl1 wl2 sl sl1
                  hs1.1 hwork_l hseen_l hpt
                have hpos_in : pos.val < code.length := by omega
                have hwork1 : WorkWf code.length work1 wl2 := by simpa [hclen] using hpts.2.1
                have hseen1 : SeenWf code.length seen1 sl1 := by simpa [hclen] using hpts.2.2.1
                obtain ⟨steps, hle_s, hrun⟩ := ih work1 seen1 wl2 sl1 n1 next c (by omega) hs1.1 hwork1 hseen1 hrest
                have hss : SafeStep code arm init next c (some pos) :=
                  ⟨hinit_wf, hposlt, tail, hot, htpos, host, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2,
                    fun p hp => by cases hp; exact hpos_in⟩
                exact ⟨steps + 1, by omega,
                  AcceptedRun.step_pop st init next c (some pos) work work1 seen seen1 wl wl1 wl2 sl sl1 steps
                    hwl1_add hidx hinit_eq hss hpt hwork1 hseen1 hrun⟩
              · simp only [ok.injEq] at hstep; rw [← hstep] at hrest; simp at hrest

/-- Full multi-step worklist-loop soundness: by strong induction on `256 - n.val`,
    whenever `register_only_loop` returns `ok true`, there is a finite `AcceptedRun`
    of at most `256 - n.val` steps terminating at worklist exhaustion (`cont = false ∧ wl = 0`),
    with every executed step satisfying `SafeStep` and preserving `StWf`, `WorkWf`, and `SeenWf`. -/
theorem register_only_loop_sound
    (code : Slice U8) (arm : Bool)
    (work : Array stack_args.St 32#usize) (seen : Array stack_args.St 64#usize)
    (wl sl n : Usize) (st : stack_args.St) (cont : Bool)
    (hwf : StWf st) (hwork : WorkWf code.length work wl) (hseen : SeenWf code.length seen sl)
    (h : stack_args.register_only_loop code arm work seen wl sl n st cont = ok true) :
    ∃ steps, steps ≤ 256 - n.val ∧ AcceptedRun code arm st cont work seen wl sl steps :=
  register_only_loop_ind code arm (256 - n.val) work seen wl sl n st cont (le_refl _) hwf hwork hseen h

/-- End-to-end multi-step worklist soundness of `stack_args.register_only`:
    Whenever `register_only code entry arm = ok true`, `entry` and `start` lie strictly inside
    `code`, `entry_start` resolves to `start` (either `entry` or `entry + 4` past x86 `endbr64`),
    and starting from the exact initial state `z = { pos := start, sp := 0, fp := 1, saved := 0, called := false }`,
    the entire worklist run terminates in `1 ≤ steps ≤ 256` validated `SafeStep` transitions ending
    at empty worklist (`wl = 0 ∧ cont = false`). -/
theorem register_only_sound (code : Slice U8) (entry : Usize) (arm : Bool)
    (h : stack_args.register_only code entry arm = ok true) :
    entry.val < code.length ∧
    ∃ start, stack_args.entry_start code entry arm = ok (some start) ∧
      (start = entry ∨ (arm = false ∧ start.val = entry.val + 4)) ∧
      start.val < code.length ∧
      let z : stack_args.St :=
        { pos := start, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
      ∃ steps, 1 ≤ steps ∧ steps ≤ 256 ∧
        AcceptedRun code arm z false (Array.repeat 32#usize z) (Array.repeat 64#usize z)
          1#usize 1#usize steps := by
  unfold stack_args.register_only at h
  obtain ⟨os, hos, h⟩ := unbind h
  cases os with
  | none => ok_cases h
  | some start =>
    have ⟨hent, hst_eq⟩ := entry_start_spec code entry start arm hos
    let z : stack_args.St :=
      { pos := start, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
    obtain ⟨work, hwork_r, h⟩ := unbind h
    obtain ⟨seen, hseen_r, h⟩ := unbind h
    have hwork_eq : work = Array.repeat 32#usize z := st_repeat_eq 32#usize z work hwork_r
    have hseen_eq : seen = Array.repeat 64#usize z := st_repeat_eq 64#usize z seen hseen_r
    subst hwork_eq; subst hseen_eq
    have hz_wf : StWf z := ⟨by change (0#i32).val ≤ 0; decide, Or.inr (Or.inl rfl), Or.inl rfl⟩
    have hstart_lt : start.val < code.length := by
      have h1 := h
      unfold stack_args.register_only_loop loop at h1
      obtain ⟨step, hstep, h1⟩ := unbind h1
      dsimp only at hstep
      unfold stack_args.register_only_loop.body at hstep
      simp only [Bool.false_eq_true, ite_false, show (1#usize = 0#usize) = false by decide] at hstep
      obtain ⟨wl1, hwl1, hstep⟩ := unbind hstep
      have hwl1_0 : wl1 = 0#usize := UScalar.eq_of_val_eq (by have := value Usize.sub_spec hwl1; scalar_tac)
      subst hwl1_0
      obtain ⟨s, hs, hstep⟩ := unbind hstep
      obtain ⟨o, ho, hstep⟩ := unbind hstep
      have ho_eq : o = some z := by
        simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice] at hs
        ok_cases hs
        simp only [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
          rust_primitives.slice.slice_length, bind_ok] at ho
        have hlt0 : (0#usize : Usize) < (Array.repeat 32#usize z).to_slice.len := by
          have : (Array.repeat 32#usize z).to_slice.len.val = 32 := by simp [Array.to_slice, Slice.len, Array.repeat]
          scalar_tac
        simp only [hlt0, ite_true] at ho
        have hget : (Array.repeat 32#usize z).to_slice.index_usize 0#usize = ok z := by
          simp [Slice.index_usize, Array.to_slice, Array.repeat]
        simp only [rust_primitives.slice.slice_index, hget, bind_ok] at ho
        ok_cases ho; rfl
      subst ho_eq
      simp only [show ¬((0#usize : Usize) ≥ 256#usize) by scalar_tac, ite_false] at hstep
      obtain ⟨_, _, hstep⟩ := unbind hstep
      obtain ⟨ot, hot, hstep⟩ := unbind hstep
      cases ot with
      | none => ok_cases hstep; simp at h1
      | some tail =>
        have ⟨hle, hlen⟩ := slice_range_from_some hot
        dsimp only [z] at hle hlen
        simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
          rust_primitives.slice.slice_length, bind_ok] at hstep
        rcases ite_eq_ok hstep with ⟨_, hstep⟩ | ⟨hne, _⟩
        · ok_cases hstep; simp at h1
        · have : tail.length ≠ 0 := by
            intro hz; apply hne
            simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
          omega
    have hwork_wf : WorkWf code.length (Array.repeat 32#usize z) 1#usize := by
      refine ⟨by decide, fun j hj hl => ?_⟩
      have hj0 : j = 0 := by scalar_tac
      subst hj0
      have hrep : (Array.repeat 32#usize z).val[0]'hl = z := by simp [Array.repeat]
      rw [hrep]; exact ⟨hz_wf, hstart_lt⟩
    have hseen_wf : SeenWf code.length (Array.repeat 64#usize z) 1#usize := by
      refine ⟨by decide, fun j hj hl => ?_⟩
      have hj0 : j = 0 := by scalar_tac
      subst hj0
      have hrep : (Array.repeat 64#usize z).val[0]'hl = z := by simp [Array.repeat]
      rw [hrep]; exact ⟨hz_wf, hstart_lt⟩
    obtain ⟨steps, hle, hrun⟩ :=
      register_only_loop_sound code arm (Array.repeat 32#usize z) (Array.repeat 64#usize z)
        1#usize 1#usize 0#usize z false hz_wf hwork_wf hseen_wf h
    have hpos_steps : 1 ≤ steps := by
      cases hrun with
      | step_pop => omega
    exact ⟨hent, start, hos, hst_eq, hstart_lt, steps, hpos_steps, by simpa using hle, hrun⟩

/-- Corollary: the initial worklist entry popped by `register_only` is strictly the entry state
    `z` at `start`, taking a validated `SafeStep`. -/
theorem register_only_first_step (code : Slice U8) (entry : Usize) (arm : Bool)
    (h : stack_args.register_only code entry arm = ok true) :
    ∃ start next c tgt,
      stack_args.entry_start code entry arm = ok (some start) ∧
      SafeStep code arm
        { pos := start, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
        next c tgt := by
  obtain ⟨_, start, hos, _, _, steps, _, _, hrun⟩ := register_only_sound code entry arm h
  let z : stack_args.St :=
    { pos := start, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
  cases hrun with
  | step_pop _ init next c tgt _ _ _ _ _ wl1 _ _ _ _ hadd hidx hinit hsafe =>
    have hwl1 : wl1.val = 0 := by scalar_tac
    have hrep : (Array.repeat 32#usize z).val[wl1.val]'hidx = z := by
      simp [hwl1, Array.repeat]
    rw [hrep] at hinit
    subst hinit
    exact ⟨start, next, c, tgt, hos, hsafe⟩

/-! ### 5. Rejection conditions for families of unsafe operands -/

theorem reject_stack_interval (st : stack_args.St) (disp width floor lo hi : I32)
    (sp fp : U8) (seg : Bool)
    (outside : st.sp.val + disp.val < floor.val ∨ 0 < st.sp.val + disp.val + width.val) :
    stack_args.mem_access st (some sp) none disp width sp fp floor seg ≠ ok (some (lo,hi)) := by
  intro accepted
  have bounds := (mem_access_sound _ _ _ _ _ _ _ _ _ _ _ accepted).2.2.1 rfl
  omega

theorem reject_sp_in_sib_index (st : stack_args.St) (base : Option U8)
    (disp width floor lo hi : I32) (sp fp : U8) (seg : Bool) :
    stack_args.mem_access st base (some sp) disp width sp fp floor seg ≠ ok (some (lo,hi)) := by
  intro accepted
  exact ((mem_access_sound _ _ _ _ _ _ _ _ _ _ _ accepted).2.1 sp rfl).1 rfl

theorem reject_saved_fp_leak (st next : stack_args.St) (lo hi : I32) (full : Bool)
    (wf : StWf st) (lt : lo.val < hi.val) (saved : st.saved.val < 0)
    (left : lo.val < st.saved.val + 8) (right : st.saved.val < hi.val) :
    stack_args.mem_load st lo hi false full ≠ ok (some next) := by
  intro accepted
  have load := mem_load_sound _ _ _ _ _ _ wf accepted
  exact (load.2.2.2.2.2.1 rfl).2 lt ⟨saved, left, right⟩

theorem reject_sp_escape_mov (st : stack_args.St) (dst : U8) (rw op16 : Bool)
    (sp : dst ≠ 4#u8) (fp : dst ≠ 5#u8) :
    stack_args.x86_mov_rr st dst 4#u8 rw op16 = ok none := by
  cases rw <;> simp [stack_args.x86_mov_rr, sp, fp]

/-- Any EVEX instruction (`m.vex = 2`) with compressed `disp8*N` (`md = 1`)
    is rejected by `step_x86` for all `tail` and `st`. -/
theorem step_x86_rejects_evex_disp8 (tail : Slice U8) (st : stack_args.St)
    (m : x86.Meta) (mm : x86.ModRm) (res : stack_args.St × Bool × Option Usize)
    (hnotrap : stack_args.x86_is_trap tail = ok (some false))
    (hdec : x86.decode_meta tail true = ok (.Ok m))
    (hnobr : m.ins.relative = x86.Relative.None ∨ m.ins.relative = x86.Relative.Rip)
    (hmod : m.modrm = some mm)
    (hevex : m.vex = 2#u8)
    (hmd1 : (mm.mb >>> 6#i32) = ok 1#u8) :
    stack_args.step_x86 tail st ≠ ok (some res) := by
  intro h
  delta stack_args.step_x86 at h
  rw [hnotrap] at h
  simp only [opt_try_some, bind_ok, Bool.false_eq_true, ite_false, hdec,
    core.result.Result.ok] at h
  iterate 4
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h
  opt_step p1 hp1 h
  obtain ⟨⟨r1, is_br⟩, hbr, h⟩ := unbind h
  have hbr_f : is_br = false := by
    rcases hnobr with hr | hr <;> (rw [hr] at hbr; simp only [ok.injEq, Prod.mk.injEq] at hbr; exact hbr.2.symm)
  subst hbr_f
  rcases ite_eq_ok h with ⟨hbr_t, _⟩ | ⟨_, h⟩
  · cases hbr_t
  rw [hmod] at h
  dsimp only at h
  obtain ⟨md, hmd', h⟩ := unbind h
  rw [hmd1] at hmd'
  ok_cases hmd'
  iterate 9
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  rcases ite_eq_ok h with ⟨hnop, _⟩ | ⟨_, h⟩
  · simp [hevex] at hnop
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨hlea, _⟩ | ⟨_, h⟩
  · simp [hevex] at hlea
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hmd_f, _⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hev_f, _⟩
    · ok_cases h
    · exfalso; apply hev_f; simp [hevex]
  · exfalso; apply hmd_f; decide

/-- Any `0x0f 0xc7` memory instruction (`md ≠ 3`) with opcode extension
    `rf ≠ 1` (including `REX.R + /4` `XSAVEC`) is rejected by `step_x86`. -/
theorem step_x86_rejects_c7_non_cmpxchg (tail : Slice U8) (st : stack_args.St)
    (m : x86.Meta) (mm : x86.ModRm) (md rf0 : U8) (res : stack_args.St × Bool × Option Usize)
    (hnotrap : stack_args.x86_is_trap tail = ok (some false))
    (hdec : x86.decode_meta tail true = ok (.Ok m))
    (hnobr : m.ins.relative = x86.Relative.None ∨ m.ins.relative = x86.Relative.Rip)
    (hmod : m.modrm = some mm)
    (hmap : m.map = 1#u8) (hvex : m.vex = 0#u8) (hop : m.op = 199#u8)
    (hmd_eq : (mm.mb >>> 6#i32) = ok md) (hmd_ne : md ≠ 3#u8)
    (hrf_eq : (mm.mb >>> 3#i32) = ok rf0) (hrf_ne : (rf0 &&& 7#u8) ≠ 1#u8) :
    stack_args.step_x86 tail st ≠ ok (some res) := by
  intro h
  delta stack_args.step_x86 at h
  rw [hnotrap] at h
  simp only [opt_try_some, bind_ok, Bool.false_eq_true, ite_false, hdec,
    core.result.Result.ok] at h
  iterate 4
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h
  opt_step p1 hp1 h
  obtain ⟨⟨r1, is_br⟩, hbr, h⟩ := unbind h
  have hbr_f : is_br = false := by
    rcases hnobr with hr | hr <;> (rw [hr] at hbr; simp only [ok.injEq, Prod.mk.injEq] at hbr; exact hbr.2.symm)
  subst hbr_f
  rcases ite_eq_ok h with ⟨hbr_t, _⟩ | ⟨_, h⟩
  · cases hbr_t
  rw [hmod] at h
  dsimp only at h
  obtain ⟨md', hmd', h⟩ := unbind h
  rw [hmd_eq] at hmd'
  ok_cases hmd'
  obtain ⟨rf0', hrf0', h⟩ := unbind h
  rw [hrf_eq] at hrf0'
  ok_cases hrf0'
  obtain ⟨rf, hrf_def, h⟩ := unbind h
  simp only [lift, ok.injEq] at hrf_def
  subst hrf_def
  iterate 7
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  rcases ite_eq_ok h with ⟨hnop, _⟩ | ⟨_, h⟩
  · simp [hop] at hnop
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨hlea, _⟩ | ⟨_, h⟩
  · simp [hmap] at hlea
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hmd_f, _⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hc7_f, _⟩
    · ok_cases h
    · exfalso; apply hc7_f; simp [hmap, hvex, hop, hrf_ne]
  · exfalso; apply hmd_f; simp [hmd_ne]

theorem reject_x86_stack_imul_fp (st : stack_args.St) (m : x86.Meta) (mm : x86.ModRm)
    (tail : Slice U8) (lo hi : I32) (live : st.fp ≠ 2#i32) (stack : lo < hi)
    (op : m.op = 105#u8 ∨ m.op = 107#u8)
    (dst : (((UScalar.mk (mm.mb.bv >>> 3) : U8) &&& 7#u8) |||
      (UScalar.mk ((m.rex &&& 4#u8).bv <<< 1) : U8)) = 5#u8)
    (wf : StWf st) :
    stack_args.x86_plain_modrm st m mm tail lo hi = ok none := by
  have md := u8_shr_i32_val mm.mb 6#i32 ⟨mm.mb.bv >>> 6⟩ (by decide) (by decide) rfl
  have rf := u8_shr_i32_val mm.mb 3#i32 ⟨mm.mb.bv >>> 3⟩ (by decide) (by decide) rfl
  have r := u8_shl_i32_val (m.rex &&& 4#u8) 1#i32 ⟨(m.rex &&& 4#u8).bv <<< 1⟩ (by decide) (by decide) rfl
  have b := u8_shl_i32_val (m.rex &&& 1#u8) 3#i32 ⟨(m.rex &&& 1#u8).bv <<< 3⟩ (by decide) (by decide) rfl
  obtain ⟨hit, hh, _⟩ := hits_saved_spec st lo hi wf
  have lt : lo.val < hi.val := stack
  simp only [stack_args.x86_plain_modrm, lift, md, rf, r, b, dst, bind_ok]
  rcases op with op | op <;> simp [op, hh, stack_args.is_x86_grp, live, not_le.mpr lt]

theorem reject_arm_prfm (w : U32)
    (size : ((UScalar.mk (w.bv >>> 30) : U32) &&& 3#u32) = 3#u32)
    (scalar : ((UScalar.mk (w.bv >>> 26) : U32) &&& 1#u32) = 0#u32)
    (opc : ((UScalar.mk (w.bv >>> 22) : U32) &&& 3#u32) = 2#u32) :
    stack_args.arm_single_info w = ok (0#i32, 0#i32, false, false) := by
  simp [stack_args.arm_single_info, lift, size, scalar, opc,
    u32_shr_i32_val w 30#i32 ⟨w.bv >>> 30⟩ (by decide) (by decide) rfl,
    u32_shr_i32_val w 26#i32 ⟨w.bv >>> 26⟩ (by decide) (by decide) rfl,
    u32_shr_i32_val w 22#i32 ⟨w.bv >>> 22⟩ (by decide) (by decide) rfl]

theorem reject_arm_str_reg_x29 (st : stack_args.St) (w : U32) (rn rm rt2 : U8)
    (scale width : I32) (valid : Bool) (live : st.fp ≠ 2#i32)
    (reg : w &&& 991955968#u32 = 941623296#u32) (offset : w &&& 16384#u32 ≠ 0#u32)
    (store : stack_args.arm_single_info w = ok (scale, width, false, valid))
    (scalar : ((UScalar.mk (w.bv >>> 26) : U32) &&& 1#u32) = 0#u32) :
    stack_args.arm_alu_op st w 29#u8 rn rm rt2 = ok none := by
  simp only [stack_args.arm_alu_op, lift, bind_ok, reg, store, scalar,
    u32_shr_i32_val w 26#i32 ⟨w.bv >>> 26⟩ (by decide) (by decide) rfl]
  simp [live, show w.val &&& 16384 ≠ 0 by simpa using offset]

theorem arm_prfm_lit_preserves (st : stack_args.St) (w : U32) (rd rn rm rt2 : U8)
    (lit : w &&& 989855744#u32 = 402653184#u32)
    (notReg : w &&& 991955968#u32 ≠ 941623296#u32)
    (notAdr : w &&& 520093696#u32 ≠ 268435456#u32)
    (scalar : ((UScalar.mk (w.bv >>> 26) : U32) &&& 1#u32) = 0#u32)
    (size : ((UScalar.mk (w.bv >>> 30) : U32) &&& 3#u32) = 3#u32) :
    stack_args.arm_alu_op st w rd rn rm rt2 = ok (some st) := by
  simp only [stack_args.arm_alu_op, lift, bind_ok, lit, scalar, size,
    u32_shr_i32_val w 26#i32 ⟨w.bv >>> 26⟩ (by decide) (by decide) rfl,
    u32_shr_i32_val w 30#i32 ⟨w.bv >>> 30⟩ (by decide) (by decide) rfl]
  simp [notReg, notAdr]

-- At the final memory-class dispatch, exclude pair compare/exchange and
-- out-of-range atomic suboperations unless the explicit exception matches.
theorem reject_arm_multi (st : stack_args.St) (w : U32) (rd rn rm rt2 : U8)
    (reg : w &&& 991955968#u32 ≠ 941623296#u32 ∨ w &&& 16384#u32 = 0#u32)
    (adr : w &&& 520093696#u32 ≠ 268435456#u32) (lit : w &&& 989855744#u32 ≠ 402653184#u32)
    (mov : w &&& 528482304#u32 ≠ 310378496#u32) (imm : w &&& 528482304#u32 ≠ 301989888#u32)
    (bits : w &&& 520093696#u32 ≠ 318767104#u32) (ext : w &&& 534773760#u32 ≠ 186646528#u32)
    (alu : armRegAlu w = false)
    (vec : w &&& 2382364672#u32 ≠ 234881024#u32)
    (aes : w &&& 4278190080#u32 ≠ 2650800128#u32) (sha : w &&& 4278190080#u32 ≠ 3456106496#u32)
    (pair : w &&& 1056964608#u32 ≠ 134217728#u32 ∨ w &&& 3214934016#u32 = 136314880#u32)
    (simd : w &&& 1040187392#u32 ≠ 201326592#u32)
    (atomic : w &&& 1059064832#u32 ≠ 941621248#u32 ∨
      (8#u32 < ((UScalar.mk (w.bv >>> 12) : U32) &&& 15#u32) ∧ w &&& 16776192#u32 ≠ 10534912#u32)) :
    stack_args.arm_alu_op st w rd rn rm rt2 = ok none := by
  have notReg : ¬(w &&& 991955968#u32 = 941623296#u32 ∧ w &&& 16384#u32 ≠ 0#u32) := by grind
  have notPair : ¬(w &&& 1056964608#u32 = 134217728#u32 ∧ w &&& 3214934016#u32 ≠ 136314880#u32) := by grind
  have notAtomic : ¬(w &&& 1059064832#u32 = 941621248#u32 ∧
      (((UScalar.mk (w.bv >>> 12) : U32) &&& 15#u32) ≤ 8#u32 ∨ w &&& 16776192#u32 = 10534912#u32)) := by
    rcases atomic with ne | ⟨gt, ne⟩
    · exact fun h => ne h.1
    · exact fun h => h.2.elim (not_le.mpr gt) ne
  simp only [stack_args.arm_alu_op, lift, bind_ok, is_arm_reg_alu_spec, alu,
    u32_shr_i32_val w 12#i32 ⟨w.bv >>> 12⟩ (by decide) (by decide) rfl,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, notReg, notPair, notAtomic,
    adr, lit, mov, imm, bits, ext, vec, aes, sha, simd, false_or, Bool.false_eq_true, ite_false]

end StackArgs
end inline_hook_core
