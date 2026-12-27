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
      (st.saved = 0#i32 ∨ st.saved = lo) ∧ st'.saved = lo) := by
  unfold stack_args.mem_store at h
  split at h
  · rename_i hfp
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
      exact ⟨⟨hwf.1, hwf.2.1, Or.inr hlo8⟩, rfl, rfl, rfl, rfl,
        (fun _ _ => ⟨hfp1, hw8, by scalar_tac, hadd, hsav, rfl⟩)⟩
    · ok_cases h
  · rename_i hnotfp
    obtain ⟨hit, hhit_eq, _⟩ := hits_saved_spec st lo hi hwf
    rw [hhit_eq] at h
    simp only [bind_ok] at h
    have hnot : ¬(is_fp = true ∧ st.fp ≠ 2#i32) := by
      intro ⟨h1, h2⟩; apply hnotfp; simp [h1, h2]
    split at h
    · obtain ⟨s8, _, h⟩ := unbind h
      split at h
      · ok_cases h
        exact ⟨⟨hwf.1, hwf.2.1, Or.inl rfl⟩, rfl, rfl, rfl, rfl,
          (fun h1 h2 => (hnot ⟨h1, h2⟩).elim)⟩
      · ok_cases h
    · ok_cases h
      exact ⟨hwf, rfl, rfl, rfl, rfl, (fun h1 h2 => (hnot ⟨h1, h2⟩).elim)⟩

theorem read_u32_bounds (b : Slice U8) (off : Usize) (v : U32)
    (h : stack_args.read_u32 b off = ok (some v)) :
    off.val + 4 ≤ b.length := by
  unfold stack_args.read_u32 at h
  opt_step v0 hv0 h
  obtain ⟨_, _, h⟩ := unbind h
  opt_step i1 hi1 h
  opt_step v1 hv1 h
  obtain ⟨_, _, h⟩ := unbind h
  opt_step i2 hi2 h
  opt_step v2 hv2 h
  obtain ⟨_, _, h⟩ := unbind h
  opt_step i3 hi3 h
  opt_step v3 hv3 h
  have hsum := usize_checked_add_some hi3
  have hlt := slice_get_u8_some hv3
  scalar_tac

/-! ### 2. x86-64 predicate specs, access width, SIB, LEA, MOV, and transfer soundness -/

theorem is_x86_grp_spec (op : U8) :
    ∃ b, stack_args.is_x86_grp op = ok b := ⟨_, rfl⟩

theorem is_x86_vec_spec (op : U8) :
    ∃ b, stack_args.is_x86_vec op = ok b := ⟨_, rfl⟩

theorem is_x86_noop_spec (op : U8) :
    ∃ b, stack_args.is_x86_noop op = ok b := by
  unfold stack_args.is_x86_noop; simp [lift]

theorem is_x86_byte_op_spec (op : U8) :
    ∃ b, stack_args.is_x86_byte_op op = ok b := by
  unfold stack_args.is_x86_byte_op; simp [lift]

theorem x86_access_width_spec (map op rex : U8) (op16 : Bool) (vex : U8) :
    ∃ w, stack_args.x86_access_width map op rex op16 vex = ok w ∧
      0 ≤ w.val ∧ w.val ≤ 64 ∧
      (vex = 2#u8 → w = 64#i32) ∧
      (vex = 1#u8 → w = 32#i32) ∧
      (vex = 0#u8 → map = 1#u8 → op = 174#u8 → w = 0#i32) := by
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
        obtain ⟨bop, hbop⟩ := is_x86_byte_op_spec op
        rw [hbop]; simp only [bind_ok]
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
                (fun h1 => (hv1 h1).elim), (fun _ _ hop => by contradiction)⟩
        · rename_i hm1
          exact ⟨16#i32, rfl, by decide, by decide, (fun h2 => (hv2 h2).elim),
            (fun h1 => (hv1 h1).elim), (fun _ hm => (hm1 hm).elim)⟩

theorem x86_sib_spec (md rmf rm sib rex : U8) (base index : Option U8)
    (h : stack_args.x86_sib md rmf rm sib rex = ok (base, index)) :
    (md = 3#u8 → base = none ∧ index = none) ∧
    (md ≠ 3#u8 → rmf ≠ 4#u8 → index = none) := by
  unfold stack_args.x86_sib at h
  split at h
  · rename_i h3
    ok_cases h
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hn => (hn h3).elim⟩
  · rename_i h3
    split at h
    · rename_i h4
      exact ⟨fun he => (h3 he).elim, fun _ hn => (hn h4).elim⟩
    · rename_i h4
      split at h <;> (ok_cases h; exact ⟨fun he => (h3 he).elim, fun _ _ => rfl⟩)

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

theorem x86_is_trap_spec (tail : Slice U8) (b : Bool)
    (h : stack_args.x86_is_trap tail = ok (some b)) :
    0 < tail.length := by
  unfold stack_args.x86_is_trap at h
  opt_step b0 hb0 h
  simp only [core.slice.Slice.first, core.slice.Slice.is_empty, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok] at hb0
  rcases ite_eq_ok hb0 with ⟨_, hb0⟩ | ⟨hne, _⟩
  · ok_cases hb0
  · have : tail.length ≠ 0 := by
      intro hz; apply hne
      simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
    omega

theorem x86_min_off_spec (st : stack_args.St) (m : I32)
    (h : stack_args.x86_min_off st = ok m) :
    (st.called = true → m = st.sp) ∧ m.val ≤ st.sp.val := by
  unfold stack_args.x86_min_off at h
  split at h
  · ok_cases h; exact ⟨fun _ => rfl, le_refl _⟩
  · rename_i hc
    have hnc : st.called = false := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      cases hc1 : st.called <;> simp_all
    have hs := value I32.sub_spec h
    refine ⟨fun ht => ?_, by scalar_tac⟩
    rw [hnc] at ht; cases ht

theorem step_x86_sound (tail : Slice U8) (st st' : stack_args.St)
    (cont : Bool) (tgt : Option Usize) (hwf : StWf st)
    (h : stack_args.step_x86 tail st = ok (some (st', cont, tgt))) :
    StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val < st'.pos.val) := by
  delta stack_args.step_x86 at h
  opt_step is_trap htrap h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h; exact ⟨hwf, id, (fun hf => by cases hf)⟩
  obtain ⟨rm, hrm, h⟩ := unbind h
  opt_step m hom h
  have hm_ok : rm = .Ok m := by
    cases rm <;> simp [core.result.Result.ok] at hom
    exact congrArg core.result.Result.Ok hom
  rw [hm_ok] at hrm
  have hmlen := decode_meta_length tail true m hrm
  iterate 4
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  obtain ⟨min_off, _, h⟩ := unbind h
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
    · ok_cases h; exact ⟨hwf1, fun _ => rfl, fun _ => hpos_lt⟩
    · obtain ⟨_, _, h⟩ := unbind h
      obtain ⟨_, _, h⟩ := unbind h
      opt_step tv htv h
      obtain ⟨_, _, h⟩ := unbind h
      ok_cases h
      exact ⟨hwf1, id, fun _ => hpos_lt⟩
  · cases hmmod : m.modrm with
    | none =>
      rw [hmmod] at h
      have hnm := x86_nomodrm_sound st1 st' m min_off cont tgt hwf1 h
      exact ⟨hnm.1, fun hc => by rw [hnm.2.2.1]; exact hc,
        fun _ => by rw [hnm.2.1]; exact hpos_lt⟩
    | some mm =>
      rw [hmmod] at h
      iterate 10
        obtain ⟨_, _, h⟩ := unbind h
      rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · ok_cases h
      rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · ok_cases h; exact ⟨hwf1, id, fun _ => hpos_lt⟩
      obtain ⟨bi, _, h⟩ := unbind h
      rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · ok_cases h
        · obtain ⟨_, _, h⟩ := unbind h
          opt_step stl hstl h
          ok_cases h
          have hl := x86_lea_sound st1 st' _ bi.1 bi.2 mm.disp _ _ hwf1 hstl
          exact ⟨hl.1, fun hc => by rw [hl.2.2.1]; exact hc,
            fun _ => by rw [hl.2.2.2.1]; exact hpos_lt⟩
      · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
        · obtain ⟨_, _, h⟩ := unbind h
          opt_step lohi hlohi h
          rcases lohi with ⟨lo, hi⟩
          have hhi : lo.val < hi.val → hi.val ≤ 0 := by
            have hma := mem_access_sound st1 bi.1 bi.2 mm.disp _ 4#u8 5#u8 min_off _ lo hi hlohi
            rcases hma.2.2.2.2 with ⟨h0, h1⟩ | ⟨_, _, hle⟩
            · rw [h0, h1]; intro hlt; scalar_tac
            · exact fun _ => hle
          rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · opt_step st2 hst2 h
            ok_cases h
            have hp := x86_plain_modrm_sound st1 st' _ mm tail lo hi hwf1 hhi hst2
            exact ⟨hp.1, fun hc => by rw [hp.2.2.1]; exact hc,
              fun _ => by rw [hp.2.1]; exact hpos_lt⟩
          · opt_step st2 hst2 h
            ok_cases h
            have he := x86_ext_modrm_sound st1 st' _ _ _ _ lo hi hwf1 hst2
            exact ⟨he.1, fun hc => by rw [he.2.2]; exact hc,
              fun _ => by rw [he.2.1]; exact hpos_lt⟩
        · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
          · opt_step st2 hst2 h
            ok_cases h
            have hp := x86_plain_modrm_sound st1 st' _ mm tail 0#i32 0#i32 hwf1 (fun hlt => by scalar_tac) hst2
            exact ⟨hp.1, fun hc => by rw [hp.2.2.1]; exact hc,
              fun _ => by rw [hp.2.1]; exact hpos_lt⟩
          · opt_step st2 hst2 h
            ok_cases h
            have he := x86_ext_modrm_sound st1 st' _ _ _ _ 0#i32 0#i32 hwf1 hst2
            exact ⟨he.1, fun hc => by rw [he.2.2]; exact hc,
              fun _ => by rw [he.2.1]; exact hpos_lt⟩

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

theorem arm_wb_sound (st : stack_args.St) (rn : U8) (md : U32) (off width lo hi nsp : I32)
    (hwf : StWf st)
    (h : stack_args.arm_wb st rn md off width = ok (some (lo, hi, nsp))) :
    nsp.val ≤ 0 ∧ (lo.val < hi.val → hi.val = lo.val + width.val ∧ hi.val ≤ 0) := by
  delta stack_args.arm_wb at h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · opt_step val hval h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hle, h⟩
    · ok_cases h
    · obtain ⟨minv, _, h⟩ := unbind h
      obtain ⟨disp, _, h⟩ := unbind h
      opt_step p hp h
      rcases p with ⟨p1, p2⟩
      have h' : ok (some (p1, p2, val)) = ok (some (lo, hi, nsp)) := h
      ok_cases h'
      exact ⟨by scalar_tac, arm_mem_hi_bound hp⟩
  · obtain ⟨minv, _, h⟩ := unbind h
    obtain ⟨disp, _, h⟩ := unbind h
    opt_step p hp h
    rcases p with ⟨p1, p2⟩
    have h' : ok (some (p1, p2, st.sp)) = ok (some (lo, hi, nsp)) := h
    ok_cases h'
    exact ⟨hwf.1, arm_mem_hi_bound hp⟩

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

theorem arm_pair_op_sound (st st' : stack_args.St) (w : U32) (rd rn rt2 : U8)
    (hwf : StWf st) (h : stack_args.arm_pair_op st w rd rn rt2 = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  delta stack_args.arm_pair_op at h
  obtain ⟨info, hinfo, h⟩ := unbind h
  iterate 6
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨hval, h⟩
  · ok_cases h
  have hvalid : info.2.2 = true := by
    simp only [Bool.or_eq_true, not_or] at hval
    cases hv : info.2.2 <;> simp_all
  have hw := arm_pair_info_spec w info.1 info.2.1 info.2.2 hinfo hvalid
  opt_step wbres hwbres h
  have hwb := arm_wb_sound st rn _ info.1 info.2.1 wbres.1 wbres.2.1 wbres.2.2 hwf hwbres
  obtain ⟨elem, helem, h⟩ := unbind h
  have hbounds : wbres.1.val < wbres.2.1.val →
      wbres.2.1.val = wbres.1.val + 2 * elem.val ∧ 0 < elem.val ∧ wbres.2.1.val ≤ 0 := by
    intro hlt
    have ⟨heq, hle⟩ := hwb.2 hlt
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
  exact ⟨haw.1, by rw [haw.2.1, hpm.2.1], by rw [haw.2.2, hpm.2.2]⟩

theorem arm_single_op_sound (st st' : stack_args.St) (w : U32) (rd rn : U8) (uimm : Bool)
    (hwf : StWf st) (h : stack_args.arm_single_op st w rd rn uimm = ok (some st')) :
    StWf st' ∧ st'.pos = st.pos ∧ st'.called = st.called := by
  delta stack_args.arm_single_op at h
  obtain ⟨info, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨md, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
  obtain ⟨off, _, h⟩ := unbind h
  opt_step wbres hwbres h
  have hwb := arm_wb_sound st rn md off info.2.1 wbres.1 wbres.2.1 wbres.2.2 hwf hwbres
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · opt_step s1 hs1 h
    have hml := mem_load_sound st s1 wbres.1 wbres.2.1 _ true hwf hs1
    have haw := arm_apply_wb_sound s1 st' rn _ st.fp off wbres.2.2 hml.1 h
    exact ⟨haw.1, by rw [haw.2.1, hml.2.2.2.2.1], by rw [haw.2.2, hml.2.2.2.1]⟩
  · opt_step s1 hs1 h
    have hms := mem_store_sound st s1 wbres.1 wbres.2.1 _ _ hwf (fun hl => (hwb.2 hl).2) hs1
    have haw := arm_apply_wb_sound s1 st' rn _ st.fp off wbres.2.2 hms.1 h
    exact ⟨haw.1, by rw [haw.2.1, hms.2.2.2.2.1], by rw [haw.2.2, hms.2.2.2.1]⟩

theorem is_arm_reg_alu_spec (w : U32) :
    ∃ b, stack_args.is_arm_reg_alu w = ok b := by
  unfold stack_args.is_arm_reg_alu
  simp [lift]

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
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨⟨_, _, _, _⟩, _, h⟩ := unbind h
    rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h; exact finish_fp h
  obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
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
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h; exact ⟨hwf, rfl, rfl⟩
    · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h; obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h; exact ⟨hwf, rfl, rfl⟩
    · ok_cases h
  · ok_cases h

theorem step_arm_sound (tail : Slice U8) (st st' : stack_args.St)
    (cont : Bool) (tgt : Option Usize) (hwf : StWf st)
    (h : stack_args.step_arm tail st = ok (some (st', cont, tgt))) :
    StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val + 4 = st'.pos.val) := by
  delta stack_args.step_arm at h
  opt_step w hw h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h; exact ⟨hwf, id, (fun hf => by cases hf)⟩
    · ok_cases h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h; exact ⟨hwf, id, (fun hf => by cases hf)⟩
  opt_step p1 hp1 h
  have hp1_val := usize_checked_add_some hp1
  let st1 : stack_args.St := { st with pos := p1 }
  have hwf1 : StWf st1 := hwf
  iterate 12
    obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, _, h⟩ := unbind h
    opt_step tv htv h
    obtain ⟨_, _, h⟩ := unbind h
    ok_cases h
    exact ⟨hwf1, id, (fun hf => by cases hf)⟩
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · ok_cases h
    exact ⟨hwf1, fun _ => rfl, fun _ => hp1_val.symm⟩
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
  · rcases ite_eq_ok h with ⟨_, h⟩ | ⟨_, h⟩
    · ok_cases h
    · obtain ⟨_, _, h⟩ := unbind h
      opt_step tv htv h
      obtain ⟨_, _, h⟩ := unbind h
      ok_cases h
      exact ⟨hwf1, id, fun _ => hp1_val.symm⟩
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨_, _, h⟩ := unbind h
  opt_step st2 hst2 h
  ok_cases h
  have hst2_ok : StWf st' ∧ st'.pos = p1 ∧ st'.called = st.called := by
    rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
    · ok_cases hst2; exact ⟨hwf1, rfl, rfl⟩
    · obtain ⟨_, _, hst2⟩ := unbind hst2
      rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
      · exact arm_add_imm_sound st1 st' w _ _ hwf1 hst2
      · obtain ⟨_, _, hst2⟩ := unbind hst2
        rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
        · exact arm_pair_op_sound st1 st' w _ _ _ hwf1 hst2
        · obtain ⟨_, _, hst2⟩ := unbind hst2
          rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
          · exact arm_single_op_sound st1 st' w _ _ true hwf1 hst2
          · obtain ⟨_, _, hst2⟩ := unbind hst2
            obtain ⟨_, _, hst2⟩ := unbind hst2
            rcases ite_eq_ok hst2 with ⟨_, hst2⟩ | ⟨_, hst2⟩
            · exact arm_single_op_sound st1 st' w _ _ false hwf1 hst2
            · exact arm_alu_op_sound st1 st' w _ _ _ _ hwf1 hst2
  exact ⟨hst2_ok.1, fun hc => by rw [hst2_ok.2.2]; exact hc,
    fun _ => by rw [hst2_ok.2.1]; exact hp1_val.symm⟩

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
    (cont = true → st.pos.val < st'.pos.val) := by
  unfold stack_args.step_one at h
  split at h
  · have ha := step_arm_sound tail st st' cont tgt hwf h
    exact ⟨ha.1, ha.2.1, fun hc => by have := ha.2.2 hc; omega⟩
  · exact step_x86_sound tail st st' cont tgt hwf h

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

/-- Full worklist-loop soundness: starting from any well-formed state, worklist, and seen table,
    every accepted transition executes strictly inside `code`, succeeds under `step_one`,
    preserves `StWf`, and ensures every branch target is in `code`. -/
theorem register_only_loop_sound
    (code : Slice U8) (arm : Bool)
    (work : Array stack_args.St 32#usize) (seen : Array stack_args.St 64#usize)
    (wl sl n : Usize) (st : stack_args.St) (cont : Bool)
    (hwf : StWf st) (hwork : WorkWf code.length work wl) (_hseen : SeenWf code.length seen sl)
    (h : stack_args.register_only_loop code arm work seen wl sl n st cont = ok true) :
    (cont = false ∧ wl = 0#usize) ∨
    (n.val < 256 ∧ ∃ cur tail next c tgt,
      StWf cur ∧ cur.pos.val < code.length ∧
      core.slice.Slice.get
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        code { start := cur.pos } = ok (some tail) ∧
      0 < tail.length ∧
      stack_args.step_one tail cur arm = ok (some (next, c, tgt)) ∧
      StWf next ∧
      (c = true → cur.pos.val < next.pos.val) ∧
      (∀ pos, tgt = some pos → pos.val < code.length)) := by
  unfold stack_args.register_only_loop loop at h
  obtain ⟨step, hstep, h⟩ := unbind h
  dsimp only at hstep
  unfold stack_args.register_only_loop.body at hstep
  split at hstep
  · split at hstep
    · ok_cases hstep; simp at h
    rename_i hn
    have hnlt : n.val < 256 := by scalar_tac
    obtain ⟨n1, _, hstep⟩ := unbind hstep
    obtain ⟨ot, hot, hstep⟩ := unbind hstep
    cases ot with
    | none => ok_cases hstep; simp at h
    | some tail =>
      have ⟨hle, hlen⟩ := slice_range_from_some hot
      simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
        rust_primitives.slice.slice_length, bind_ok] at hstep
      split at hstep
      · ok_cases hstep; simp at h
      rename_i hne
      have htpos : 0 < tail.length := by
        have : tail.length ≠ 0 := by
          intro hz; apply hne
          simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
        omega
      have hposlt : st.pos.val < code.length := by omega
      obtain ⟨ost, host, hstep⟩ := unbind hstep
      cases ost with
      | none => ok_cases hstep; simp at h
      | some res =>
        obtain ⟨next, c, tgt⟩ := res
        have hs1 := step_one_sound tail st next arm c tgt hwf host
        refine Or.inr ⟨hnlt, st, tail, next, c, tgt, hwf, hposlt, hot, htpos, host,
          hs1.1, hs1.2.2, ?_⟩
        intro pos htgt
        rw [htgt] at hstep
        obtain ⟨⟨b1, _, _, _, _⟩, hpt, hstep⟩ := unbind hstep
        rcases ite_eq_ok hstep with ⟨hb1, _⟩ | ⟨_, hstep⟩
        · unfold stack_args.push_target at hpt
          rcases ite_eq_ok hpt with ⟨_, hpt⟩ | ⟨hge, _⟩
          · ok_cases hpt; cases hb1
          · scalar_tac
        · ok_cases hstep; simp at h
  · rename_i hncont
    have hcf : cont = false := by cases cont <;> simp_all
    split at hstep
    · rename_i hwl0; exact Or.inl ⟨hcf, hwl0⟩
    · rename_i hwlne
      obtain ⟨wl1, hwl1, hstep⟩ := unbind hstep
      have hwl1v : wl1.val = wl.val - 1 := by
        have := value Usize.sub_spec hwl1; scalar_tac
      have hwl1lt : wl1.val < wl.val := by scalar_tac
      obtain ⟨s, hs, hstep⟩ := unbind hstep
      obtain ⟨o, ho, hstep⟩ := unbind hstep
      cases o with
      | none => ok_cases hstep; simp at h
      | some init =>
        dsimp only at hstep
        have hinit_wf : StWf init := by
          simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice] at hs
          ok_cases hs
          simp only [core.slice.Slice.get,
            core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
            rust_primitives.slice.slice_length, bind_ok] at ho
          split at ho
          · have hidx : wl1.val < work.val.length := by have := work.property; have := hwork.1; scalar_tac
            have hget : work.to_slice.index_usize wl1 = ok (work.val[wl1.val]'hidx) := by
              simp [Slice.index_usize, Array.to_slice, List.getElem?_eq_getElem hidx]
            simp only [rust_primitives.slice.slice_index, hget, bind_ok] at ho
            ok_cases ho
            exact (hwork.2 wl1.val hwl1lt hidx).1
          · ok_cases ho
        split at hstep
        · ok_cases hstep; simp at h
        rename_i hn
        have hnlt : n.val < 256 := by scalar_tac
        obtain ⟨n1, _, hstep⟩ := unbind hstep
        obtain ⟨ot, hot, hstep⟩ := unbind hstep
        cases ot with
        | none => ok_cases hstep; simp at h
        | some tail =>
          have ⟨hle, hlen⟩ := slice_range_from_some hot
          simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
            rust_primitives.slice.slice_length, bind_ok] at hstep
          split at hstep
          · ok_cases hstep; simp at h
          rename_i hne
          have htpos : 0 < tail.length := by
            have : tail.length ≠ 0 := by
              intro hz; apply hne
              simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
            omega
          have hposlt : init.pos.val < code.length := by omega
          obtain ⟨ost, host, hstep⟩ := unbind hstep
          cases ost with
          | none => ok_cases hstep; simp at h
          | some res =>
            obtain ⟨next, c, tgt⟩ := res
            have hs1 := step_one_sound tail init next arm c tgt hinit_wf host
            refine Or.inr ⟨hnlt, init, tail, next, c, tgt, hinit_wf, hposlt, hot, htpos, host,
              hs1.1, hs1.2.2, ?_⟩
            intro pos htgt
            rw [htgt] at hstep
            obtain ⟨⟨b1, _, _, _, _⟩, hpt, hstep⟩ := unbind hstep
            rcases ite_eq_ok hstep with ⟨hb1, _⟩ | ⟨_, hstep⟩
            · unfold stack_args.push_target at hpt
              rcases ite_eq_ok hpt with ⟨_, hpt⟩ | ⟨hge, _⟩
              · ok_cases hpt; cases hb1
              · scalar_tac
            · ok_cases hstep; simp at h

/-- End-to-end soundness of `stack_args.register_only`:
    Whenever `register_only code entry arm = ok true`, `entry` is strictly inside `code`,
    `entry_start` resolves to `start` (either `entry` or `entry + 4` past x86 `endbr64`),
    and the explored entry block executes inside `code` with a valid `step_one` transition
    whose branch target (if any) lies strictly inside `code`. -/
theorem register_only_sound (code : Slice U8) (entry : Usize) (arm : Bool)
    (h : stack_args.register_only code entry arm = ok true) :
    entry.val < code.length ∧
    ∃ start, stack_args.entry_start code entry arm = ok (some start) ∧
      (start = entry ∨ (arm = false ∧ start.val = entry.val + 4)) ∧
      ∃ init tail next cont tgt,
        init.pos.val < code.length ∧
        core.slice.Slice.get
          (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
          code { start := init.pos } = ok (some tail) ∧
        0 < tail.length ∧
        stack_args.step_one tail init arm = ok (some (next, cont, tgt)) ∧
        (∀ pos, tgt = some pos → pos.val < code.length) := by
  unfold stack_args.register_only at h
  obtain ⟨os, hos, h⟩ := unbind h
  cases os with
  | none => ok_cases h
  | some start =>
    have ⟨hent, hst_eq⟩ := entry_start_spec code entry start arm hos
    obtain ⟨work, _, h⟩ := unbind h
    obtain ⟨seen, _, h⟩ := unbind h
    unfold stack_args.register_only_loop loop at h
    obtain ⟨step, hstep, h⟩ := unbind h
    dsimp only at hstep
    unfold stack_args.register_only_loop.body at hstep
    simp only [Bool.false_eq_true, ite_false, show (1#usize = 0#usize) = false by decide] at hstep
    obtain ⟨wl1, _, hstep⟩ := unbind hstep
    obtain ⟨_, _, hstep⟩ := unbind hstep
    obtain ⟨o, _, hstep⟩ := unbind hstep
    cases o with
    | none => ok_cases hstep; simp at h
    | some init =>
      simp only [show ¬((0#usize : Usize) ≥ 256#usize) by scalar_tac, ite_false] at hstep
      obtain ⟨_, _, hstep⟩ := unbind hstep
      obtain ⟨ot, hot, hstep⟩ := unbind hstep
      cases ot with
      | none => ok_cases hstep; simp at h
      | some tail =>
        have ⟨hle, hlen⟩ := slice_range_from_some hot
        simp only [core.slice.Slice.is_empty, core.slice.Slice.len,
          rust_primitives.slice.slice_length, bind_ok] at hstep
        split at hstep
        · ok_cases hstep; simp at h
        rename_i hne
        have htpos : 0 < tail.length := by
          have : tail.length ≠ 0 := by
            intro hz; apply hne
            simp [show tail.len = 0#usize from UScalar.eq_of_val_eq (by scalar_tac)]
          omega
        have hposlt : init.pos.val < code.length := by omega
        obtain ⟨ost, host, hstep⟩ := unbind hstep
        cases ost with
        | none => ok_cases hstep; simp at h
        | some res =>
          obtain ⟨next, cont, tgt⟩ := res
          refine ⟨hent, start, hos, hst_eq, init, tail, next, cont, tgt,
            hposlt, hot, htpos, host, ?_⟩
          intro pos htgt
          rw [htgt] at hstep
          obtain ⟨⟨b1, _, _, _, _⟩, hpt, hstep⟩ := unbind hstep
          rcases ite_eq_ok hstep with ⟨hb1, _⟩ | ⟨_, hstep⟩
          · unfold stack_args.push_target at hpt
            rcases ite_eq_ok hpt with ⟨_, hpt⟩ | ⟨hge, _⟩
            · ok_cases hpt; cases hb1
            · scalar_tac
          · ok_cases hstep; simp at h

/-! ### 5. Concrete adversarial rejection witnesses directly on extracted Rust code -/

/-- Reading a caller stack argument (`[rsp + 8]` at `sp = 0`) is rejected. -/
theorem reject_caller_stack_read :
    stack_args.mem_access
      { pos := 0#usize, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
      (some 4#u8) none 8#i32 8#i32 4#u8 5#u8 (-128)#i32 false = ok none := by
  have h1 : (0#32).saddOverflow 8#32 = false := by decide
  have h2 : (8#32).saddOverflow 8#32 = false := by decide
  simp [stack_args.mem_access, stack_args.range_ok, opt_u8_eq_spec,
    core.num.I32.checked_add, core.num.I32.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_i32, IScalar.overflowing_add,
    h1, h2, opt_try_some]
  decide

/-- Using `RSP` as a SIB index register (`[rax + rsp]`) is rejected. -/
theorem reject_sp_in_sib_index :
    stack_args.mem_access
      { pos := 0#usize, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
      (some 0#u8) (some 4#u8) 0#i32 8#i32 4#u8 5#u8 (-128)#i32 false = ok none := by
  simp [stack_args.mem_access]

/-- Loading the spilled synthetic caller FP into a non-FP register (`push rbp; mov rax, [rsp]`) is rejected. -/
theorem reject_saved_fp_leak :
    stack_args.mem_load
      { pos := 0#usize, sp := (-8)#i32, fp := 1#i32, saved := (-8)#i32, called := false }
      (-8)#i32 0#i32 false true = ok none := by
  have hadd : ((-8)#i32 + 8#i32) = ok 0#i32 := by
    obtain ⟨z, hz, hzv⟩ := i32_add_ok (-8)#i32 8#i32 (by scalar_tac) (by scalar_tac)
    have : z = 0#i32 := IScalar.eq_of_val_eq (by scalar_tac)
    rwa [this] at hz
  simp [stack_args.mem_load, stack_args.hits_saved, stack_args.overlap, hadd]

/-- `0x0f 0xae` (FXSAVE/XSAVE) reports access width 0 and is rejected by `mem_access`. -/
theorem reject_fxsave_width :
    stack_args.x86_access_width 1#u8 174#u8 0#u8 false 0#u8 = ok 0#i32 := by
  simp [stack_args.x86_access_width, lift]

/-- Escaping `RSP` into a general-purpose register (`mov rax, rsp`) is rejected. -/
theorem reject_sp_escape_mov :
    stack_args.x86_mov_rr
      { pos := 0#usize, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
      0#u8 4#u8 true false = ok none := by
  simp [stack_args.x86_mov_rr]

/-- Red-zone access after a `call` (`called = true`) is disabled (`min_off = sp = 0`) and rejected. -/
theorem reject_redzone_after_call :
    stack_args.x86_min_off
      { pos := 0#usize, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := true } = ok 0#i32 ∧
    stack_args.mem_access
      { pos := 0#usize, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := true }
      (some 4#u8) none (-8)#i32 8#i32 4#u8 5#u8 0#i32 false = ok none := by
  constructor
  · simp [stack_args.x86_min_off]
  · have h1 : (0#32).saddOverflow 4294967288#32 = false := by decide
    have h2 : (4294967288#32).saddOverflow 8#32 = false := by decide
    simp [stack_args.mem_access, stack_args.range_ok, opt_u8_eq_spec,
      core.num.I32.checked_add, core.num.I32.overflowing_add,
      rust_primitives.arithmetic.overflowing_add_i32, IScalar.overflowing_add,
      h1, h2, opt_try_some]
    decide

end StackArgs
end inline_hook_core
