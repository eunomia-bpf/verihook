import InlineHookCore.Verification.ProofObligations

namespace inline_hook_core.Live
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
set_option maxHeartbeats 2000000

def LastClose (line : Slice U8) (after limit : Usize) : Prop :=
  (∃ i : Usize, i.val + 1 = after.val ∧ Slice.index_usize line i = ok 41#u8) ∧
  ∀ j : Usize, after.val ≤ j.val → j.val < limit.val → Slice.index_usize line j ≠ ok 41#u8

private theorem last_close (line : Slice U8) (pos after : Usize) (nz : after ≠ 0#usize)
    (h : maps.stat_field_loop0 line pos = ok after) : LastClose line after pos := by
  unfold maps.stat_field_loop0 at h
  unfold loop at h
  obtain ⟨step,hs,h⟩ := unbind h
  unfold maps.stat_field_loop0.body at hs
  split at hs
  · obtain ⟨i,hi,hs⟩ := unbind hs
    have dec := value Usize.sub_spec hi
    obtain ⟨ch,hch,hs⟩ := unbind hs
    split at hs
    · simp at hs
      subst step
      obtain ⟨found, last⟩ := last_close line i after nz h
      refine ⟨found, ?_⟩
      intro j lo lt
      by_cases eq : j = i
      · subst j
        simp_all
      exact last j lo (by scalar_tac)
    · simp at hs
      subst step
      simp at h
      subst after
      exact ⟨⟨i, by scalar_tac, by rw [hch]; congr 1; scalar_tac⟩, by intros; omega⟩
  · simp at hs
    subst step
    simp at h
    subst after
    scalar_tac
termination_by pos.val
decreasing_by scalar_tac

def StatSpace (ch : U8) : Prop := ch = 32#u8 ∨ (9#u8 ≤ ch ∧ ch ≤ 13#u8)

-- Read from pos with a token beginning at start. Only a nonempty token
-- followed by whitespace consumes one of the remaining fields to skip.
inductive StatField (line : Slice U8) (lo hi : Usize) : Usize → Usize → Nat → Prop where
  | eof : hi = line.len → StatField line lo hi hi lo 0
  | stop {ch} : Slice.index_usize line hi = ok ch → StatSpace ch → lo < hi →
      StatField line lo hi hi lo 0
  | byte {i j a n ch} : Slice.index_usize line i = ok ch → ¬ StatSpace ch →
      j.val = i.val + 1 → StatField line lo hi j a n → StatField line lo hi i a n
  | space {i j n ch} : Slice.index_usize line i = ok ch → StatSpace ch →
      j.val = i.val + 1 → StatField line lo hi j j n → StatField line lo hi i i n
  | skip {i j a n ch} : Slice.index_usize line i = ok ch → StatSpace ch → a < i →
      j.val = i.val + 1 → StatField line lo hi j j n → StatField line lo hi i a (n+1)

private theorem stat_field (line : Slice U8) (pos skip start lo hi : Usize)
    (le : start ≤ pos) (bound : pos ≤ line.len)
    (h : maps.stat_field_loop1 line skip pos start = ok (0#usize, hi, lo)) :
    StatField line lo hi pos start skip.val := by
  unfold maps.stat_field_loop1 at h
  unfold loop at h
  obtain ⟨step,hs,h⟩ := unbind h
  simp only [maps.stat_field_loop1.body, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok] at hs
  split at hs
  · obtain ⟨ch,hch,hs⟩ := unbind hs
    obtain ⟨b,hb,hs⟩ := unbind hs
    have space : b = true ↔ StatSpace ch := by
      unfold StatSpace
      split at hb
      · simp at hb
        subst b
        exact iff_of_true rfl (.inl rfl)
      · have ne : ch ≠ 32#u8 := by assumption
        simp only [ne, false_or]
        split at hb
        · split at hb <;> simp_all
        · simp_all
    split at hs
    · have sep := space.mp (by assumption)
      split at hs
      · split at hs
        · simp at hs
          subst step
          simp at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .stop hch sep (by assumption)
        · obtain ⟨n,hn,hs⟩ := unbind hs
          obtain ⟨j,hj,hs⟩ := unbind hs
          have := value Usize.sub_spec hn
          have inc := value Usize.add_spec hj
          simp at hs
          subst step
          rw [show skip.val = n.val + 1 by scalar_tac]
          exact .skip hch sep (by assumption) (by scalar_tac)
            (stat_field line j n j lo hi le_rfl (by scalar_tac) h)
      · obtain ⟨j,hj,hs⟩ := unbind hs
        have inc := value Usize.add_spec hj
        simp at hs
        subst step
        have eq : start = pos := by scalar_tac
        rw [eq]
        exact .space hch sep (by scalar_tac)
          (stat_field line j skip j lo hi le_rfl (by scalar_tac) h)
    · obtain ⟨j,hj,hs⟩ := unbind hs
      have inc := value Usize.add_spec hj
      simp at hs
      subst step
      exact .byte hch (mt space.mpr (by assumption)) (by scalar_tac)
        (stat_field line j skip start lo hi (by scalar_tac) (by scalar_tac) h)
  · simp at hs
    subst step
    simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .eof (by scalar_tac)
termination_by Usize.max - pos.val
decreasing_by all_goals scalar_tac

theorem stat_unterminated (line : Slice U8) (h : line.val.getLast? ≠ some 10#u8) :
    (∀ skip, maps.stat_field line skip = ok .None) ∧
    maps.parse_stat_starttime line = ok .None := by
  have field : ∀ skip, maps.stat_field line skip = ok .None := by
    intro skip
    simp only [maps.stat_field, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
    split
    · rfl
    have pos : 0 < line.val.length := by scalar_tac
    obtain ⟨i,sub⟩ : ∃ i : Usize, line.len - 1#usize = ok i := by
      change ∃ i, UScalar.sub _ _ = ok i
      rw [UScalar.sub, ite_eq_right (by scalar_tac)]
      exact ⟨_, rfl⟩
    have dec : i.val = line.val.length - 1 := by
      have := value Usize.sub_spec sub
      scalar_tac
    have last : Slice.index_usize line i = ok line.val[line.val.length - 1] := by
      simp [Slice.index_usize, dec, List.getElem?_eq_getElem (by omega : line.val.length - 1 < line.val.length)]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    simp only [sub, last, bind_ok]
    split
    · rfl
    · exfalso
      apply h
      congr 1
      scalar_tac
  refine ⟨field, ?_⟩
  simp [maps.parse_stat_starttime, field,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

def StatToken (line : Slice U8) (skip : Nat) (token : Slice U8) : Prop :=
  line.val.getLast? = some 10#u8 ∧
  ∃ after lo hi, LastClose line after line.len ∧ StatField line lo hi after after skip ∧
    core.slice.Slice.get (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      line {start := lo, «end» := hi} = ok (some token)

theorem stat_field_spec (line : Slice U8) (skip : Usize) (token : Slice U8)
    (h : maps.stat_field line skip = ok (.Some token)) : StatToken line skip.val token := by
  simp only [maps.stat_field, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok] at h
  split at h
  · simp at h
  obtain ⟨i,hi,h⟩ := unbind h
  obtain ⟨ch,hch,h⟩ := unbind h
  split at h
  · simp at h
  constructor
  · have dec := value Usize.sub_spec hi
    obtain ⟨lt,eq⟩ := value (Slice.index_usize_spec line i) hch
    rw [List.getLast?_eq_getElem?, show line.val.length - 1 = i.val by scalar_tac,
      List.getElem?_eq_getElem lt, ← eq]
    congr 1
    scalar_tac
  obtain ⟨after,ha,h⟩ := unbind h
  split at h
  · simp at h
  have last := last_close line line.len after (by assumption) ha
  obtain ⟨⟨remaining,hi,lo⟩,hs,h⟩ := unbind h
  simp at h
  split at h
  case isFalse => simp at h
  have zero : remaining = 0#usize := by scalar_tac
  subst remaining
  refine ⟨after,lo,hi,last,stat_field line after skip after lo hi le_rfl ?_ hs,h⟩
  obtain ⟨i,hi,idx⟩ := last.1
  obtain ⟨lt,_⟩ := value (Slice.index_usize_spec line i) idx
  scalar_tac

theorem parse_stat_starttime_spec (line : Slice U8) (time : Usize)
    (h : maps.parse_stat_starttime line = ok (.Some time)) :
    ∃ token, StatToken line 19 token ∧ maps.parse_uint token 10#u32 = ok (.Ok time) := by
  unfold maps.parse_stat_starttime at h
  obtain ⟨o,ho,h⟩ := unbind h
  cases o <;> simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at h
  obtain ⟨r,hr,h⟩ := unbind h
  cases r <;> simp [core.result.Result.ok] at h
  subst time
  exact ⟨_,stat_field_spec line 19#usize _ ho,hr⟩

private lemma ok_of_spec {α : Type} (m : RustM α) {p : α → Prop} {q : Std.Error → Prop}
    (hs : WP.partialSpec m p q False) (hq : ∀ e, ¬ q e) :
    ∃ x, m = ok x ∧ p x := by
  cases m using RustM.cases
  · exact ⟨_, rfl, by simpa [WP.partialSpec_ok] using hs⟩
  · exact (hq _ (by simpa [WP.partialSpec] using hs)).elim
  · exact (by simp [WP.partialSpec_div] at hs : False).elim

lemma usize_sub_ok {x y : Usize} (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hp⟩ := ok_of_spec (x - y) Usize.sub_spec (fun e he => by
    cases e <;> simp at he; scalar_tac)
  exact ⟨z, hz, hp.1⟩

private lemma usize_add_ok {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (x + y) Usize.add_spec (fun e he => by
    cases e <;> simp at he; scalar_tac)

private lemma usize_rem_ok {x y : Usize} (h : y.val ≠ 0) :
    ∃ z : Usize, x % y = ok z ∧ z.val = x.val % y.val :=
  ok_of_spec (x % y) (Usize.rem_spec x) (fun e he => by
    cases e <;> simp at he; scalar_tac)

private lemma usize_div_ok {x y : Usize} (h : y.val ≠ 0) :
    ∃ z : Usize, x / y = ok z ∧ z.val = x.val / y.val :=
  ok_of_spec (x / y) (Usize.div_spec x) (fun e he => by
    cases e <;> simp at he; scalar_tac)

private lemma u8_add_ok {x y : U8} (h : x.val + y.val ≤ U8.max) :
    ∃ z : U8, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (x + y) U8.add_spec (fun e he => by
    cases e <;> simp at he; scalar_tac)

private lemma listN_fromList_toList {α : Type} (l : List α) :
    (Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

private lemma listN_cast_toList {α : Type} {n m : Nat} (h : n = m) (l : Data.ListN.ListN α n) :
    (cast (congrArg (Data.ListN.ListN α) h) l).toList = l.toList := by
  subst h; rfl

private lemma array_update_ok {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (v : α)
    (h : i.val < n.val) :
    ∃ b : Std.Array α n, Array.update a i v = ok b ∧ b.val = a.val.set i.val v := by
  have hlen : i.val < a.val.length := by simpa [a.property] using h
  refine ⟨Array.from (a.val.set i.val v) (by simp [a.property]), ?_, ?_⟩
  · unfold Array.update
    have hget : a[i]? = some a.val[i.val] := by
      change a.val[i.val]? = some a.val[i.val]
      exact List.getElem?_eq_getElem hlen
    rw [hget]
  · simp only [Array.val, Array.from]
    rw [listN_cast_toList (by simp; exact a.property), listN_fromList_toList]


-- A non-digit has value 16, outside both supported bases.
def digit (c : U8) : Nat :=
  if 48 ≤ c.val ∧ c.val ≤ 57 then c.val - 48
  else if 97 ≤ c.val ∧ c.val ≤ 102 then c.val - 97 + 10
  else if 65 ≤ c.val ∧ c.val ≤ 70 then c.val - 65 + 10
  else 16

def positional (r : Nat) (xs : List U8) (a : Nat := 0) : Nat :=
  xs.foldl (fun n c => n * r + digit c) a

open ControlFlow

private abbrev UIntStep := ControlFlow (Usize × Usize) (core.result.Result Usize I32)

private def accumulate (acc base d i : Usize) : RustM UIntStep := do
  let o ← core.num.Usize.checked_mul acc base
  match o with
  | .None => ok (done (.Err abi.EBUSY))
  | .Some v =>
    let o' ← core.num.Usize.checked_add v d
    match o' with
    | .None => ok (done (.Err abi.EBUSY))
    | .Some v' =>
      let j ← i + 1#usize
      ok (cont (v', j))

private def advance (n : Nat) (j : Usize) : UIntStep :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then cont (Usize.ofNatCore n h, j)
  else done (.Err abi.EBUSY)

private def checked (n : Nat) : RustM (core.option.Option Usize) :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then ok (.Some (Usize.ofNatCore n h))
  else ok .None

private theorem mul_checked (a b : Usize) :
    core.num.Usize.checked_mul a b = checked (a.val * b.val) := by
  simp only [core.num.Usize.checked_mul, core.num.Usize.overflowing_mul,
    rust_primitives.arithmetic.overflowing_mul_usize, uoverflowing_mul, bind_ok]
  change (if decide (2 ^ UScalarTy.Usize.numBits ≤ a.val * b.val)
    then (ok .None : RustM (core.option.Option Usize)) else ok (.Some ⟨BitVec.ofNat _ (a.val * b.val)⟩)) = _
  simp only [checked, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega | simp [Usize.ofNatCore, UScalar.ofNatCore, BitVec.ofFin_eq_ofNat]

private theorem add_checked (a b : Usize) :
    core.num.Usize.checked_add a b = checked (a.val + b.val) := by
  simp only [core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, UScalar.overflowing_add, bind_ok]
  change (if decide (2 ^ UScalarTy.Usize.numBits ≤ a.val + b.val)
    then (ok .None : RustM (core.option.Option Usize)) else ok (.Some ⟨a.bv + b.bv⟩)) = _
  simp only [checked, decide_eq_true_eq]
  split_ifs <;> try first | rfl | omega
  congr 2
  apply UScalar.eq_of_val_eq
  rw [Usize.ofNatCore_val_eq]
  exact (BitVec.toNat_add _ _).trans (Nat.mod_eq_of_lt (by assumption))

private theorem accumulate_spec (acc base d i j : Usize) (inc : i + 1#usize = ok j) :
    accumulate acc base d i = ok (advance (acc.val * base.val + d.val) j) := by
  simp only [accumulate, mul_checked, checked]
  split
  · simp only [bind_ok, add_checked, Usize.ofNatCore_val_eq, checked, advance]
    split <;> simp [inc]
  · rw [advance, dite_eq_right (by omega)]
    simp only [bind_ok]

private theorem byte_at (s : Slice U8) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem u8_sub_ok {x y : U8} (h : y.val ≤ x.val) :
    ∃ z : U8, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z,hz,hp⟩ := ok_of_spec (x - y) U8.sub_spec (fun e he => by
    cases e <;> simp at he; scalar_tac)
  exact ⟨z,hz,hp.1⟩


private theorem uint_body (s : Slice U8) (r : U32) (base a i j : Usize)
    (hr : r = 10#u32 ∨ r = 16#u32) (hb : base.val = r.val)
    (lt : i.val < s.val.length) (inc : i + 1#usize = ok j) :
    maps.parse_uint_loop0.body s r base a i =
      ok (if digit s.val[i.val] < r.val then advance (a.val * r.val + digit s.val[i.val]) j
        else done (.Err abi.EBUSY)) := by
  have hi : i < s.len := by scalar_tac
  simp only [maps.parse_uint_loop0.body, core.slice.Slice.len, rust_primitives.slice.slice_length,
    bind_ok, hi, ↓reduceIte, byte_at s i lt]
  generalize s.val[i.val] = c
  by_cases dec : 48#u8 ≤ c ∧ c ≤ 57#u8
  · obtain ⟨d,hd,hv⟩ := u8_sub_ok (x := c) (y := 48#u8) (by scalar_tac)
    have eq : (UScalar.cast .Usize d).val = digit c := by
      rw [digit, ite_eq_left (by scalar_tac)]
      scalar_tac
    have hdigit : digit c < r.val := by rw [← eq]; rcases hr with rfl|rfl <;> scalar_tac
    simp only [dec.1, dec.2, ↓reduceIte, hd, lift, bind_ok, hdigit]
    exact (accumulate_spec a base (UScalar.cast .Usize d) i j inc).trans (by rw [hb,eq])
  by_cases lower : 97#u8 ≤ c ∧ c ≤ 102#u8 ∧ r = 16#u32
  · obtain ⟨b,hs,hs'⟩ := u8_sub_ok (x := c) (y := 97#u8) (by scalar_tac)
    obtain ⟨d,hd,hv⟩ := u8_add_ok (x := b) (y := 10#u8) (by scalar_tac)
    have eq : (UScalar.cast .Usize d).val = digit c := by
      rw [digit, ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]
      scalar_tac
    have hdigit : digit c < r.val := by rw [← eq]; scalar_tac
    rw [ite_eq_left hdigit]
    simp only [show 48#u8 ≤ c by scalar_tac, show ¬ c ≤ 57#u8 by scalar_tac,
      lower.1, lower.2.1, lower.2.2, ↓reduceIte, hs, hd, lift, bind_ok]
    exact (accumulate_spec a base (UScalar.cast .Usize d) i j inc).trans (by rw [hb,eq,lower.2.2])
  by_cases upper : 65#u8 ≤ c ∧ c ≤ 70#u8 ∧ r = 16#u32
  · obtain ⟨b,hs,hs'⟩ := u8_sub_ok (x := c) (y := 65#u8) (by scalar_tac)
    obtain ⟨d,hd,hv⟩ := u8_add_ok (x := b) (y := 10#u8) (by scalar_tac)
    have eq : (UScalar.cast .Usize d).val = digit c := by
      rw [digit, ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac)]
      scalar_tac
    have hdigit : digit c < r.val := by rw [← eq]; scalar_tac
    rw [ite_eq_left hdigit]
    simp only [show 48#u8 ≤ c by scalar_tac, show ¬ c ≤ 57#u8 by scalar_tac,
      show ¬ 97#u8 ≤ c by scalar_tac, upper.1, upper.2.1, upper.2.2, ↓reduceIte, hs, hd,
      lift, bind_ok]
    exact (accumulate_spec a base (UScalar.cast .Usize d) i j inc).trans (by rw [hb,eq,upper.2.2])
  have bad : ¬ digit c < r.val := by
    unfold digit
    rcases hr with rfl|rfl <;> split_ifs <;> scalar_tac
  rw [ite_eq_right bad]
  split_ifs <;> first | rfl | exact (dec ⟨by assumption, by assumption⟩).elim |
    exact (lower ⟨by assumption, by assumption, by assumption⟩).elim |
    exact (upper ⟨by assumption, by assumption, by assumption⟩).elim

private theorem positional_ge (r : Nat) (hr : 1 ≤ r) (xs : List U8) (a : Nat) :
    a ≤ positional r xs a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons c cs ih =>
    exact le_trans (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right a hr))
      (ih (a * r + digit c))

def UIntResult (r : Nat) (xs : List U8) (a : Nat)
    (res : RustM (core.result.Result Usize I32)) : Prop :=
  if (∀ c ∈ xs, digit c < r) ∧ positional r xs a < 2^64 then
    ∃ v, res = ok (.Ok v) ∧ v.val = positional r xs a
  else res = ok (.Err abi.EBUSY)

private theorem uint_loop (bits : System.Platform.numBits = 64) (s : Slice U8)
    (r : U32) (base a i : Usize) (hr : r = 10#u32 ∨ r = 16#u32) (hb : base.val = r.val) :
    UIntResult r.val (s.val.drop i.val) a.val (maps.parse_uint_loop0 s r base a i) := by
  have width : UScalarTy.Usize.numBits = 64 := bits
  rw [maps.parse_uint_loop0, loop]
  by_cases lt : i.val < s.val.length
  · obtain ⟨j,inc,hj⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have step : j.val = i.val + 1 := by scalar_tac
    dsimp only
    rw [uint_body s r base a i j hr hb lt inc, bind_ok, List.drop_eq_getElem_cons lt]
    simp only [UIntResult, List.forall_mem_cons, positional, List.foldl_cons]
    by_cases good : digit s.val[i.val] < r.val
    · rw [ite_eq_left good, advance]
      by_cases small : a.val * r.val + digit s.val[i.val] < 2 ^ UScalarTy.Usize.numBits
      · rw [dite_eq_left small]
        have ih := uint_loop bits s r base (Usize.ofNatCore _ small) j hr hb
        simpa only [UIntResult, positional, step, good, true_and, Usize.ofNatCore_val_eq,
          maps.parse_uint_loop0] using ih
      · rw [dite_eq_right small]
        rw [width] at small
        have le := positional_ge r.val (by rcases hr with rfl|rfl <;> decide)
          (s.val.drop (i.val + 1)) (a.val * r.val + digit s.val[i.val])
        unfold positional at le
        rw [ite_eq_right (by omega)]
    · simp [good]
  · have stop : ¬ i < s.len := by scalar_tac
    have small : a.val < 2^64 := width ▸ a.bv.isLt
    simp only [maps.parse_uint_loop0.body, core.slice.Slice.len, rust_primitives.slice.slice_length,
      bind_ok, stop, ↓reduceIte, List.drop_eq_nil_of_le (Nat.le_of_not_lt lt)]
    simp [UIntResult, positional]; exact small
termination_by s.val.length - i.val
decreasing_by omega

theorem parse_uint_spec (bits : System.Platform.numBits = 64) (bytes : Slice U8) (r : U32) :
    if bytes.val ≠ [] ∧ (r = 10#u32 ∨ r = 16#u32) then
      UIntResult r.val bytes.val 0 (maps.parse_uint bytes r)
    else maps.parse_uint bytes r = ok (.Err abi.EBUSY) := by
  by_cases good : bytes.val ≠ [] ∧ (r = 10#u32 ∨ r = 16#u32)
  · rw [ite_eq_left good]
    have same : maps.parse_uint_loop1 = maps.parse_uint_loop0 := rfl
    have h := uint_loop bits bytes r (UScalar.cast .Usize r) 0#usize 0#usize good.2
      (by rcases good.2 with rfl|rfl <;> scalar_tac)
    obtain ⟨ne, rfl|rfl⟩ := good <;>
      simpa [maps.parse_uint, core.slice.Slice.is_empty, core.slice.Slice.len,
        rust_primitives.slice.slice_length, ne, lift, same] using h
  · rw [ite_eq_right good]
    simp only [maps.parse_uint, core.slice.Slice.is_empty, core.slice.Slice.len,
      rust_primitives.slice.slice_length, bind_ok]
    by_cases empty : bytes.val = []
    · simp [empty]
    · have hr : r ≠ 10#u32 ∧ r ≠ 16#u32 := not_or.mp (fun h => good ⟨empty,h⟩)
      simp [empty, hr.1, hr.2]


private theorem slice_ok (s : Slice U8) (i j : Usize)
    (lo : i ≤ j) (hi : j ≤ s.len) :
    ∃ t, rust_primitives.slice.slice_slice s i j = ok t ∧
      t.val = (s.val.drop i.val).take (j.val - i.val) := by
  obtain ⟨t,h,p⟩ := ok_of_spec _ (Slice.subslice_spec s ⟨i,j⟩)
    (fun e he => by cases e <;> simp at he; scalar_tac)
  exact ⟨t,h,p.1⟩

def reclen (data : Slice U8) : Nat :=
  (data.val[16]?.getD 0#u8).val + (data.val[17]?.getD 0#u8).val * 256

private theorem record_length (lo hi : U8) :
    ∃ w : Usize, (UScalar.cast .Usize hi) <<< 8#i32 = ok w ∧
      (UScalar.cast .Usize lo ||| w).val = lo.val + hi.val * 256 := by
  have lt : 8 < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  refine ⟨⟨(UScalar.cast .Usize hi).bv <<< 8⟩, ?_, ?_⟩
  · simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
      IScalar.val, UScalarTy.Usize_numBits_eq, show (8#i32).bv.toInt ≥ 0 by decide,
      show (8#i32).toNat = 8 by decide, lt, ite_true]
  · change ((UScalar.cast .Usize lo).bv ||| ((UScalar.cast .Usize hi).bv <<< 8)).toNat = _
    have low : (UScalar.cast .Usize lo).bv.toNat = lo.val := by
      change (UScalar.cast .Usize lo).val = _
      scalar_tac
    have high : (UScalar.cast .Usize hi).bv.toNat = hi.val := by
      change (UScalar.cast .Usize hi).val = _
      scalar_tac
    have fit : hi.val <<< 8 < 2 ^ UScalarTy.Usize.numBits := by
      rw [Nat.shiftLeft_eq, UScalarTy.Usize_numBits_eq]
      have : hi.val < 256 := hi.bv.isLt
      cases System.Platform.numBits_eq with
      | inl h => rw [h]; omega
      | inr h => rw [h]; omega
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, low, high, Nat.mod_eq_of_lt fit,
      Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show lo.val < 2^8 from lo.bv.isLt),
      Nat.shiftLeft_eq, Nat.add_comm]

def DirentResult (data : Slice U8) (n : Nat)
    (res : RustM (core.option.Option (Slice U8 × Slice U8))) : Prop :=
  if 20 ≤ n ∧ n ≤ data.val.length ∧ 0#u8 ∈ (data.val.drop 19).take (n - 19) then
    ∃ filename tail, res = ok (.Some (filename,tail)) ∧
      filename.val = (data.val.drop 19).take filename.val.length ∧ 0#u8 ∉ filename.val ∧
      19 + filename.val.length < n ∧ data.val[19 + filename.val.length]? = some 0#u8 ∧
      tail.val = data.val.drop n
  else res = ok .None

private theorem dirent_loop (data area : Slice U8) (n pos : Usize)
    (lo : 20 ≤ n.val) (hi : n.val ≤ data.val.length)
    (bytes : area.val = (data.val.drop 19).take (n.val - 19))
    (clean : 0#u8 ∉ area.val.take pos.val) :
    DirentResult data n.val (maps.parse_dirent64_loop data n area pos) := by
  rw [maps.parse_dirent64_loop, loop, maps.parse_dirent64_loop.body]
  simp only [core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok]
  split
  · have lt : pos.val < area.val.length := by scalar_tac
    rw [byte_at area pos lt, bind_ok]
    by_cases nul : area.val[pos.val] = 0#u8
    · have hit : 0#u8 ∈ area.val := nul ▸ List.getElem_mem lt
      have size : area.val.length = n.val - 19 := by
        rw [bytes, List.length_take, List.length_drop]; omega
      have hp : pos ≤ area.len := by scalar_tac
      have hn : n ≤ data.len := by scalar_tac
      obtain ⟨filename,hname,eq⟩ := slice_ok area 0#usize pos (by scalar_tac) hp
      obtain ⟨tail,htail,rest⟩ := slice_ok data n data.len hn le_rfl
      simp only [DirentResult, lo, hi, ← bytes, hit, true_and, nul, ↓reduceIte,
        core.slice.Slice.get, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
        core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
        rust_primitives.slice.slice_length, hp, hn, hname, htail, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
      have exactName : filename.val = area.val.take pos.val := by simpa using eq
      have len : filename.val.length = pos.val := by simp [exactName, Nat.min_eq_left lt.le]
      refine ⟨filename,tail,rfl,?_, exactName.symm ▸ clean, by omega, ?_, ?_⟩
      · rw [len, exactName, bytes, List.take_take, Nat.min_eq_left (by omega)]
      · rw [len]
        have get := (List.getElem?_eq_getElem lt).trans (congrArg some nul)
        rwa [bytes, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop] at get
      · rw [rest, List.take_of_length_le (by simp)]
    · obtain ⟨j,hj,inc⟩ := usize_add_ok (x := pos) (y := 1#usize) (by scalar_tac)
      have step : j.val = pos.val + 1 := by scalar_tac
      have still : 0#u8 ∉ area.val.take j.val := by
        rw [step, List.take_succ_eq_append_getElem lt]
        rw [List.mem_append, List.mem_singleton]
        exact not_or.mpr ⟨clean, Ne.symm nul⟩
      simp only [nul, ↓reduceIte, hj, bind_ok]
      exact dirent_loop data area n j lo hi bytes still
  · have ge : area.val.length ≤ pos.val := by scalar_tac
    rw [List.take_of_length_le ge] at clean
    simp [DirentResult, ← bytes, clean]
termination_by area.val.length - pos.val
decreasing_by omega

theorem parse_dirent64_spec (data : Slice U8) :
    DirentResult data (reclen data) (maps.parse_dirent64 data) := by
  simp only [maps.parse_dirent64, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  split
  · have short : data.val.length < 20 := by scalar_tac
    unfold DirentResult; split <;> first | rfl | omega
  have size : 20 ≤ data.val.length := by scalar_tac
  have lo : 16 < data.val.length := by omega
  have hi : 17 < data.val.length := by omega
  obtain ⟨w,hw,eq⟩ := record_length data.val[16] data.val[17]
  simp only [byte_at data 16#usize (by scalar_tac), byte_at data 17#usize (by scalar_tac),
    lift, bind_ok, show (16#usize).val = 16 by scalar_tac, show (17#usize).val = 17 by scalar_tac]
  rw [hw, bind_ok]
  generalize UScalar.cast .Usize data.val[16] ||| w = n at eq ⊢
  have len : reclen data = n.val := by
    simp only [reclen, List.getElem?_eq_getElem lo, List.getElem?_eq_getElem hi, Option.getD_some]
    exact eq.symm
  rw [len]
  split
  · have small : n.val < 20 := by scalar_tac
    unfold DirentResult; split <;> first | rfl | omega
  split
  · have large : data.val.length < n.val := by scalar_tac
    unfold DirentResult; split <;> first | rfl | omega
  have h₁ : 19#usize ≤ n := by scalar_tac
  have h₂ : n ≤ data.len := by scalar_tac
  obtain ⟨area,get,harea⟩ := slice_ok data 19#usize n h₁ h₂
  simp only [core.slice.Slice.get, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, bind_ok, h₁, h₂, ↓reduceIte, get,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  exact dirent_loop data area n 0#usize (by scalar_tac) (by scalar_tac)
    (by simpa using harea) (by simp)


private abbrev PathBuf := Std.Array U8 24#usize

private theorem drop_write (xs : List U8) (i : Nat) (c : U8) (h : i < xs.length) :
    (xs.set i c).drop i = c :: xs.drop (i+1) := by
  rw [List.set_eq_take_cons_drop c h, List.drop_append, List.drop_take,
    List.length_take, Nat.min_eq_left h.le]
  simp

-- A nonzero quotient consumes one byte from the right until the ten slots run out.
private theorem decimal_loop (t : Usize) (buf : PathBuf) (pos : Usize)
    (lo : 6 ≤ pos.val) (hi : pos.val ≤ 16) :
    ∃ out first ds, maps.format_proc_status_loop t buf pos = ok (out,first) ∧
      6 ≤ first.val ∧ first.val + ds.length = pos.val ∧
      out.val.drop first.val = ds ++ buf.val.drop pos.val ∧
      (∀ c ∈ ds, digit c < 10) ∧ positional 10 ds = t.val % 10^(pos.val - 6) ∧
      (t.val ≥ 10^(pos.val - 6) → first.val = 6) ∧
      (t.val = 0 → ds = []) ∧
      (0 < t.val → 6 < pos.val → ds ≠ []) ∧
      (0 < t.val → t.val < 10^(pos.val - 6) → ds.head? ≠ some 48#u8) := by
  rw [maps.format_proc_status_loop, loop]
  dsimp only
  rw [maps.format_proc_status_loop.body]
  by_cases zero : t = 0#usize
  · subst t
    refine ⟨buf,pos,[], ?_,lo,by simp,by simp,by simp,?_,?_,by simp,by simp,by simp⟩
    · simp
    · simp [positional]
    · simp
  by_cases full : pos.val = 6
  · have stop : ¬ pos > 6#usize := by scalar_tac
    refine ⟨buf,pos,[], ?_,lo,by simp,by simp,by simp,?_,fun _ => full,by simp,by simp [full],?_⟩
    · simp [zero, stop]
    · simp [positional, full, Nat.mod_one]
    · simp
  have more : pos > 6#usize := by scalar_tac
  obtain ⟨p,hp,vp⟩ := usize_sub_ok (x := pos) (y := 1#usize) (by scalar_tac)
  have prev : p.val + 1 = pos.val := by scalar_tac
  obtain ⟨rem,hr,vr⟩ := usize_rem_ok (x := t) (y := 10#usize) (by scalar_tac)
  have rv : rem.val = t.val % 10 := by simpa using vr
  have castByte : (UScalar.cast .U8 rem).val = rem.val := by scalar_tac
  obtain ⟨c,hc,vc⟩ := u8_add_ok (x := 48#u8) (y := UScalar.cast .U8 rem) (by scalar_tac)
  have cv : c.val = 48 + t.val % 10 := by scalar_tac
  have dc : digit c = t.val % 10 := by rw [digit, ite_eq_left (by omega)]; omega
  obtain ⟨next,hn,vn⟩ := array_update_ok buf p c (by scalar_tac)
  obtain ⟨q,hq,vq⟩ := usize_div_ok (x := t) (y := 10#usize) (by scalar_tac)
  have qv : q.val = t.val / 10 := by simpa using vq
  obtain ⟨out,first,ds,run,bound,len,path,valid,num,cap,empty,ne,lead⟩ :=
    decimal_loop q next p (by omega) (by omega)
  have power : 10^(pos.val - 6) = 10 * 10^(p.val - 6) := by
    rw [show pos.val - 6 = (p.val - 6) + 1 by omega, Nat.pow_succ']
  refine ⟨out,first,ds ++ [c],?_,bound,by simp; omega,?_,?_,?_,?_,by scalar_tac,by simp,?_⟩
  · simp only [bne_iff_ne, zero, ne_eq, not_false_eq_true, more, ↓reduceIte, hp, hr,
      lift, hc, hn, hq, bind_ok]
    exact run
  · rw [path, vn, drop_write _ _ _ (by rw [buf.property]; scalar_tac), prev]
    simp
  · simp only [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨valid, by omega⟩
  · unfold positional at num ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, num, dc, power, Nat.mod_mul, qv]
    omega
  · intro big
    exact cap (by omega)
  · intro nz small
    by_cases qzero : q.val = 0
    · have notZero : c ≠ 48#u8 := by scalar_tac
      simp [empty qzero, notZero]
    · have enough : 6 < p.val := by
        by_contra h
        rw [show p.val = 6 by omega] at power
        norm_num at power
        omega
      rw [List.head?_append_of_ne_nil _ (ne (by omega) enough)]
      exact lead (by omega) (by omega)
termination_by pos.val
decreasing_by omega

def procPrefix : List U8 := [47#u8, 112#u8, 114#u8, 111#u8, 99#u8, 47#u8]
def statusSuffix : List U8 := [47#u8, 115#u8, 116#u8, 97#u8, 116#u8, 117#u8, 115#u8, 0#u8]

-- The same six stores finish both branches of format_proc_status.
private def finishPath (buf : PathBuf) (pos : Usize) : RustM (PathBuf × Usize) := do
  let s ← pos - 6#usize
  let b ← Array.update buf s 47#u8
  let i ← s + 1#usize
  let b ← Array.update b i 112#u8
  let i ← s + 2#usize
  let b ← Array.update b i 114#u8
  let i ← s + 3#usize
  let b ← Array.update b i 111#u8
  let i ← s + 4#usize
  let b ← Array.update b i 99#u8
  let i ← s + 5#usize
  let b ← Array.update b i 47#u8
  ok (b,s)

private theorem finish_path (buf : PathBuf) (pos : Usize)
    (lo : 6 ≤ pos.val) (hi : pos.val ≤ 15) :
    ∃ out s, finishPath buf pos = ok (out,s) ∧ s.val + 6 = pos.val ∧
      out.val.drop s.val = procPrefix ++ buf.val.drop pos.val := by
  obtain ⟨s,hs,vs⟩ := usize_sub_ok (x := pos) (y := 6#usize) (by scalar_tac)
  have span : s.val + 6 = pos.val := by scalar_tac
  obtain ⟨b₀,h₀,v₀⟩ := array_update_ok buf s 47#u8 (by scalar_tac)
  obtain ⟨i₁,a₁,w₁⟩ := usize_add_ok (x := s) (y := 1#usize) (by scalar_tac)
  obtain ⟨b₁,h₁,v₁⟩ := array_update_ok b₀ i₁ 112#u8 (by scalar_tac)
  obtain ⟨i₂,a₂,w₂⟩ := usize_add_ok (x := s) (y := 2#usize) (by scalar_tac)
  obtain ⟨b₂,h₂,v₂⟩ := array_update_ok b₁ i₂ 114#u8 (by scalar_tac)
  obtain ⟨i₃,a₃,w₃⟩ := usize_add_ok (x := s) (y := 3#usize) (by scalar_tac)
  obtain ⟨b₃,h₃,v₃⟩ := array_update_ok b₂ i₃ 111#u8 (by scalar_tac)
  obtain ⟨i₄,a₄,w₄⟩ := usize_add_ok (x := s) (y := 4#usize) (by scalar_tac)
  obtain ⟨b₄,h₄,v₄⟩ := array_update_ok b₃ i₄ 99#u8 (by scalar_tac)
  obtain ⟨i₅,a₅,w₅⟩ := usize_add_ok (x := s) (y := 5#usize) (by scalar_tac)
  obtain ⟨b₅,h₅,v₅⟩ := array_update_ok b₄ i₅ 47#u8 (by scalar_tac)
  refine ⟨b₅,s,?_,span,?_⟩
  · simp only [finishPath, hs, a₁, a₂, a₃, a₄, a₅, h₀, h₁, h₂, h₃, h₄, h₅, bind_ok]
  · simp only [v₅,v₄,v₃,v₂,v₁,v₀,w₁,w₂,w₃,w₄,w₅, List.drop_set,
      Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.lt_irrefl, UScalar.ofNatCore_val_eq,
      ↓reduceIte, Nat.add_sub_cancel_left, Nat.sub_self]
    rw [← span]
    have len : buf.val.length = 24 := buf.property.trans (by scalar_tac)
    iterate 6 rw [List.drop_eq_getElem_cons (by omega)]
    rfl

private def initialPath : PathBuf := Array.make 24#usize [
  47#u8, 112#u8, 114#u8, 111#u8, 99#u8, 47#u8, 48#u8, 48#u8, 48#u8, 48#u8, 48#u8,
  48#u8, 48#u8, 48#u8, 48#u8, 48#u8, 47#u8, 115#u8, 116#u8, 97#u8, 116#u8, 117#u8,
  115#u8, 0#u8]

def StatusPath (tid : Usize) (buf : Std.Array U8 24#usize) (start : Usize) : Prop :=
  start.val ≤ 9 ∧ ∃ digits : Slice U8,
    start.val + 6 + digits.val.length = 16 ∧
    buf.val.drop start.val = procPrefix ++ digits.val ++ statusSuffix ∧
    (∀ c ∈ digits.val, digit c < 10) ∧ positional 10 digits.val = tid.val % 10^10 ∧
    (tid.val = 0 → digits.val = [48#u8]) ∧
    (0 < tid.val → tid.val < 10^10 → digits.val.head? ≠ some 48#u8) ∧
    (tid.val ≥ 10^10 → start.val = 0) ∧
    ∃ v, maps.parse_uint digits 10#u32 = ok (.Ok v) ∧ v.val = tid.val % 10^10 ∧
      (tid.val < 10^10 → v = tid)

theorem format_proc_status_spec (bits : System.Platform.numBits = 64) (tid : Usize) :
    ∃ buf start, maps.format_proc_status tid = ok (buf,start) ∧ StatusPath tid buf start := by
  have body : ∃ path pos ds,
      maps.format_proc_status tid = finishPath path pos ∧
      6 ≤ pos.val ∧ pos.val + ds.length = 16 ∧ ds ≠ [] ∧
      path.val.drop pos.val = ds ++ statusSuffix ∧
      (∀ c ∈ ds, digit c < 10) ∧ positional 10 ds = tid.val % 10^10 ∧
      (tid.val = 0 → ds = [48#u8]) ∧
      (0 < tid.val → tid.val < 10^10 → ds.head? ≠ some 48#u8) ∧
      (tid.val ≥ 10^10 → pos.val = 6) := by
    by_cases zero : tid = 0#usize
    · subst tid
      refine ⟨initialPath,15#usize,[48#u8],?_,by scalar_tac,by simp,by simp,?_,?_,?_,
        by simp,by simp,by simp⟩
      · rw [maps.format_proc_status, ite_eq_left rfl]
        rfl
      · simp only [UScalar.ofNatCore_val_eq]
        decide
      · simp [digit]
      · simp [positional,digit]
    obtain ⟨path,pos,ds,run,bound,len,bytes,valid,num,cap,_,ne,lead⟩ :=
      decimal_loop tid initialPath 16#usize (by scalar_tac) (by scalar_tac)
    have nz : 0 < tid.val := by scalar_tac
    have sixteen : (16#usize).val = 16 := by scalar_tac
    rw [sixteen] at len bytes num cap lead
    refine ⟨path,pos,ds,?_,bound,len,ne nz (by scalar_tac),?_,valid,num,by omega,lead,cap⟩
    · unfold initialPath at run
      rw [maps.format_proc_status, ite_eq_right zero, run, bind_ok]
      rfl
    · rw [bytes, show initialPath.val.drop 16 = statusSuffix by decide]
  obtain ⟨path,pos,ds,run,lo,len,ne,bytes,valid,num,zero,lead,cap⟩ := body
  have posBound : pos.val ≤ 15 := by have := List.length_pos_of_ne_nil ne; omega
  obtain ⟨buf,start,finish,span,pathEq⟩ := finish_path path pos lo posBound
  let digits := Slice.from ds (by scalar_tac)
  have hd : digits.val = ds := Slice.from_val _ _
  refine ⟨buf,start,run.trans finish,by omega,digits,?_,?_,?_,?_,?_,?_,by intro h; specialize cap h; omega,?_⟩
  · rw [hd]; omega
  · rw [pathEq, bytes, hd, List.append_assoc]
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]
  have parser := parse_uint_spec bits digits 10#u32
  rw [ite_eq_left ⟨by rwa [hd], Or.inl rfl⟩, UIntResult] at parser
  have fit : positional 10 ds < 2^64 := by rw [num]; omega
  rw [show (10#u32).val = 10 by scalar_tac, hd, ite_eq_left ⟨valid,fit⟩] at parser
  obtain ⟨v,hv,valueEq⟩ := parser
  refine ⟨v,hv,valueEq.trans num,fun h => UScalar.eq_of_val_eq ?_⟩
  rw [valueEq, num, Nat.mod_eq_of_lt h]

-- Quiescence has priority. A landing candidate still needs the byte and OS checks.
theorem retry_spec (p : lifecycle.Plan) (machine : U16) (got linux : Bool) :
    lifecycle.retry p machine got linux =
      ok (if linux ∧ p.live ∧ !p.quiescent_live ∧ !p.hotpatch ∧ !got then .Quiesce
          else if machine = 62#u16 ∧ !got ∧ !p.hotpatch ∧ !p.overwrite_landing ∧
              (p.live = false ∨ p.quiescent_live = true) then .CheckLanding
          else .Stop) := by
  have policy : lifecycle.can_overwrite_landing machine p.live p.quiescent_live
      p.hotpatch got p.overwrite_landing =
      ok (decide (machine = 62#u16 ∧ !got ∧ !p.hotpatch ∧ !p.overwrite_landing ∧
        (p.live = false ∨ p.quiescent_live = true))) := by
    unfold lifecycle.can_overwrite_landing
    split_ifs <;> simp_all
  simp only [lifecycle.retry, policy, bind_ok, decide_eq_true_eq]
  split_ifs <;> simp_all

-- The qword check is stated as containment in the remaining bytes, including
-- the exact-fit case. Subtraction is total for every address.
theorem publication_spec (p : patch.Patch) (plan : lifecycle.Plan) (restore arm : Bool) :
    patch.publication p plan restore arm =
      ok (if !restore && plan.hotpatch then 5#usize else p.len,
          decide (arm = false ∧ (restore = true ∨ plan.hotpatch = false) ∧
            (p.at &&& 7#usize).val + p.len.val ≤ 8),
          !restore && plan.quiescent_live) := by
  have off : (p.at &&& 7#usize).val ≤ 7 := by
    rw [UScalar.val_and]
    exact Nat.and_le_right
  obtain ⟨space, sub, size⟩ := usize_sub_ok (x := 8#usize) (y := p.at &&& 7#usize) (by scalar_tac)
  have fit : p.len ≤ space ↔ (p.at &&& 7#usize).val + p.len.val ≤ 8 := by scalar_tac
  cases restore <;> cases arm <;> cases hot : plan.hotpatch <;>
    simp [patch.publication, lift, sub, hot] <;> split <;> simp_all

theorem hotpatch_publication (p : patch.Patch) (plan : lifecycle.Plan)
    (hot : plan.hotpatch = true) (size : p.len.val = 7) :
    hotpatch.JUMP = ok 0xf9eb#u16 ∧
    patch.publication p plan false false = ok (5#usize, false, plan.quiescent_live) ∧
    patch.publication p plan true false =
      ok (7#usize, decide ((p.at &&& 7#usize).val + 7 ≤ 8), false) ∧
    patch.replacement p true false = ok p.saved := by
  have len : p.len = 7#usize := UScalar.eq_of_val_eq size
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [hotpatch.JUMP, core.num.U16.from_le_bytes, rust_primitives.arithmetic.from_le_bytes_u16]
    rfl
  all_goals simp [publication_spec, hot, len]

end inline_hook_core.Live
