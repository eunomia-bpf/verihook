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

def StatToken (line : Slice U8) (skip : Nat) (token : Slice U8) : Prop :=
  ∃ after lo hi, LastClose line after line.len ∧ StatField line lo hi after after skip ∧
    core.slice.Slice.get (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      line {start := lo, «end» := hi} = ok (some token)

theorem stat_field_spec (line : Slice U8) (skip : Usize) (token : Slice U8)
    (h : maps.stat_field line skip = ok (.Some token)) : StatToken line skip.val token := by
  simp only [maps.stat_field, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok] at h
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

theorem parse_stat_state_spec (line : Slice U8) (state : U8)
    (h : maps.parse_stat_state line = ok (.Some state)) :
    ∃ token, StatToken line 0 token ∧ token.len = 1#usize ∧
      Slice.index_usize token 0#usize = ok state := by
  unfold maps.parse_stat_state at h
  obtain ⟨o,ho,h⟩ := unbind h
  cases o <;> simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
    core.slice.Slice.len, rust_primitives.slice.slice_length] at h
  split at h
  · obtain ⟨ch,hch,h⟩ := unbind h
    simp at h
    subst state
    exact ⟨_,stat_field_spec line 0#usize _ ho,by assumption,hch⟩
  · simp at h

theorem stat_state_dead_spec (state : U8) :
    maps.stat_state_dead state =
      ok (decide (state = 90#u8 ∨ state = 88#u8 ∨ state = 120#u8)) := by
  unfold maps.stat_state_dead
  split
  · rfl
  · rfl
  · rfl
  · rename_i hZ hX hx
    simp [show state ≠ 90#u8 from hZ, show state ≠ 88#u8 from hX, show state ≠ 120#u8 from hx]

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

end inline_hook_core.Live
