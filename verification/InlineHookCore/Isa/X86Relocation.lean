import InlineHookCore.Isa.Thunks

namespace inline_hook_core
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
set_option maxHeartbeats 1800000

-- ModRM.reg is 010 or 011, independent of the addressing mode and operand.
theorem reject_indirect_call (b : Slice U8) (p next os imm : Usize) (addr32 : Bool)
    (i : x86.Instruction) (m : U8)
    (read : x86.byte b p = ok (.Ok m, next)) (call : m &&& 48#u8 = 16#u8) :
    x86.addressing b p (0#u8, 255#u8) (os, addr32) i imm = ok (.Err .Unsupported, next) := by
  simp [x86.addressing, read, call, lift,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  change UScalar.shiftRight_IScalar m (3#i32) >>= _ = _
  simp [UScalar.shiftRight_IScalar, UScalar.shiftRight, IScalar.toNat]

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem increment (p q : Usize) (succ : p.val + 1 = q.val) : (p + 1#usize) = ok q := by
  change UScalar.add _ _ = _
  simp [UScalar.add,UScalar.tryMk,UScalar.tryMkOpt,RustM.ofOption,succ,
    show q.val < 2^System.Platform.numBits by scalar_tac]
  exact UScalar.eq_of_val_eq (by simp)

theorem readByte (xs : Slice U8) (p q : Usize) (x : U8)
    (fits : p.val < 15) (succ : p.val + 1 = q.val)
    (atPos : xs.val[p.val]? = some x) :
    x86.byte xs p = ok (.Ok x,q) := by
  have bound := List.getElem?_eq_some_iff.mp atPos
  have get : xs[p]? = some x := atPos
  have add := increment p q succ
  simp [x86.byte, fits, bound.choose, core.slice.Slice.get,core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length,rust_primitives.slice.slice_index, Slice.index_usize, get, add,
    core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

-- Cover all supported legacy and REX prefixes. An immediate 9D is harmless.
theorem hotpatch_rejects_prefixed_popf (pad s : Slice U8) (pc : U64) (p : U8)
    (first : s.val[0]? = some p)
    (kind : p ∈ [38#u8,46#u8,54#u8,62#u8,100#u8,101#u8,102#u8,103#u8,242#u8,243#u8] ∨
      64 ≤ p.val ∧ p.val ≤ 79)
    (second : s.val[1]? = some 157#u8) :
    hotpatch.validate pad s pc ≠ ok (.Ok ()) := by
  have a := readByte s 0#usize 1#usize p (by simp) (by simp) (by simpa)
  have step : ∃ flags rex, x86.prefixes_loop.body s false 0#usize 0#u8 0#u8 =
      ok (.cont (1#usize,flags,rex)) := by
    simp [x86.prefixes_loop.body,a,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    rcases kind with legacy | rex
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at legacy
      rcases legacy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals split <;> first | contradiction | simp
    · split <;> simp_all
      all_goals first | (revert rex; decide) | (split <;> simp_all)
  obtain ⟨flags,rex,one⟩ := step
  have b := readByte s 1#usize 2#usize 157#u8 (by simp) (by simp) (by simpa)
  have two : x86.prefixes_loop.body s false 1#usize flags rex =
      ok (.done (.Ok (157#u8,flags,rex),2#usize)) := by
    simp [x86.prefixes_loop.body,b,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    split <;> first | contradiction | simp
  have px : x86.prefixes s 0#usize false = ok (.Ok (157#u8,flags,rex),2#usize) := by
    unfold x86.prefixes x86.prefixes_loop loop
    simp only [one,bind_ok]
    rw [loop]
    simp only [two,bind_ok]
  have ops (os : Usize) (addr wide : Bool) :
      x86.operands 157#u8 0#u8 os addr wide false false =
        ok (.Ok (⟨0#usize,0#usize,0#usize,.None,false⟩,false,0#usize)) := by
    delta x86.operands
    simp
    repeat' first | contradiction | split | simp [x86.plain]
  intro accepted
  obtain ⟨_,_,m,hmeta,_⟩ := hotpatch_shape _ _ _ accepted
  refine hotpatch_rejects_popf pad s pc m hmeta ?_ ?_ accepted
  all_goals
    simp [x86.decode_meta,px,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hmeta
    split at hmeta <;> try contradiction
    obtain ⟨⟨pos,os⟩,_,hmeta⟩ := unbind hmeta
    simp [ops,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hmeta
    obtain ⟨_,_,hmeta⟩ := unbind hmeta
    obtain ⟨r,_,hmeta⟩ := unbind hmeta
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at hmeta
    subst m
    rfl

-- Any suffix is allowed, including 90 and 0F 1F /0.
theorem reject_lock (s : Slice U8) (first : s.val[0]? = some 240#u8) :
    x86.decode s = ok (.Err .Unsupported) := by
  have b := readByte s 0#usize 1#usize 240#u8 (by simp) (by simp) (by simpa)
  have px : x86.prefixes s 0#usize false = ok (.Err .Unsupported,1#usize) := by
    unfold x86.prefixes x86.prefixes_loop loop
    simp [x86.prefixes_loop.body,b,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    split <;> first | contradiction | simp
  simp [x86.decode,x86.decode_meta,px,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]

theorem reject_ff_call (s : Slice U8) (m : U8) (first : s.val[0]? = some 255#u8) (second : s.val[1]? = some m)
    (call : m &&& 48#u8 = 16#u8) : x86.decode s = ok (.Err .Unsupported) := by
  have b := readByte s 0#usize 1#usize 255#u8 (by simp) (by simp) (by simpa)
  have c := readByte s 1#usize 2#usize m (by simp) (by simp) (by simpa)
  have px : x86.prefixes s 0#usize false = ok (.Ok (255#u8,0#u8,0#u8),1#usize) := by
    unfold x86.prefixes x86.prefixes_loop loop
    simp [x86.prefixes_loop.body,b,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    split <;> first | contradiction | simp
  have ops : x86.operands 255#u8 0#u8 4#usize false false false false =
      ok (.Ok (⟨0#usize,0#usize,0#usize,.None,false⟩,true,0#usize)) := by
    delta x86.operands
    simp
    repeat' first | contradiction | split | simp [x86.plain]
  simp [x86.decode,x86.decode_meta,px,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  split <;> try contradiction
  simp [ops,reject_indirect_call _ _ _ _ _ _ _ _ c call,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]

theorem reject_exchange (s : Slice U8) (first : s.val[0]? = some 145#u8) :
    x86.decode s = ok (.Err .Unsupported) := by
  have b := readByte s 0#usize 1#usize 145#u8 (by simp) (by simp) (by simpa)
  have px : x86.prefixes s 0#usize false = ok (.Ok (145#u8,0#u8,0#u8),1#usize) := by
    unfold x86.prefixes x86.prefixes_loop loop
    simp [x86.prefixes_loop.body,b,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    split <;> first | contradiction | simp
  have ops : x86.operands 145#u8 0#u8 4#usize false false false false =
      ok (.Err .Unsupported) := by
    delta x86.operands
    simp
    repeat' first | contradiction | split | simp [x86.plain]
  simp [x86.decode,x86.decode_meta,px,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  split <;> try contradiction
  simp [ops,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

def nopInst : x86.Instruction := ⟨1#usize,0#usize,0#usize,.None,false⟩
theorem decode_one_byte (s : Slice U8) (lock : Bool) (op : U8)
    (kind : op = 144#u8 ∨ op = 85#u8) (first : s.val[0]? = some op) :
    x86.decode_meta s lock = ok (.Ok ⟨nopInst,op,0#u8,0#u8,0#u8,0#u8,0#u8,none⟩) := by
  have b := readByte s 0#usize 1#usize op (by simp) (by simp) (by simpa)
  have px : x86.prefixes s 0#usize lock = ok (.Ok (op,0#u8,0#u8),1#usize) := by
    rcases kind with rfl|rfl <;> unfold x86.prefixes x86.prefixes_loop loop
    all_goals simp [x86.prefixes_loop.body,b,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    all_goals split <;> first | contradiction | simp
  have ops : x86.operands op 0#u8 4#usize false false false false =
      ok (.Ok (⟨0#usize,0#usize,0#usize,.None,false⟩,false,0#usize)) := by
    rcases kind with rfl|rfl <;> delta x86.operands <;> simp
    all_goals repeat' first | contradiction | split | simp [x86.plain]
  have add : (1#usize + 0#usize) = ok 1#usize := by
    change UScalar.add _ _ = _
    simp [UScalar.add,UScalar.tryMk,UScalar.tryMkOpt,RustM.ofOption, show 1 < 2^System.Platform.numBits by scalar_tac]
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp first
  rcases kind with rfl|rfl <;> simp [x86.decode_meta,px,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  all_goals split <;> try contradiction
  all_goals simp [ops,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.slice.Slice.len,rust_primitives.slice.slice_length,x86.finish,
    nopInst,add,show 1 ≤ s.val.length by omega]

theorem decode_nop (s : Slice U8) (first : s.val[0]? = some 144#u8) :
    x86.decode s = ok (.Ok nopInst) := by
  simp [x86.decode,decode_one_byte s false _ (.inl rfl) first,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

private theorem input_suffix (s : Slice U8) (p : Usize) (bound : p.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        s { start := p } = ok (.Some t) ∧ t.val = s.val.drop p.val := by
  simp [core.slice.Slice.get,core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, bound,rust_primitives.slice.slice_slice,Slice.subslice,List.slice]

private theorem nop_next (s : Slice U8) (p q : Usize) (plan : Array x86.Step 32#usize)
    (small : p.val < 3) (succ : p.val + 1 = q.val)
    (head : s.val[p.val]? = some 144#u8) :
    ∃ plan', x86.layout_loop s 5#usize plan p p p = x86.layout_loop s 5#usize plan' q q q := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp head
  obtain ⟨t,get,drop⟩ := input_suffix s p (by omega)
  have dec := decode_nop t (by simp [drop,head])
  have add := increment p q succ
  refine ⟨plan.set p (p,p),?_⟩
  unfold x86.layout_loop
  rw [loop]
  simp [x86.layout_loop.body,show p.val < 32 by scalar_tac,get,core.option.Option.ok_or,dec,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    x86.expanded,nopInst,add,Array.index_mut_usize,Array.index_usize,Array.getElem?_Usize_eq,
    show ¬q.val ≥ 5 by omega]

-- The first three NOPs consume exactly three bytes. Layout must visit CALL.
theorem reject_call_window (pc dst : U64) (s : Slice U8)
    (win : s.val.take 5 = [144#u8,144#u8,144#u8,255#u8,208#u8]) :
    ∀ result, x86.relocate s pc dst 5#usize ≠ ok (.Ok result) := by
  have w : s.val = [144#u8,144#u8,144#u8,255#u8,208#u8] ++ s.val.drop 5 := by
    rw [← win, List.take_append_drop]
  have fail (plan : Array x86.Step 32#usize) :
      ∃ result, x86.layout s 5#usize plan = ok (.Err .Unsupported,result) := by
    obtain ⟨a,ha⟩ := nop_next s 0#usize 1#usize plan (by simp) (by simp) (by rw [w]; simp)
    obtain ⟨b,hb⟩ := nop_next s 1#usize 2#usize a (by simp) (by simp) (by rw [w]; simp)
    obtain ⟨c,hc⟩ := nop_next s 2#usize 3#usize b (by simp) (by simp) (by rw [w]; simp)
    unfold x86.layout
    rw [ha,hb,hc]
    obtain ⟨t,get,drop⟩ := input_suffix s 3#usize (by rw [w]; simp)
    rw [w] at drop
    have reject := reject_ff_call t 208#u8 (by simp [drop]) (by simp [drop]) (by decide +kernel)
    refine ⟨c,?_⟩
    unfold x86.layout_loop loop
    simp [x86.layout_loop.body,get,core.option.Option.ok_or,reject,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
  intro result okResult
  obtain ⟨plan,plan',n,pos,out,good,_⟩ := relocation_capacity s pc dst 5#usize result (by simp) okResult
  obtain ⟨_,bad⟩ := fail plan
  rw [bad] at good
  simp at good

theorem reject_duplicate_operand_size (s : Slice U8)
    (first : s.val[0]? = some 102#u8) (second : s.val[1]? = some 102#u8) :
    x86.decode s = ok (.Err .Unsupported) := by
  have b := readByte s 0#usize 1#usize 102#u8 (by simp) (by simp) (by simpa)
  have c := readByte s 1#usize 2#usize 102#u8 (by simp) (by simp) (by simpa)
  have one : x86.prefixes_loop.body s false 0#usize 0#u8 0#u8 = ok (.cont (1#usize,4#u8,0#u8)) := by
    simp [x86.prefixes_loop.body,b,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    split <;> first | contradiction | simp
  have two : x86.prefixes_loop.body s false 1#usize 4#u8 0#u8 = ok (.done (.Err .Unsupported,2#usize)) := by
    simp [x86.prefixes_loop.body,c,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
    split <;> first | contradiction | simp
  have px : x86.prefixes s 0#usize false = ok (.Err .Unsupported,2#usize) := by
    unfold x86.prefixes x86.prefixes_loop loop
    simp only [one,bind_ok]
    rw [loop]
    simp only [two,bind_ok]
  simp [x86.decode,x86.decode_meta,px,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]

-- A rejected first instruction cannot be hidden by a longer requested window.
theorem reject_first (pc dst : U64) (s : Slice U8) (n : Usize) (nonzero : n ≠ 0#usize)
    (bad : x86.decode s = ok (.Err .Unsupported)) (out : x86.Block) :
    x86.relocate s pc dst n ≠ ok (.Ok out) := by
  intro good
  obtain ⟨plan,result,count,pos,len,layout,_⟩ := relocation_capacity _ _ _ _ _ nonzero good
  obtain ⟨t,get,drop⟩ := input_suffix s 0#usize (by simp)
  have same : t = s := by
    apply Slice.ext
    simpa using drop
  subst t
  unfold x86.layout x86.layout_loop loop at layout
  simp [x86.layout_loop.body,get,core.option.Option.ok_or,bad,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at layout

end

private theorem layout_loop_bounds (src : Slice U8) (minimum : Usize)
    (plan after : Array x86.Step 32#usize) (count pos out n consumed size : Usize)
    (h : x86.layout_loop src minimum plan count pos out = ok (.Ok (n,consumed,size),after)) :
    count.val < n.val ∧ n.val ≤ 32 ∧ minimum.val ≤ consumed.val := by
  unfold x86.layout_loop loop at h
  obtain ⟨step, hs, h⟩ := unbind h
  dsimp only at hs
  unfold x86.layout_loop.body at hs
  split at hs
  case isFalse => simp at hs; subst step; simp at h
  obtain ⟨o, _, hs⟩ := unbind hs
  cases o <;> simp [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  · subst step; simp at h
  obtain ⟨r, _, hs⟩ := unbind hs
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  case Err => subst step; simp at h
  obtain ⟨⟨_, back⟩, _, hs⟩ := unbind hs
  obtain ⟨j, hj, hs⟩ := unbind hs
  have inc := value Usize.add_spec hj
  obtain ⟨p, _, hs⟩ := unbind hs
  obtain ⟨_, _, hs⟩ := unbind hs
  obtain ⟨z, _, hs⟩ := unbind hs
  split at hs
  · simp at hs; subst step; simp at h
    scalar_tac
  split at hs <;> simp at hs <;> subst step
  · simp at h
  have ih := layout_loop_bounds src minimum (back (pos,out)) after j p z n consumed size h
  scalar_tac
termination_by 32 - count.val
decreasing_by scalar_tac

theorem layout_bounds (src : Slice U8) (minimum : Usize) (plan after : Array x86.Step 32#usize)
    (n consumed size : Usize)
    (h : x86.layout src minimum plan = ok (.Ok (n,consumed,size),after)) :
    0 < n.val ∧ n.val ≤ 32 ∧ minimum.val ≤ consumed.val :=
  layout_loop_bounds src minimum plan after 0#usize 0#usize 0#usize n consumed size h

def EmitWindow (src : Slice U8) (i : x86.Step) : Prop :=
  ∃ tail ins bytes, core.slice.Slice.get
    (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      src {start := i.1} = ok (some tail) ∧
    x86.decode tail = ok (.Ok ins) ∧ window src i.1 ins.len = ok (.Ok bytes) ∧
    0 < ins.len.val ∧ ins.len.val ≤ 15 ∧ i.1.val + ins.len.val ≤ src.length

theorem emit_window (src : Slice U8) (pc dst : U64) (b : x86.Block) (plan : Slice x86.Step)
    (i : x86.Step) (result : x86.Block)
    (h : x86.emit src pc dst b plan i = ok (.Ok (), result)) : EmitWindow src i := by
  unfold x86.emit at h
  obtain ⟨o, ht, h⟩ := unbind h
  cases o <;> simp only [core.option.Option.ok_or, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  · simp at h
  obtain ⟨r, hd, h⟩ := unbind h
  cases r <;> simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  case Err => simp at h
  obtain ⟨_, _, h⟩ := unbind h
  obtain ⟨⟨_, _⟩, _, h⟩ := unbind h
  obtain ⟨win, hw, h⟩ := unbind h
  cases win <;> simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  case Err => simp at h
  have dec := decode_length _ _ hd
  exact ⟨_, _, _, ht, hd, hw, dec.1, dec.2.1, (window_bounds _ _ _ _ hw).1⟩

theorem emitted_block (src : Slice U8) (pc dst : U64) (n k : Usize)
    (plan : Slice x86.Step) (before result : x86.Block)
    (h : x86.relocate_loop src pc dst n before plan k = ok (.Ok result)) :
    ∃ b i, x86.emit src pc dst b plan i = ok (.Ok (),result) ∧ EmitWindow src i := by
  unfold x86.relocate_loop at h
  unfold loop at h
  obtain ⟨step,hs,h⟩ := unbind h
  unfold x86.relocate_loop.body at hs
  obtain ⟨o,_,hs⟩ := unbind hs
  cases o <;> simp [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  · subst step; simp at h
  obtain ⟨⟨r,b⟩,hr,hs⟩ := unbind hs
  cases r with
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at hs
    subst step
    simp at h
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at hs
    obtain ⟨j,hj,hs⟩ := unbind hs
    have := value Usize.add_spec hj
    split at hs <;> simp at hs <;> subst step
    · simp at h
      subst b
      exact ⟨before,_,hr,emit_window _ _ _ _ _ _ _ hr⟩
    · exact emitted_block src pc dst n j plan b result h
termination_by Usize.max - k.val
decreasing_by scalar_tac

private theorem relocation_steps (src : Slice U8) (pc dst : U64) (n : Usize) (out : x86.Block)
    (nz : n ≠ 0#usize) (h : x86.relocate src pc dst n = ok (.Ok out)) :
    ∃ plan after count pos len bytes steps,
      core.array.repeat 32#usize x86.Step.Insts.CoreCloneClone (0#usize,0#usize) = ok plan ∧
      x86.layout src n plan = ok (.Ok (count,pos,len),after) ∧
      validator.trailing src pc pos = ok (.Ok ()) ∧
      core.slice.Slice.get (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice x86.Step)
        after.to_slice ⟨count⟩ = ok (some steps) ∧
      x86.relocate_loop src pc dst count ⟨bytes,len,pos⟩ steps 0#usize = ok (.Ok out) := by
  unfold x86.relocate at h
  rw [ite_eq_right nz] at h
  obtain ⟨plan,init,h⟩ := unbind h
  obtain ⟨⟨r,after⟩,layout,h⟩ := unbind h
  cases r with
  | Err => simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at h
  | Ok data =>
    obtain ⟨count,pos,len⟩ := data
    simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at h
    split at h
    case isFalse => simp at h
    obtain ⟨scan,checked,h⟩ := unbind h
    cases scan <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at h
    obtain ⟨_,_,h⟩ := unbind h
    simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok] at h
    obtain ⟨o,steps,h⟩ := unbind h
    cases o <;> simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at h
    exact ⟨_,_,_,_,_,_,_,init,layout,checked,steps,h⟩

theorem inbound_rejected (src : Slice U8) (pc dst : U64) (n count consumed len : Usize)
    (plan after : Array x86.Step 32#usize) (nz : n ≠ 0#usize)
    (init : core.array.repeat 32#usize x86.Step.Insts.CoreCloneClone (0#usize,0#usize) = ok plan)
    (layout : x86.layout src n plan = ok (.Ok (count,consumed,len),after))
    (fits : len.val ≤ 251) (bad : Inbound src pc consumed) :
    x86.relocate src pc dst n = ok (.Err .Unsupported) := by
  simp [x86.relocate,nz,init,layout,fits,
    trailing_rejected _ _ _ bad,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem relocation_output (src : Slice U8) (pc dst : U64) (n : Usize) (out : x86.Block)
    (nz : n ≠ 0#usize) (h : x86.relocate src pc dst n = ok (.Ok out)) :
    ∃ b plan i, x86.emit src pc dst b plan i = ok (.Ok (),out) ∧ EmitWindow src i := by
  obtain ⟨_,_,count,_,_,_,steps,_,_,_,_,run⟩ := relocation_steps _ _ _ _ _ nz h
  obtain ⟨b,i,he⟩ := emitted_block _ _ _ count _ steps _ _ run
  exact ⟨b,steps,i,he⟩

section
set_option maxHeartbeats 4000000

-- Decoded path ending at a terminal before byte five, irrespective of the
-- contents following that terminal in the mapped snapshot.
inductive ShortEntry (s : Slice U8) : Usize → Prop
  | instr {p tail i} :
      core.slice.Slice.get
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        s ⟨p⟩ = ok (some tail) →
      x86.decode tail = ok (.Ok i) → p.val + i.len.val < 5 →
      (i.terminal = false → ∀ q : Usize, q.val = p.val + i.len.val → ShortEntry s q) →
      ShortEntry s p

private theorem short_layout {s : Slice U8} {p : Usize} (path : ShortEntry s p)
    (minimum : Usize) (five : 5 ≤ minimum.val)
    (plan after : Array x86.Step 32#usize) (count out n consumed size : Usize) :
    x86.layout_loop s minimum plan count p out ≠ ok (.Ok (n,consumed,size),after) := by
  induction path generalizing plan count out with
  | @instr pos tail i get dec small next ih =>
    intro h
    unfold x86.layout_loop loop at h
    obtain ⟨step,hs,h⟩ := unbind h
    simp only [x86.layout_loop.body,get,dec,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,bind_ok] at hs
    split at hs
    case isFalse => simp at hs; subst step; simp at h
    obtain ⟨⟨_,back⟩,_,hs⟩ := unbind hs
    obtain ⟨j,_,hs⟩ := unbind hs
    obtain ⟨q,hq,hs⟩ := unbind hs
    have eq := value Usize.add_spec hq
    obtain ⟨_,_,hs⟩ := unbind hs
    obtain ⟨z,_,hs⟩ := unbind hs
    rw [ite_eq_right (show ¬ q ≥ minimum by scalar_tac)] at hs
    cases term : i.terminal <;> simp [term] at hs <;> subst step
    · exact ih term q eq (back (pos,out)) j z h
    · simp at h

theorem short_rejected (s : Slice U8) (pc dst : U64) (minimum : Usize) (b : x86.Block)
    (short : ShortEntry s 0#usize) (five : 5 ≤ minimum.val) :
    x86.relocate s pc dst minimum ≠ ok (.Ok b) := by
  intro h
  obtain ⟨_,_,_,_,_,layout,_⟩ := relocation_capacity _ _ _ _ _ (by scalar_tac) h
  exact short_layout short minimum five _ _ _ _ _ _ _ layout

private theorem get_start (s : Slice U8) :
    core.slice.Slice.get (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      s ⟨0#usize⟩ = ok (.Some s) := by
  simp [core.slice.Slice.get,core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length,rust_primitives.slice.slice_slice,Slice.subslice,List.slice]

private theorem layout_pair (s : Slice U8) (i : x86.Instruction)
    (dec : x86.decode s = ok (.Ok i)) (two : i.len = 2#usize) (rel : i.relative = .None)
    (plan after : Array x86.Step 32#usize) (count pos len : Usize)
    (steps : Slice x86.Step)
    (layout : x86.layout s 2#usize plan = ok (.Ok (count,pos,len),after))
    (get : core.slice.Slice.get (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice x86.Step)
      after.to_slice ⟨count⟩ = ok (some steps)) :
    count = 1#usize ∧ pos = 2#usize ∧ len = 2#usize ∧
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT x86.Step)
      steps 0#usize = ok (.Some ((0#usize,0#usize) : x86.Step)) := by
  unfold x86.layout x86.layout_loop loop at layout
  obtain ⟨step,layout,rest⟩ := unbind layout
  simp [x86.layout_loop.body, get_start, dec, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    x86.expanded, rel, two, Array.index_mut_usize] at layout
  obtain ⟨w,hw,layout⟩ := unbind layout
  obtain ⟨_,_,hw⟩ := unbind hw
  simp at hw
  subst w
  obtain ⟨k,hk,layout⟩ := unbind layout
  obtain ⟨p,hp,layout⟩ := unbind layout
  have one : k = 1#usize := by have := value Usize.add_spec hk; scalar_tac
  have pair : p = 2#usize := by have := value Usize.add_spec hp; scalar_tac
  simp [one,pair,hp] at layout
  subst step
  simp at rest
  obtain ⟨rfl,rfl,rfl,rfl⟩ := rest
  simp [core.slice.Slice.get, core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, Slice.subslice, List.slice] at get
  subst steps
  simp [core.slice.Slice.get,core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length,rust_primitives.slice.slice_index, Slice.index_usize]
  exact congrArg (fun x => core.option.Option.Some x) (Array.getElem_set_eq plan 0#usize (0#usize,0#usize) (by simp))

theorem hotpatch_relocation (s : Slice U8) (pc dst : U64) (b : x86.Block) (i : x86.Instruction)
    (dec : x86.decode s = ok (.Ok i)) (two : i.len.val = 2) (rel : i.relative = .None)
    (moved : x86.relocate s pc dst 2#usize = ok (.Ok b)) :
    b.consumed = 2#usize ∧ b.len = 2#usize ∧ b.bytes.val.take 2 = s.val.take 2 ∧
    ¬ Inbound s pc 2#usize := by
  have len : i.len = 2#usize := UScalar.eq_of_val_eq two
  obtain ⟨plan,after,count,pos,size,bytes,steps,_,layout,scan,get,run⟩ :=
    relocation_steps _ _ _ _ _ (by scalar_tac) moved
  obtain ⟨rfl,rfl,rfl,first⟩ := layout_pair _ _ dec len rel _ _ _ _ _ _ layout get
  have clear : ¬ Inbound s pc 2#usize := by
    intro bad
    rw [trailing_rejected _ _ _ bad] at scan
    simp at scan
  unfold x86.relocate_loop loop at run
  obtain ⟨step,h,run⟩ := unbind run
  simp [x86.relocate_loop.body,first,core.option.Option.ok_or] at h
  obtain ⟨cf,hcf,h⟩ := unbind h
  have eq : cf = .Continue ((0#usize,0#usize) : x86.Step) := (ok.injEq ..).mp hcf.symm
  subst cf
  obtain ⟨⟨r,block⟩,emit,h⟩ := unbind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  case Err => subst step; simp at run
  obtain ⟨idx,add,h⟩ := unbind h
  have one : idx = 1#usize := by have := value Usize.add_spec add; scalar_tac
  simp [one] at h
  subst step
  simp at run
  subst block
  unfold x86.emit at emit
  dsimp only at emit
  simp [get_start,dec,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    x86.expanded,rel,len,core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut,relative_ne_none] at emit
  obtain ⟨r,win,emit⟩ := unbind emit
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at emit
  obtain ⟨⟨r,w⟩,written,emit⟩ := unbind emit
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at emit
  subst b
  obtain ⟨hw,hp⟩ := write_prefix _ _ _ _ written
  obtain ⟨_,size,contents⟩ := window_contents _ _ _ _ win
  refine ⟨rfl,rfl,?_,clear⟩
  rw [size] at hp
  simp at hp contents
  rw [Array.from_slice_val bytes w (by rw [hw]; simp [Array.to_slice]),hp,contents]

local macro "check_result " r:ident " in " h:ident : tactic =>
  `(tactic| cases $r:ident <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at $h:ident)

private theorem finish_pair (s body out : Slice U8) (pc : Usize) (dst tail resume : U64)
    (rel : I32) (b after : x86.Block) (len : b.len = 2#usize)
    (room : 6 ≤ body.val.length)
    (run : patch.finish s pc dst b body (tail,resume,rel) = ok (.Ok (),after,out)) :
    out.val.take 7 = body.val.take 6 ++ [233#u8] ∧
    ∃ jump i, window out 6#usize 5#usize = ok (.Ok jump) ∧
      x86.decode jump = ok (.Ok i) ∧ i.len.val = 5 ∧ x86.target jump tail i = ok (.Ok resume) := by
  unfold patch.finish at run
  obtain ⟨k,hk,run⟩ := unbind run
  have start : k = 6#usize := by have := value Usize.add_spec hk; scalar_tac
  subst k
  obtain ⟨op,hop,run⟩ := unbind run
  obtain ⟨⟨r,tmp⟩,w1,run⟩ := unbind run
  check_result r in run
  obtain ⟨j,hj,run⟩ := unbind run
  have next : j = 7#usize := by have := value Usize.add_spec hj; scalar_tac
  subst j
  obtain ⟨_,_,run⟩ := unbind run
  obtain ⟨data,_,run⟩ := unbind run
  obtain ⟨⟨r,last⟩,w2,run⟩ := unbind run
  check_result r in run
  obtain ⟨_,_,run⟩ := unbind run
  obtain ⟨r,_,run⟩ := unbind run
  check_result r in run
  obtain ⟨⟨r,_⟩,_,run⟩ := unbind run
  check_result r in run
  simp only [lift,bind_ok] at run
  obtain ⟨r,_,run⟩ := unbind run
  check_result r in run
  obtain ⟨r,windowed,run⟩ := unbind run
  check_result r in run
  obtain ⟨r,dec,run⟩ := unbind run
  check_result r in run
  split at run
  case isFalse => simp at run
  obtain ⟨r,target,run⟩ := unbind run
  check_result r in run
  split at run <;> simp at run
  obtain ⟨_,rfl⟩ := run
  refine ⟨?_,_,_,windowed,dec,by assumption,?_⟩
  · obtain ⟨_,h1⟩ := write_prefix _ _ _ _ w1
    obtain ⟨_,h2⟩ := write_prefix _ _ _ _ w2
    simp [core.array.Array.as_slice,rust_primitives.slice.array_as_slice] at hop
    subst op
    change tmp.val.take 7 = body.val.take 6 ++ [233#u8] at h1
    have long : 7 ≤ tmp.val.length := by
      have bound := congrArg List.length h1
      simp [Nat.min_eq_left room] at bound
      omega
    have part := congrArg (List.take 7) h2
    simp [List.take_take, Nat.min_eq_left long] at part
    exact part.trans h1
  · have eq : _ = resume := UScalar.eq_of_val_eq (by assumption)
    rwa [← eq]

private theorem emit_pair (s body out : Slice U8) (pc : Usize) (dst : U64)
    (b after : x86.Block) (len : b.len = 2#usize) (used : b.consumed = 2#usize)
    (run : patch.emit s pc dst b body = ok (.Ok (),after,out)) :
    (out.val.drop 4).take 3 = b.bytes.val.take 2 ++ [233#u8] ∧
    ∃ jump i tail resume, window out 6#usize 5#usize = ok (.Ok jump) ∧
      x86.decode jump = ok (.Ok i) ∧ i.len.val = 5 ∧
      tail.val = dst.val + 2 ∧ resume.val = pc.val + 2 ∧
      x86.target jump tail i = ok (.Ok resume) := by
  simp only [patch.emit,lift,bind_ok,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice] at run
  obtain ⟨res,hr,run⟩ := unbind run
  cases res <;> simp [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at run
  obtain ⟨⟨r,front⟩,w1,run⟩ := unbind run
  check_result r in run
  obtain ⟨r,hw,run⟩ := unbind run
  check_result r in run
  obtain ⟨⟨r,tmp⟩,w2,run⟩ := unbind run
  check_result r in run
  obtain ⟨r,ht,run⟩ := unbind run
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at run
  obtain ⟨r,_,run⟩ := unbind run
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at run
  obtain ⟨r,_,run⟩ := unbind run
  check_result r in run
  obtain ⟨_,frontBytes⟩ := write_prefix _ _ _ _ w1
  obtain ⟨_,bodyBytes⟩ := write_prefix _ _ _ _ w2
  obtain ⟨_,sz,contents⟩ := window_contents _ _ _ _ hw
  change front.val.take 4 = [] ++ [243#u8,15#u8,30#u8,250#u8] at frontBytes
  rw [sz,len] at bodyBytes
  rw [len] at contents
  simp [Array.to_slice] at contents
  simp [frontBytes,contents] at bodyBytes
  have room : 6 ≤ tmp.val.length := by
    have h := congrArg List.length bodyBytes
    simp at h
    omega
  obtain ⟨prefixEq,jump,i,win,dec,size,target⟩ := finish_pair _ _ _ _ _ _ _ _ _ _ len room run
  refine ⟨?_,jump,i,_,_,win,dec,size,?_,?_,target⟩
  · rw [bodyBytes] at prefixEq
    have eq := congrArg (List.drop 4) prefixEq
    rw [List.drop_take] at eq
    exact eq
  · have eq := checked_sum _ _ _ ht
    simpa [len] using eq
  · have eq := checked_size _ _ _ hr
    simpa [used] using eq

private theorem padded_minimum (s pad : Slice U8) (pc skip n : Usize) (live : Bool)
    (nonempty : pad.length ≠ 0) (h : patch.minimum s pad pc skip live = ok (.Ok n)) :
    skip = 0#usize ∧ n = 2#usize ∧ hotpatch.validate pad s (UScalar.cast .U64 pc) = ok (.Ok ()) := by
  simp [patch.minimum,core.slice.Slice.len,rust_primitives.slice.slice_length,lift,nonempty] at h
  obtain ⟨r,valid,h⟩ := unbind h
  check_result r in h
  split at h <;> simp at h
  exact ⟨by scalar_tac,h.symm,valid⟩

private theorem pad_start (entry start : Usize)
    (sub : core.num.Usize.checked_sub entry 5#usize = ok (some start)) :
    start.val + 5 = entry.val := by
  have hs := UScalar.overflowing_sub_eq entry 5#usize
  simp only [core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_usize, bind_ok] at sub
  change (let z := uoverflowing_sub entry 5#usize; if entry.val < (5#usize).val then
    z.fst.val + (5#usize).val = entry.val + UScalar.size .Usize ∧ z.snd = true
    else z.fst.val = entry.val - (5#usize).val ∧ z.snd = false) at hs
  generalize uoverflowing_sub entry 5#usize = pair at hs sub
  obtain ⟨x,flag⟩ := pair
  dsimp only at hs sub
  split at hs
  · simp [hs.2] at sub
  simp [hs.2] at sub
  subst x
  scalar_tac

theorem hotpatch_plan (src pad body out : Slice U8) (entry base : Usize) (live overwrite : Bool)
    (p : patch.Patch) (nonempty : pad.length ≠ 0)
    (h : patch.intel_with src pad entry live overwrite base body = ok (.Ok p,out)) :
    pad.length = 5 ∧ (∀ b ∈ pad.val, b = 144#u8 ∨ b = 204#u8) ∧
    (UScalar.cast .U64 entry &&& 1#u64) = 0#u64 ∧ p.at.val + 5 = entry.val ∧ p.len.val = 7 ∧
    p.saved.val.take 7 = pad.val ++ src.val.take 2 ∧ patch.replacement p true false = ok p.saved ∧
    (out.val.drop 4).take 3 = src.val.take 2 ++ [233#u8] ∧
    (∃ input i, window src 0#usize 32#usize = ok (.Ok input) ∧
      x86.decode input = ok (.Ok i) ∧ i.len.val = 2 ∧ i.relative = .None ∧ i.terminal = false ∧
      ¬ Inbound input (UScalar.cast .U64 entry) 2#usize) ∧
    ∃ jump i tail resume, window out 6#usize 5#usize = ok (.Ok jump) ∧
      x86.decode jump = ok (.Ok i) ∧ i.len.val = 5 ∧
      tail.val = base.val + 134 ∧ resume.val = entry.val + 2 ∧
      x86.target jump tail i = ok (.Ok resume) := by
  obtain ⟨skip,input,pc,dst,n,b,after,win,pcEq,dstEq,sub,min,moved,length,saved,emit⟩ :=
    (intel_with_summary _ _ _ _ _ _ _ _ _ h).2.2
  obtain ⟨rfl,rfl,valid⟩ := padded_minimum _ _ _ _ _ _ nonempty min
  have same : pc = entry := by scalar_tac
  subst pc
  rw [ite_eq_left rfl] at win
  obtain ⟨sz,align,m,hmeta,two,rel,term,_⟩ := hotpatch_shape _ _ _ valid
  have dec : x86.decode input = ok (.Ok m.ins) := by
    simp [x86.decode,hmeta,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  have padLen : pad.len = 5#usize := UScalar.eq_of_val_eq sz
  rw [padLen] at sub
  obtain ⟨used,len,copy,clear⟩ := hotpatch_relocation _ _ _ _ _ dec two rel moved
  have size : p.len.val = 7 := by
    rw [(backup_bounds _ _ _ _ length).2.2.1, used, padLen]
    rfl
  have first : input.val.take 2 = src.val.take 2 := by
    simp [(window_contents _ _ _ _ win).2.2,List.take_take]
  obtain ⟨code,jump,j,tail,resume,read,decode,width,atTail,back,target⟩ :=
    emit_pair _ _ _ _ _ _ _ len used emit
  refine ⟨sz,hotpatch_padding _ _ _ valid,align,pad_start _ _ sub,size,?_,rfl,?_,
    ⟨input,m.ins,win,dec,two,rel,term,clear⟩,jump,j,tail,resume,read,decode,width,?_,back,target⟩
  · simpa [size,used,first] using saved
  · rw [code,copy,first]
  · simp [atTail, checked_size _ _ _ dstEq, Nat.add_assoc]

-- Rejection returns the caller's original trampoline buffer. Source and
-- padding are shared slices. Neither is an output of this operation.
theorem intel_guard_failure (src pad body out : Slice U8) (entry base skip pc : Usize)
    (input : Slice U8) (live overwrite : Bool) (result : core.result.Result patch.Patch Error)
    (start : patch.intel_skip src pad live overwrite = ok (.Ok skip))
    (read : window src skip (if skip = 0#usize then 32#usize else 28#usize) = ok (.Ok input))
    (address : core.num.Usize.checked_add entry skip = ok (.Some pc))
    (bad : (pad.length = 0 ∧ ShortEntry input 0#usize) ∨
      ∀ n, patch.minimum input pad pc skip live = ok (.Ok n) →
        ∃ plan after count consumed len,
          core.array.repeat 32#usize x86.Step.Insts.CoreCloneClone (0#usize,0#usize) = ok plan ∧
          x86.layout input n plan = ok (.Ok (count,consumed,len),after) ∧
          Inbound input (UScalar.cast .U64 pc) consumed)
    (run : patch.intel_with src pad entry live overwrite base body = ok (result,out)) :
    ∃ e, result = .Err e ∧ out = body := by
  have reject : ∀ n, patch.minimum input pad pc skip live = ok (.Ok n) →
      ∀ dst b, x86.relocate input (UScalar.cast .U64 pc) dst n ≠ ok (.Ok b) := by
    intro n hn dst b moved
    have five (empty : pad.length = 0) : 5 ≤ n.val := by
      cases live
      · simp [patch.minimum, core.slice.Slice.len, rust_primitives.slice.slice_length,empty] at hn
        subst n
        simp
      · exact (x86_live _ _ _ _ _ empty hn).1
    rcases bad with ⟨empty,short⟩ | inbound
    · exact short_rejected _ _ _ _ _ short (five empty) moved
    · obtain ⟨plan,after,count,consumed,len,init,layout,conflict⟩ := inbound n hn
      have nz : n ≠ 0#usize := by
        by_cases emp : pad.length = 0
        · have := five emp
          scalar_tac
        · rw [(padded_minimum _ _ _ _ _ _ emp hn).2.1]
          simp
      obtain ⟨p,a,c,u,l,_,_,hp,ha,scan,_,_⟩ := relocation_steps _ _ _ _ _ nz moved
      rw [init] at hp
      simp at hp
      subst p
      rw [layout] at ha
      simp at ha
      obtain ⟨_,rfl,_,_⟩ := ha
      rw [trailing_rejected _ _ _ conflict] at scan
      simp at scan
  simp only [patch.intel_with,start,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    bind_ok] at run
  rw [show (if skip = 0#usize then ok 32#usize else ok 28#usize) =
      ok (if skip = 0#usize then 32#usize else 28#usize) by split <;> rfl, bind_ok] at run
  simp only [read,address,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.slice.Slice.len, rust_primitives.slice.slice_length,lift,bind_ok] at run
  obtain ⟨r,hn,run⟩ := unbind run
  check_result r in run
  case Err => obtain ⟨rfl,rfl⟩ := run; exact ⟨_,rfl,rfl⟩
  obtain ⟨r,_,run⟩ := unbind run
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at run
  case none => obtain ⟨rfl,rfl⟩ := run; exact ⟨_,rfl,rfl⟩
  obtain ⟨r,hb,run⟩ := unbind run
  cases r with
  | Ok => exact False.elim (reject _ hn _ _ hb)
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨_,rfl,rfl⟩

end

theorem displacement_width (src : Slice U8) (pc t : U64) (i : x86.Instruction)
    (h : x86.target src pc i = ok (.Ok t)) : i.width.val = 1 ∨ i.width.val = 4 := by
  unfold x86.target at h
  obtain ⟨r,_,h⟩ := unbind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  split at h <;> simp_all

theorem hotpatch_step (s : X86_64.State) (ready : !s.halted && !s.fault) :
    X86_64.step s (fun i => if i = 0 then 0xeb else 0xf9) =
      {s with rip := s.rip - 5} := by
  rw [X86_64.short_jump s _ ready (by decide +kernel)]
  exact congrArg (fun p => {s with rip := p}) (Relocation.hotpatch s.rip).2

-- Control transfers use the next address of each instruction, including
-- expansions of short jumps. The stack carries that address on CALL.
open Isa X86_64

theorem jump_destination (s : State) (src dst d e : Addr) (indirect : Bool)
    (eq : src + d = dst + e) :
    execute s (.jump false indirect d) src = execute s (.jump false indirect e) dst := by
  simp [execute,eq]

theorem call_relocation (s : State) (src dst d e : Addr) (indirect : Bool)
    (eq : src + d = dst + e) :
    let before := execute s (.jump true indirect d) src
    let after := execute s (.jump true indirect e) dst
    after.rip = before.rip ∧ after.gpr = before.gpr ∧
    Isa.read before.mem (before.gpr 4) 8 = src ∧ Isa.read after.mem (after.gpr 4) 8 = dst ∧
    after.mem = Isa.write s.mem (s.gpr 4 - 8) 8 dst := by
  simp only [execute,ite_true,push,put,BEq.rfl,Isa.roundtrip,eq,and_self]

theorem internal_jump (s : State) (fromNext toNext oldTarget newTarget : Addr) (c : Nat) :
    let src := execute s (.jcc c (oldTarget-fromNext)) fromNext
    let dst := execute s (.jcc c (newTarget-toNext)) toNext
    dst = {src with rip := if condition s.rflags c then newTarget else toNext} := by
  simp only [execute]
  split <;> simp

theorem continuation (s : State) (endPC resume : Addr) :
    execute s (.jump false false (resume-endPC)) endPC = {s with rip := resume} := by
  simp [execute]

-- Each edge advances one whole instruction in both slices. The endpoint
-- must equal the old address exactly, even after a short-branch expansion.
inductive Remapped (src : Slice U8) (b : x86.Block) (pc dst old new : U64) :
    Usize → Usize → Prop where
  | stop {x y} :
      core.num.U64.wrapping_add pc (UScalar.cast .U64 x) = ok old →
      core.num.U64.wrapping_add dst (UScalar.cast .U64 y) = ok new →
      Remapped src b pc dst old new x y
  | advance {x y x' y' a z left right current} :
      core.num.U64.wrapping_add pc (UScalar.cast .U64 x) = ok current → current < old →
      core.slice.Slice.get
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        src { start := x } = ok (.Some left) →
      core.slice.Slice.get
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        b.bytes.to_slice { start := y, «end» := b.len } = ok (.Some right) →
      x86.decode left = ok (.Ok a) → x86.decode right = ok (.Ok z) →
      x'.val = x.val + a.len.val → y'.val = y.val + z.len.val →
      Remapped src b pc dst old new x' y' → Remapped src b pc dst old new x y

theorem remap_boundaries (src : Slice U8) (b : x86.Block) (pc dst old new : U64)
    (rip : Bool) (x y : Usize)
    (h : validator.remap_loop src b pc dst old rip x y = ok (.Ok new)) :
    rip = false ∧ Remapped src b pc dst old new x y := by
  unfold validator.remap_loop at h
  unfold loop at h
  obtain ⟨step,hs,h⟩ := unbind h
  simp only [validator.remap_loop.body,lift,bind_ok,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice] at hs
  obtain ⟨current,hcur,hs⟩ := unbind hs
  split at hs
  case isFalse =>
    rw [hcur,bind_ok] at hs
    split at hs
    · simp at hs; subst step; simp at h
    rename_i eq
    have same : current = old := UScalar.eq_of_val_eq (by simpa using eq)
    cases rip
    case true => simp at hs; subst step; simp at h
    simp only [Bool.false_eq_true,ite_false] at hs
    obtain ⟨v,hv,hs⟩ := unbind hs
    simp at hs
    subst step
    simp at h
    subst v
    exact ⟨rfl,.stop (same ▸ hcur) hv⟩
  rename_i lt
  obtain ⟨left,hleft,hs⟩ := unbind hs
  cases left <;> simp [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  · subst step; simp at h
  obtain ⟨instleft,hinstleft,hs⟩ := unbind hs
  cases instleft <;> simp [
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  case Err => subst step; simp at h
  obtain ⟨x',hx,hs⟩ := unbind hs
  have eqx := value Usize.add_spec hx
  obtain ⟨right,hright,hs⟩ := unbind hs
  cases right <;> simp [
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  · subst step; simp at h
  obtain ⟨instright,hinstright,hs⟩ := unbind hs
  cases instright <;> simp [
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at hs
  case Err => subst step; simp at h
  obtain ⟨y',hy,hs⟩ := unbind hs
  have eqy := value Usize.add_spec hy
  simp at hs
  subst step
  have size := decode_length _ _ hinstleft
  obtain ⟨no,tail⟩ := remap_boundaries src b pc dst old new rip x' y' h
  exact ⟨no,.advance hcur lt hleft hright hinstleft hinstright eqx eqy tail⟩
termination_by Usize.max - x.val
decreasing_by scalar_tac

theorem remap_checked (src : Slice U8) (b : x86.Block) (pc dst old new : U64)
    (rip : Bool) (h : validator.remap src b pc dst old rip = ok (.Ok new)) :
    rip = false ∧ Remapped src b pc dst old new 0#usize 0#usize :=
  remap_boundaries _ _ _ _ _ _ _ _ _ h

set_option maxHeartbeats 4000000
open core.Slice.Insts.CoreCmpPartialEqSlice in
theorem slice_compare (n : Usize) (s a : Slice U8)
    (i : Usize) (v : Bool)
    (h : eq_loop core.U8.Insts.CoreCmpPartialEqU8 ⟨i,n⟩ s a v = ok true) :
    v = true ∧ ∀ j : Nat, i.val ≤ j → j < n.val → s.val[j]? = a.val[j]? := by
  unfold eq_loop loop at h
  obtain ⟨step,hs,h⟩ := unbind h
  unfold eq_loop.body at hs
  obtain ⟨⟨o,r⟩,hr,hs⟩ := unbind hs
  simp [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,core.IteratorRange.next,
    core.Usize.Insts.CoreCmpPartialOrdUsize,
    core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.mkUPartialOrd,core.Usize.Insts.CoreCloneClone.clone,core.convert.TryFromUTInfallible.Blanket.try_from,core.convert.From.Blanket.from,core.num.Usize.checked_add,core.num.Usize.overflowing_add,rust_primitives.arithmetic.overflowing_add_usize] at hr
  by_cases il : i.val < n.val
  · rw [Nat.compare_eq_lt.mpr il] at hr
    have ha := UScalar.overflowing_add_eq i 1#usize
    generalize UScalar.overflowing_add i 1#usize = pair at ha hr
    obtain ⟨next,flag⟩ := pair
    dsimp only at ha
    split at ha <;> rw [ha.2] at hr <;> simp at hr
    obtain ⟨rfl,rfl⟩ := hr
    have hn : next.val = i.val + 1 := ha.1
    cases v
    · simp at hs
      subst step
      have := (slice_compare n s a next false h).1
      contradiction
    simp [core.U8.Insts.CoreCmpPartialEqU8,
      Slice.index_usize] at hs
    split at hs <;> simp at hs
    split at hs <;> simp at hs
    split at hs <;> simp at hs <;> subst step
    · refine ⟨rfl,fun j lo hi => ?_⟩
      by_cases e : i.val = j
      · subst j
        grind
      · exact (slice_compare n s a next true h).2 j (by omega) hi
    · have := (slice_compare n s a next false h).1
      contradiction
  · cases hc : compare i.val n.val <;> simp [hc] at hr
    · exact False.elim (il (Nat.compare_eq_lt.mp hc))
    all_goals
      obtain ⟨rfl,rfl⟩ := hr
      simp at hs
      subst step
      simp at h
      exact ⟨h,fun _ _ _ => by omega⟩
termination_by n.val - i.val
decreasing_by all_goals omega

theorem certified_stream (src : Slice U8) (pc dst : U64) (b : x86.Block)
    (h : validator.x86 src pc dst b = ok (.Ok ())) :
    validator.stream src pc dst b = ok (.Ok ()) ∧
    ∃ expected, x86.relocate src pc dst b.consumed = ok (.Ok expected) ∧
      expected.len = b.len ∧ expected.consumed = b.consumed ∧
      ∀ j : Nat, j < b.len.val → expected.bytes.val[j]? = b.bytes.val[j]? := by
  simp only [validator.x86,core.slice.Slice.len,rust_primitives.slice.slice_length,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,lift,bind_ok] at h
  iterate 4
    split at h
    · simp at h
  iterate 2
    obtain ⟨_,_,h⟩ := unbind h
    obtain ⟨_,_,h⟩ := unbind h
    split at h
    · simp at h
  obtain ⟨r,he,h⟩ := unbind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  rename_i e
  iterate 2
    split at h
    case isFalse => simp at h
  rename_i len consumed
  obtain ⟨r,ha,h⟩ := unbind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  rename_i a
  obtain ⟨r,hb,h⟩ := unbind h
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  rename_i z
  obtain ⟨different,hd,h⟩ := unbind h
  cases different
  case true => simp at h
  refine ⟨h,e,he,UScalar.eq_of_val_eq (by simpa using len),
    UScalar.eq_of_val_eq (by simpa using consumed),?_⟩
  simp [core.Shared1A.Insts.CoreCmpPartialEqShared0B.ne,
    core.Slice.Insts.CoreCmpPartialEqSlice.ne,
    core.Slice.Insts.CoreCmpPartialEqSlice.eq,core.slice.Slice.len,rust_primitives.slice.slice_length] at hd
  have hw := window_contents _ _ _ _ ha
  have hz := window_contents _ _ _ _ hb
  have la : a.val.length = b.len.val := hw.2.1
  have lz : z.val.length = b.len.val := hz.2.1
  simp [la,lz] at hd
  obtain ⟨x,hx,hd⟩ := unbind hd
  cases x <;> simp at hd
  intro j hj
  have eq := (slice_compare _ _ _ _ _ hx).2 j (Nat.zero_le _) (by simpa [la] using hj)
  rw [hw.2.2,hz.2.2,List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj] at eq
  simpa using eq

theorem validation_rejected (src : Slice U8) (pc dst : U64) (b : x86.Block)
    (rejected : x86.relocate src pc dst b.consumed = ok (.Err .Unsupported)) :
    validator.x86 src pc dst b ≠ ok (.Ok ()) := by
  intro valid
  obtain ⟨_,_,moved,_⟩ := certified_stream _ _ _ _ valid
  rw [rejected] at moved
  simp at moved

theorem corruption_rejected (src : Slice U8) (pc dst : U64) (b expected : x86.Block)
    (built : x86.relocate src pc dst b.consumed = ok (.Ok expected))
    (bad : expected.len ≠ b.len ∨ expected.consumed ≠ b.consumed ∨
      ∃ i : Nat, i < b.len.val ∧ expected.bytes.val[i]? ≠ b.bytes.val[i]?) :
    validator.x86 src pc dst b ≠ ok (.Ok ()) := by
  intro accepted
  obtain ⟨_,e,h,hl,hc,bytes⟩ := certified_stream _ _ _ _ accepted
  rw [built] at h
  simp at h
  subst e
  rcases bad with l|c|⟨i,hi,diff⟩
  · exact l hl
  · exact c hc
  · exact diff (bytes i hi)

-- Fetch at any instruction boundary in the emitted block. Bytes beyond
-- its logical length belong to the enclosing page (including the tail).
def BlockLoaded (mem : Memory) (dst : Addr) (b : x86.Block) :=
  ∀ i : Nat, i < b.len.val → mem (dst + BitVec.ofNat 64 i) = (b.bytes.val[i]?.getD 0#u8).bv

def outputBytes (s : State) (b : x86.Block) (k : Nat) : Bytes :=
  fun i => if k+i < b.len.val then (b.bytes.val[k+i]?.getD 0#u8).bv
    else fetch s.mem s.rip i

theorem loaded_output (s : State) (dst : Addr) (b : x86.Block) (k : Nat)
    (base : s.rip = dst + BitVec.ofNat 64 k) (load : BlockLoaded s.mem dst b) :
    fetch s.mem s.rip = outputBytes s b k := by
  funext i
  unfold outputBytes
  split
  · unfold fetch
    rw [base,BitVec.add_assoc,← BitVec.ofNat_add,load _ ‹_›]
  · rfl

-- The installed copy is supplied to the validator. The decoder in the
-- conclusion sees bytes from the canonical emission, even for a short
-- branch whose encoding grew and moved all later instruction boundaries.
theorem validated_execution (src : Slice U8) (pc dst : U64) (b expected : x86.Block)
    (s : State) (k : Nat)
    (built : x86.relocate src pc dst b.consumed = ok (.Ok expected))
    (accepted : validator.x86 src pc dst b = ok (.Ok ()))
    (base : s.rip = dst.bv + BitVec.ofNat 64 k) (load : BlockLoaded s.mem dst.bv b)
    (ready : s.fault = false) (live : s.halted = false) :
    let ins := decode (outputBytes s expected k)
    steps s 1 = execute s ins.2 (s.rip + BitVec.ofNat 64 ins.1) := by
  obtain ⟨_,e,h,len,_,bytes⟩ := certified_stream _ _ _ _ accepted
  rw [built] at h
  simp at h
  subst e
  have loaded : BlockLoaded s.mem dst.bv expected := by
    intro i hi
    rw [len] at hi
    rw [load _ hi,bytes i hi]
  change step s (fetch s.mem s.rip) = _
  rw [loaded_output _ _ _ _ base loaded]
  unfold step
  simp only [ready,live,Bool.or_self,Bool.false_eq_true,ite_false]

-- Compare with the original transfer at its own next PC. For internal
-- branches the two destinations can differ by the relocation map.
theorem emitted_control (src : Slice U8) (pc dst : U64) (b e : x86.Block)
    (s : State) (k n : Nat) (op : Op)
    (built : x86.relocate src pc dst b.consumed = ok (.Ok e))
    (accepted : validator.x86 src pc dst b = ok (.Ok ()))
    (base : s.rip = dst.bv + BitVec.ofNat 64 k) (load : BlockLoaded s.mem dst.bv b)
    (ready : s.fault = false) (live : s.halted = false)
    (inst : decode (outputBytes s e k) = (n,op)) :
    let next := s.rip + BitVec.ofNat 64 n
    let out := steps s 1
    match op with
    | .jump true false d =>
      out.rip = next+d ∧ out.gpr 4 = s.gpr 4 - 8 ∧ read out.mem (out.gpr 4) 8 = next
    | .jump false false d => out = {s with rip := next+d}
    | .jcc c d => out = {s with rip := if condition s.rflags c then next+d else next}
    | .rip opcode r d wide =>
      ∀ oldNext oldDisp, oldNext + oldDisp = next + d →
        out = {execute s (.rip opcode r oldDisp wide) oldNext with rip := next}
    | .nop => out = {s with rip := next}
    | _ => out = execute s op next := by
  have eq := validated_execution _ _ _ _ _ _ _ built accepted base load ready live
  rw [inst] at eq
  dsimp only at eq ⊢
  rw [eq]
  cases op <;> try rfl
  case jump call indirect d =>
    cases call <;> cases indirect <;> try rfl
    exact ⟨rfl,call_link _ _ _ _⟩
  case jcc => simp only [execute]; split <;> rfl
  case rip => exact fun _ _ h => rip_equivalence _ _ _ _ _ _ _ _ h

theorem installed_hotpatch (s : State) (ready : !s.halted && !s.fault)
    (op : s.mem s.rip = 0xeb) (d : s.mem (s.rip+1) = 0xf9) :
    steps s 1 = {s with rip := s.rip - 5} := by
  change step s (fetch s.mem s.rip) = _
  rw [short_jump _ _ ready (by simp [decode,fetch,op])]
  have rel : fetch s.mem s.rip 1 = 0xf9 := d
  rw [rel]
  exact congrArg (fun p => {s with rip := p}) (Relocation.hotpatch s.rip).2

-- Decode the source separately. A boundary map can move an internal
-- target, but never the data address of a RIP-relative operand.
def rebaseOp (a z : Addr) (boundary : Addr → Addr) : Op → Op
  | .jump link false d => .jump link false (boundary (a+d) - z)
  | .jcc c d => .jcc c (boundary (a+d) - z)
  | .rip oc r d w => .rip oc r (a+d-z) w
  | op => op

def sequential : Op → Bool
  | .indirectReg .. | .jump .. | .jcc .. | .ret .. | .jump11 | .transfer | .invalid
  | .stosq | .movaps .. => false
  | _ => true

def withIP (s : State) (p : Addr) := {s with rip := p}

def SeqEffect (s v o : State) (a z : Addr) :=
  v = withIP o z ∧ v.fault = s.fault ∧ v.halted = s.halted ∧ o.rip = a

theorem sequential_effect (s : State) (old a z : Addr) (op : Op)
    (boundary : Addr → Addr) (ok : sequential op) :
    SeqEffect s (execute s (rebaseOp a z boundary op) z) (execute (withIP s old) op a) a z := by
  cases op
  case indirectReg | jump | jcc | ret | jump11 | transfer | invalid | stosq | movaps => cases ok
  all_goals unfold SeqEffect
  case frame op r b d =>
    simp only [rebaseOp,execute,withIP]
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  case save restore | fx restore => cases restore <;> exact ⟨rfl,rfl,rfl,rfl⟩
  case rip oc r d w =>
    have add : z + (a+d-z) = a+d := by simp
    simp only [rebaseOp,execute,add,withIP]
    split
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

def sourceBytes (src : Slice U8) (i : Nat) : Bytes :=
  fun j => (src.val[i+j]?.getD 0#u8).bv

theorem exchange_excluded (src : Slice U8) (head : src.val[0]? = some 145#u8) :
    x86.decode src = ok (.Err .Unsupported) ∧ decode (sourceBytes src 0) = (0,.invalid) :=
  ⟨reject_exchange src head,PublicIsa.Intel.exchange_excluded _ (by simp [sourceBytes,head])⟩

theorem accepted_nop (src : Slice U8) (s : State)
    (head : src.val[0]? = some 144#u8) (ready : s.halted = false ∧ s.fault = false) :
    x86.decode src = ok (.Ok nopInst) ∧ decode (sourceBytes src 0) = (nopInst.len.val,.nop) ∧
    step s (sourceBytes src 0) = PublicX86.eval s (s.rip+1) (.nop none) := by
  have first : sourceBytes src 0 0 = 0x90 := by
    simp [sourceBytes,head]
  have dec : decode (sourceBytes src 0) = (1,.nop) := by simp [decode,first]
  exact ⟨decode_nop src head,by simpa [nopInst] using dec,
    PublicIsa.Intel.step_agrees _ _ _ _ _ ready dec rfl⟩

-- Compare each canonical output instruction with the source, using
-- their own lengths. Thus EB and 7x can grow to E9 and 0F 8x.
theorem paired_execution (src : Slice U8) (pc dst : U64) (b e : x86.Block)
    (s : State) (i k n m : Nat) (op : Op) (boundary : Addr → Addr)
    (built : x86.relocate src pc dst b.consumed = ok (.Ok e))
    (accepted : validator.x86 src pc dst b = ok (.Ok ()))
    (base : s.rip = dst.bv + BitVec.ofNat 64 k) (load : BlockLoaded s.mem dst.bv b)
    (ready : s.fault = false) (live : s.halted = false)
    (source : decode (sourceBytes src i) = (n,op))
    (pair : decode (outputBytes s e k) = (m,rebaseOp
      (pc.bv + BitVec.ofNat 64 (i+n)) (s.rip + BitVec.ofNat 64 m) boundary op)) :
    let a := pc.bv + BitVec.ofNat 64 (i+n)
    let z := s.rip + BitVec.ofNat 64 m
    let original := execute (withIP s (pc.bv + BitVec.ofNat 64 i)) (decode (sourceBytes src i)).2 a
    let out := steps s 1
    match (generalizing := false) op with
    | .jump true false _ =>
      out.rip = boundary original.rip ∧ out.gpr = original.gpr ∧
      read original.mem (original.gpr 4) 8 = a ∧ read out.mem (out.gpr 4) 8 = z ∧
      out.mem = Isa.write s.mem (s.gpr 4-8) 8 z
    | .jump false false _ => out = {original with rip := boundary original.rip}
    | .jcc c _ => out = {original with rip := if condition s.rflags c then boundary original.rip else z}
    | _ => sequential op → out = withIP original z ∧
      out.fault = false ∧ out.halted = false ∧ original.rip = a := by
  have eq := validated_execution _ _ _ _ _ _ _ built accepted base load ready live
  rw [pair] at eq
  dsimp only at eq ⊢
  rw [eq]
  rw [source]
  dsimp only
  have seq := sequential_effect s (pc.bv + BitVec.ofNat 64 i) (pc.bv + BitVec.ofNat 64 (i+n))
    (s.rip + BitVec.ofNat 64 m) op boundary
  simp only [SeqEffect,ready,live] at seq
  cases op
  all_goals try assumption
  case jump call indirect d =>
    cases indirect
    · cases call <;> simp [withIP,rebaseOp,execute,push,put,Isa.roundtrip]
    · cases call <;> assumption
  case jcc c d =>
    simp only [withIP,rebaseOp,execute]
    split <;> simp [*]

def advances (s : State) (op : Op) : Bool :=
  sequential op || match op with
    | .jcc c _ => !condition s.rflags c
    | _ => false

theorem advancing_effect (s : State) (old a z : Addr) (op : Op)
    (boundary : Addr → Addr) (ok : advances s op) :
    SeqEffect s (execute s (rebaseOp a z boundary op) z) (execute (withIP s old) op a) a z := by
  unfold advances at ok
  rcases Bool.or_eq_true_iff.mp ok with linear | branch
  · exact sequential_effect _ _ _ _ _ _ linear
  split at branch
  · simp only [Bool.not_eq_true'] at branch
    simp [SeqEffect,execute,rebaseOp,withIP,branch]
  · contradiction

-- A linear trace records only offsets and lengths, and reads all
-- instructions from the source slice or the installed image.
def sourceRun (src : Slice U8) (pc : U64) (s : State) (i : Nat) : Nat → State
  | 0 => withIP s (pc.bv + BitVec.ofNat 64 i)
  | fuel+1 =>
    let (n,op) := decode (sourceBytes src i)
    let t := execute (withIP s (pc.bv + BitVec.ofNat 64 i)) op
      (pc.bv + BitVec.ofNat 64 (i+n))
    sourceRun src pc t (i+n) fuel

def Straight (src : Slice U8) (pc dst : U64) (b e : x86.Block)
    (s : State) (i k : Nat) : Nat → Prop
  | 0 => i = b.consumed.val ∧ k = b.len.val
  | fuel+1 =>
    ∃ n m op, decode (sourceBytes src i) = (n,op) ∧ advances s op ∧
    BlockLoaded s.mem dst.bv b ∧
    decode (outputBytes s e k) = (m,rebaseOp (pc.bv + BitVec.ofNat 64 (i+n))
      (s.rip + BitVec.ofNat 64 m) id op) ∧
    Straight src pc dst b e (steps s 1) (i+n) (k+m) fuel

theorem source_ip (src : Slice U8) (pc : U64) (s : State) (i fuel : Nat) (p : Addr) :
    sourceRun src pc (withIP s p) i fuel = sourceRun src pc s i fuel := by
  cases fuel <;> rw [sourceRun,sourceRun] <;> rfl

theorem straight_steps (src : Slice U8) (pc dst : U64) (b e : x86.Block)
    (s : State) (i k fuel : Nat)
    (built : x86.relocate src pc dst b.consumed = ok (.Ok e))
    (accepted : validator.x86 src pc dst b = ok (.Ok ()))
    (base : s.rip = dst.bv + BitVec.ofNat 64 k)
    (ready : s.fault = false) (live : s.halted = false)
    (trace : Straight src pc dst b e s i k fuel) :
    let u := steps s fuel
    let v := sourceRun src pc s i fuel
    u = withIP v (dst.bv + BitVec.ofNat 64 b.len.val) ∧
    v.rip = pc.bv + BitVec.ofNat 64 b.consumed.val ∧ u.fault = false ∧ u.halted = false := by
  induction fuel generalizing s i k with
  | zero =>
    rw [Straight] at trace
    obtain ⟨rfl,rfl⟩ := trace
    rw [← base]
    exact ⟨rfl,rfl,ready,live⟩
  | succ fuel ih =>
    rw [Straight] at trace
    obtain ⟨n,m,op,source,linear,load,pair,more⟩ := trace
    have eq := validated_execution _ _ _ _ _ _ _ built accepted base load ready live
    rw [pair] at eq
    obtain ⟨same,safe,running,_⟩ := advancing_effect s (pc.bv + BitVec.ofNat 64 i)
      (pc.bv + BitVec.ofNat 64 (i+n)) (s.rip + BitVec.ofNat 64 m) op id linear
    dsimp only at eq
    have p : (steps s 1).rip = dst.bv + BitVec.ofNat 64 (k+m) := by
      rw [eq,same]; simp [withIP,base,BitVec.ofNat_add,BitVec.add_assoc]
    have h := ih (steps s 1) (i+n) (k+m) p (by rw [eq,safe,ready]) (by rw [eq,running,live]) more
    dsimp only at h ⊢
    rw [sourceRun,source]
    rw [eq,same,source_ip] at h
    rw [← same,← eq] at h
    exact h

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

-- The actual emitted live patch covers one instruction, so no later
-- instruction boundary can lie inside its modified byte interval.
theorem live_instruction_nonoverlap (src pad body out : Slice U8) (target base : Usize)
    (p : patch.Patch) (empty : pad.length = 0)
    (plan : patch.intel src pad target true base body = ok (.Ok p,out)) :
    ∃ skip input i, patch.landing src = ok (.Ok skip) ∧
      window src skip (if skip = 0#usize then 32#usize else 28#usize) = ok (.Ok input) ∧ x86.decode input = ok (.Ok i) ∧
      p.len = i.len ∧ 5 ≤ p.len.val ∧ p.len.val ≤ 8 ∧
      (p.at &&& 7#usize).val + p.len.val ≤ 8 ∧
      ∀ next : Nat, next = 0 ∨ i.len.val ≤ next → next < p.len.val → next = 0 := by
  obtain ⟨skip,input,i,landing,bytes,decoded,_,size,lo,hi,fit⟩ :=
    (intel_summary _ _ _ _ _ _ _ _ plan).2 rfl empty
  refine ⟨skip,input,i,landing,bytes,decoded,size,lo,hi,fit,?_⟩
  intro next boundary inside
  rw [size] at inside
  omega
