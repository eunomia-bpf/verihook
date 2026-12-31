import InlineHookCore.Verification.Sync
namespace inline_hook_core.OsOps
open inline_hook_core.Sync
open inline_hook_core CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
set_option maxHeartbeats 4000000

variable {S V : Type}
abbrev Buffer := Array U8 512#usize

abbrev statBody (o : os_ops.LinuxOs S U8) :=
  fun (r,s,b,n) => os_ops.read_proc_once_ops_loop.body o r s b n

-- Only states reachable from the actual initial buffer and iterator need
-- returning operations. In particular the byte index stays within the slice.
inductive Reaches {A B : Type} (f : A → RustM (ControlFlow A B)) (x : A) : A → Prop where
  | begin : Reaches f x x
  | next {u v} : Reaches f x u → f u = ok (.cont v) → Reaches f x v

private theorem finish {A B : Type} (f : Iter × A → RustM (ControlFlow (Iter × A) B))
    (move : ∀ x y, f x = ok (.cont y) → remaining y.1 < remaining x.1)
    (initial : Iter × A) (total : ∀ x, Reaches f initial x → Total (f x))
    (x : Iter × A) (reach : Reaches f initial x) :
    Bounded f x (remaining x.1) (loop f x) := by
  obtain ⟨step,h⟩ := total x reach
  rw [loop,h,bind_ok]
  cases step with
  | done v => exact ⟨v,rfl,.stop h⟩
  | cont y =>
    have lt := move x y h
    obtain ⟨v,hv,run⟩ := finish f move initial total y (.next reach h)
    exact ⟨v,hv,.more h lt run⟩
termination_by remaining x.1

private theorem final_step {A B : Type} (f : Iter × A → RustM (ControlFlow (Iter × A) B))
    (move : ∀ x y, f x = ok (.cont y) → remaining y.1 < remaining x.1)
    (initial x : Iter × A) (reach : Reaches f initial x) (v : B) (h : loop f x = ok v) :
    ∃ y, Reaches f initial y ∧ f y = ok (.done v) := by
  rw [loop] at h
  obtain ⟨step,hs,h⟩ := unbind h
  cases step with
  | done z =>
    simp at h
    exact ⟨x,reach,h ▸ hs⟩
  | cont y =>
    have lt := move x y hs
    exact final_step f move initial y (.next reach hs) v h
termination_by remaining x.1

-- The rank proof holds for every successful continuation, even for arbitrary
-- adapter results. Finite completion additionally needs returning iterations.
def Counted {A B : Type} (body : Iter × A → RustM (ControlFlow (Iter × A) B))
    (s : A) (cap : Usize) (result : RustM B) :=
  (∀ x y, body x = ok (.cont y) → remaining y.1 < remaining x.1) ∧
  (∀ v, result = ok v → ∃ y, Reaches body (first cap,s) y ∧ body y = ok (.done v)) ∧
  ((∀ x, Reaches body (first cap,s) x → Total (body x)) → Bounded body (first cap,s) cap.val result)

private theorem counted {A B : Type} (f : Iter × A → RustM (ControlFlow (Iter × A) B))
    (s : A) (cap : Usize)
    (move : ∀ r t y, f (r,t) = ok (.cont y) → remaining y.1 < remaining r) :
    Counted f s cap (loop f (first cap,s)) :=
  by
    have lt : ∀ x y, f x = ok (.cont y) → remaining y.1 < remaining x.1 := fun (r,t) => move r t
    exact ⟨lt,final_step f lt _ _ .begin,fun ht => finish f lt _ ht _ .begin⟩

-- Eliminate successful monadic binds until the extracted continuation is visible.
local macro "consume " h:ident " into " y:ident " using " dec:ident : tactic =>
  `(tactic| repeat' first
    | solve | simp at $h:ident
    | solve | simp at $h:ident; subst $y; exact $dec
    | obtain ⟨_,_, $h⟩ := unbind $h
    | dsimp! only at $h:ident
    | split at $h:ident)

theorem stat_bound (o : os_ops.LinuxOs S U8) (s : S) (b : Buffer)
    (init : core.array.repeat 512#usize core.U8.Insts.CoreCloneClone 0#u8 = ok b) :
    Counted (statBody o) (s,b,0#usize) sync.MAX_EINTR_RETRIES (os_ops.read_proc_once_ops o s) := by
  rw [os_ops.read_proc_once_ops,init,bind_ok]
  apply counted
  rintro r ⟨u,buf,n⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [statBody,os_ops.read_proc_once_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    consume h into y using dec
  · simp at h

abbrev auxBody (o : os_ops.LinuxOs S Usize) (k : Usize) :=
  fun (r,s,b) => os_ops.aux_value_ops_loop.body o k r s b

theorem aux_bound (o : os_ops.LinuxOs S Usize) (s : S) (k : Usize) (b : Array Usize 128#usize)
    (init : core.array.repeat 128#usize core.Usize.Insts.CoreCloneClone 0#usize = ok b) :
    Counted (auxBody o k) (s,b) sync.MAX_EINTR_RETRIES (os_ops.aux_value_ops o s k) := by
  rw [os_ops.aux_value_ops,init,bind_ok]
  apply counted
  rintro r ⟨u,buf⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [auxBody,os_ops.aux_value_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    consume h into y using dec
  · simp at h

abbrev lineBody (o : os_ops.LinuxOs S U8) (v : os_ops.Lines V) :=
  fun (r,s,t,c,b,n,tr) => os_ops.each_line_read_ops_loop.body o v r s t c b n tr

theorem line_bound (o : os_ops.LinuxOs S U8) (v : os_ops.Lines V) (s : S) (t : V) (b : Buffer)
    (init : core.array.repeat 512#usize core.U8.Insts.CoreCloneClone 0#u8 = ok b) :
    Counted (lineBody o v) (s,t,b,b,0#usize,false) sync.MAX_PROC_READS
      (os_ops.each_line_read_ops o v s t) := by
  rw [os_ops.each_line_read_ops,init,bind_ok]
  apply counted
  rintro r ⟨u,w,c,buf,n,tr⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [lineBody,os_ops.each_line_read_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    consume h into y using dec
  · simp at h

abbrev feedBody (v : os_ops.Lines V) (c : Buffer) (n : Usize) :=
  fun (r,t,b,u,tr,a) => os_ops.feed_loop.body v c n r t b u tr a

theorem feed_bound (v : os_ops.Lines V) (t : V) (c b : Buffer) (n u : Usize) (tr : Bool) :
    Counted (feedBody v c n) (t,b,u,tr,0#usize) n (os_ops.feed v t c n b u tr) := by
  apply counted
  rintro r ⟨w,buf,used,trunc,a⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [feedBody,os_ops.feed_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    consume h into y using dec
  · simp at h

abbrev walkBody (o : os_ops.DarwinOs S) (stop : Usize) :=
  fun (r,s,a,w) => os_ops.darwin_walk_loop.body o stop r s a w

theorem walk_bound (o : os_ops.DarwinOs S) (s : S) (a stop : Usize) :
    Counted (walkBody o stop) (s,a,none) sync.MAX_VMA_STEPS (os_ops.darwin_walk o s a stop) := by
  apply counted
  rintro r ⟨u,x,w⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [walkBody,os_ops.darwin_walk_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    consume h into y using dec
  · simp at h

abbrev candidateBody (o : os_ops.DarwinOs S) (pc page : Usize) (arm : Bool) (a b stop : Usize) :=
  fun (r,s,x,out,n) => os_ops.darwin_candidates_ops_loop.body o pc page arm a b stop r s x out n

theorem candidate_bound (o : os_ops.DarwinOs S) (s : S) (pc page a b x stop : Usize)
    (arm : Bool) (out : Array Usize 64#usize) :
    Counted (candidateBody o pc page arm a b stop) (s,x,out,0#usize) sync.MAX_VMA_STEPS
      (os_ops.darwin_candidates_ops_loop o (first sync.MAX_VMA_STEPS) s pc page arm a b x stop out 0#usize) := by
  apply counted
  rintro r ⟨u,addr,buf,n⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [candidateBody,os_ops.darwin_candidates_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    consume h into y using dec
  · simp at h

abbrev btiBody (f : Slice U8) :=
  fun (r,a) => os_ops.bti_ops_loop.body f r a

theorem bti_bound (flags : Slice U8) (len : Usize) (size : core.slice.Slice.len flags = ok len) :
    Counted (btiBody flags) 0#usize len (os_ops.bti_ops flags) := by
  rw [os_ops.bti_ops,size,bind_ok]
  apply counted
  intro r a y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [btiBody,os_ops.bti_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    obtain ⟨ch,_,h⟩ := unbind h
    split at h <;> simp! only [bind_ok] at h <;> consume h into y using dec
  · obtain ⟨_ | token,_,h⟩ := unbind h
    · simp at h
    · obtain ⟨_,_,h⟩ := unbind h
      simp at h

theorem last_token (flags token : Slice U8) (a : Usize) (r : Iter) (b : Bool)
    (eof : advance r = ok (none,r))
    (tail : core.slice.Slice.get (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      flags ⟨a⟩ = ok (some token))
    (check : maps.bti_token token = ok b) :
    os_ops.bti_ops_loop.body flags r a = ok (.done b) := by
  unfold advance at eof
  simp! only [os_ops.bti_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    eof,bind_ok,tail,check]

abbrev upto (T : Type) := core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T
abbrev spanIdx := core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8
abbrev byteIdx := core.Usize.Insts.CoreSliceIndexSliceIndexSliceT U8

theorem newline_data (v : os_ops.Lines V) (t w : V) (c b b' : Buffer) (n u u' a stop : Usize)
    (tr tr' finish : Bool) (r j : Iter) (chunk part line payload : Slice U8)
    (hn : advance r = ok (some r.start,j)) (succ : r.start + 1#usize = ok stop)
    (hc : core.array.Array.as_slice c = ok chunk)
    (byte : core.slice.Slice.get byteIdx chunk r.start = ok (some 10#u8))
    (piece : core.slice.Slice.get spanIdx chunk ⟨a,stop⟩ = ok (some part))
    (push : maps.push_line b u tr part = ok (true,b',u',tr'))
    (hl : core.array.Array.as_slice b' = ok line)
    (take : core.slice.Slice.get (upto U8) line ⟨u'⟩ = ok (some payload))
    (visit : v.visit t payload tr' = ok (.Ok finish,w)) :
    os_ops.feed_loop.body v c n r t b u tr a =
      if finish then ok (.done (.Ok true,w,b',u',tr')) else ok (.cont (j,w,b',0#usize,false,stop)) := by
  unfold advance at hn
  unfold byteIdx at byte
  unfold spanIdx at piece
  unfold upto at take
  simp! only [os_ops.feed_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,succ,hc,byte,piece,push,hl,take,visit,core.option.Option.ok_or,ite_true,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

theorem read_data (o : os_ops.LinuxOs S U8) (v : os_ops.Lines V) (s z : S) (t w : V)
    (c b b' : Buffer) (u u' : Usize) (tr tr' finish : Bool) (r j : Iter) (rc : Isize)
    (raw bytes : Slice U8) (back : Slice U8 → Buffer)
    (hn : advance r = ok (some r.start,j)) (hc : core.array.Array.as_mut_slice c = ok (raw,back))
    (read : o.read s raw = ok (rc,z,bytes))
    (intr : rc ≠ abi.EINTR) (pos : 0#isize < rc) (fits : rc ≤ 512#isize)
    (feed : os_ops.feed v t (back bytes) (IScalar.hcast .Usize rc) b u tr = ok (.Ok finish,w,b',u',tr')) :
    os_ops.each_line_read_ops_loop.body o v r s t c b u tr =
      if finish then ok (.done (.Ok (),z,w)) else ok (.cont (j,z,w,back bytes,b',u',tr')) := by
  unfold advance at hn
  simp! only [os_ops.each_line_read_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,hc,read,intr,not_lt.mpr pos.le,pos.ne',not_lt.mpr fits,ite_false,lift,feed,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

theorem aux_data (o : os_ops.LinuxOs S Usize) (s z : S) (k stop count answer : Usize)
    (r j : Iter) (b : Array Usize 128#usize) (rc : Isize)
    (raw bytes arr data : Slice Usize) (back : Slice Usize → Array Usize 128#usize)
    (hn : advance r = ok (some r.start,j)) (hc : core.array.Array.as_mut_slice b = ok (raw,back))
    (read : o.read s raw = ok (rc,z,bytes)) (intr : rc ≠ abi.EINTR)
    (step : abi.read_step 0#usize 1024#usize rc false = ok (.Done stop))
    (hs : core.array.Array.as_slice (back bytes) = ok arr)
    (div : stop / 8#usize = ok count)
    (take : core.slice.Slice.get (upto Usize) arr ⟨count⟩ = ok (some data))
    (parsed : layout.aux data k = ok (.Ok answer)) :
    os_ops.aux_value_ops_loop.body o k r s b = ok (.done (.Ok answer,z)) ∧
    ∃ a b : Usize, b.val = a.val + 1 ∧ Slice.index_usize data a = ok k ∧
      Slice.index_usize data b = ok answer := by
  refine ⟨?_,aux_success data k answer parsed⟩
  unfold advance at hn
  unfold upto at take
  simp! only [os_ops.aux_value_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,hc,read,intr,ite_false,step,hs,div,take,parsed,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,core.result.Result.map_err]

abbrev suffix := core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8

theorem stat_error (o : os_ops.LinuxOs S U8) (s z : S) (b : Buffer) (r j : Iter)
    (used : Usize) (rc : Isize) (raw dst bytes : Slice U8)
    (back : Slice U8 → Buffer) (write : Option (Slice U8) → Slice U8)
    (hn : advance r = ok (some r.start,j)) (hc : core.array.Array.as_mut_slice b = ok (raw,back))
    (dstEq : core.slice.Slice.get_mut suffix raw ⟨used⟩ = ok (some dst,write))
    (read : o.read s dst = ok (rc,z,bytes)) (intr : rc ≠ abi.EINTR) (err : rc < 0#isize) :
    os_ops.read_proc_once_ops_loop.body o r s b used = ok (.done (none,z)) := by
  unfold advance at hn
  unfold suffix at dstEq
  simp! only [os_ops.read_proc_once_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,hc,dstEq,read,intr,ite_false,err,ite_true]

theorem stat_empty (o : os_ops.LinuxOs S U8) (s z : S) (b : Buffer) (r j : Iter)
    (raw dst bytes : Slice U8) (back : Slice U8 → Buffer) (write : Option (Slice U8) → Slice U8)
    (hn : advance r = ok (some r.start,j)) (hc : core.array.Array.as_mut_slice b = ok (raw,back))
    (dstEq : core.slice.Slice.get_mut suffix raw ⟨0#usize⟩ = ok (some dst,write))
    (read : o.read s dst = ok (0#isize,z,bytes)) :
    os_ops.read_proc_once_ops_loop.body o r s b 0#usize = ok (.done (none,z)) := by
  unfold advance at hn
  unfold suffix at dstEq
  simp! only [os_ops.read_proc_once_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,hc,dstEq,read]
  have ne : 0#isize ≠ abi.EINTR := by unfold abi.EINTR; scalar_tac
  have sub : 512#usize - 0#usize = ok 512#usize := by
    change UScalar.sub _ _ = _
    simp [UScalar.sub]
    apply UScalar.eq_of_val_eq
    simp [UScalar.val, UScalarTy.Usize_numBits_eq]
  have add : 0#usize + IScalar.hcast .Usize 0#isize = ok 0#usize := by
    change UScalar.add _ _ = _
    simp [UScalar.add,IScalar.hcast_val_eq]
    simp [UScalar.tryMk,UScalar.tryMkOpt,RustM.ofOption]
  simp [ne,lift,sub,add]

-- Keep both write-back functions from the mutable suffix borrow. The final
-- read may return EOF after earlier iterations filled the buffer.
def StatRead (o : os_ops.LinuxOs S U8) (s z : S) (b : Buffer) (used answer : Usize) :=
  ∃ (before dst bytes raw input : Slice U8) (back : Slice U8 → Buffer)
    (write : Option (Slice U8) → Slice U8) (rc : Isize) (n : Usize),
    core.array.Array.as_mut_slice b = ok (before,back) ∧
    core.slice.Slice.get_mut suffix before ⟨used⟩ = ok (some dst,write) ∧
    o.read s dst = ok (rc,z,bytes) ∧
    used + IScalar.hcast .Usize rc = ok n ∧ 0 < n.val ∧ n.val ≤ 512 ∧
    core.array.Array.as_slice (back (write (some bytes))) = ok raw ∧
    core.slice.Slice.get (upto U8) raw ⟨n⟩ = ok (some input) ∧
    maps.parse_stat_starttime input = ok (some answer)

theorem stat_prefix (o : os_ops.LinuxOs S U8) (s z : S) (b : Buffer) (r : Iter)
    (used answer : Usize)
    (h : os_ops.read_proc_once_ops_loop.body o r s b used = ok (.done (some answer,z))) :
    StatRead o s z b used answer := by
  rcases advance_cases r with ⟨j,_,_,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [os_ops.read_proc_once_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok,lift] at h
  · obtain ⟨⟨before,back⟩,mutSlice,h⟩ := unbind h
    obtain ⟨⟨_ | dst,write⟩,getDst,h⟩ := unbind h
    · simp at h
    obtain ⟨⟨rc,v,bytes⟩,read,h⟩ := unbind h
    dsimp! only at h
    split at h
    · simp at h
    split at h
    · simp at h
    obtain ⟨room,diff,h⟩ := unbind h
    have sub := value Usize.sub_spec diff
    split at h
    · simp at h
    obtain ⟨n,sum,h⟩ := unbind h
    have add := value Usize.add_spec sum
    split at h
    · simp at h
    have pos : 0 < n.val := by scalar_tac
    have cap : n.val ≤ 512 := by scalar_tac
    split at h
    case' isFalse =>
      split at h
      case isFalse => simp at h
    all_goals
      obtain ⟨raw,view,h⟩ := unbind h
      obtain ⟨_ | input,take,h⟩ := unbind h
      · simp! [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at h
      simp! only [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,bind_ok] at h
      obtain ⟨result,parsed,h⟩ := unbind h
      simp at h
      exact ⟨before,dst,bytes,raw,input,back,write,rc,n,mutSlice,getDst,
        h.2 ▸ read,sum,pos,cap,view,take,parsed.trans (congrArg ok h.1)⟩
  · simp at h

theorem stat_success (o : os_ops.LinuxOs S U8) (s z : S) (answer : Usize)
    (h : os_ops.read_proc_once_ops o s = ok (some answer,z)) :
    ∃ initial r u buf used,
      core.array.repeat 512#usize core.U8.Insts.CoreCloneClone 0#u8 = ok initial ∧
      Reaches (statBody o) (first sync.MAX_EINTR_RETRIES,s,initial,0#usize) (r,u,buf,used) ∧
      statBody o (r,u,buf,used) = ok (.done (some answer,z)) ∧
      StatRead o u z buf used answer := by
  have run := h
  unfold os_ops.read_proc_once_ops at h
  obtain ⟨b,init,_⟩ := unbind h
  obtain ⟨⟨r,u,buf,n⟩,reach,done⟩ := (stat_bound o s b init).2.1 _ run
  exact ⟨b,r,u,buf,n,init,reach,done,stat_prefix o u z buf r n answer done⟩

theorem aux_match (o : os_ops.LinuxOs S Usize) (s z : S) (key answer : Usize)
    (run : os_ops.aux_value_ops o s key = ok (.Ok answer,z)) :
    ∃ initial r u arr, ∃ (dst words raw data : Slice Usize), ∃ back rc, ∃ (stop count a b : Usize),
      core.array.repeat 128#usize core.Usize.Insts.CoreCloneClone 0#usize = ok initial ∧
      Reaches (auxBody o key) (first sync.MAX_EINTR_RETRIES,s,initial) (r,u,arr) ∧
      auxBody o key (r,u,arr) = ok (.done (.Ok answer,z)) ∧
      core.array.Array.as_mut_slice arr = ok (dst,back) ∧
      o.read u dst = ok (rc,z,words) ∧
      abi.read_step 0#usize 1024#usize rc false = ok (.Done stop) ∧
      core.array.Array.as_slice (back words) = ok raw ∧
      stop / 8#usize = ok count ∧
      core.slice.Slice.get (upto Usize) raw ⟨count⟩ = ok (some data) ∧
      layout.aux data key = ok (.Ok answer) ∧
      b.val = a.val + 1 ∧ Slice.index_usize data a = ok key ∧ Slice.index_usize data b = ok answer := by
  have h := run
  unfold os_ops.aux_value_ops at h
  obtain ⟨buf,init,_⟩ := unbind h
  obtain ⟨⟨r,u,arr⟩,reach,done⟩ := (aux_bound o s key buf init).2.1 _ run
  have h := done
  rcases advance_cases r with ⟨j,_,_,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [auxBody,os_ops.aux_value_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · obtain ⟨⟨dst,back⟩,mutSlice,h⟩ := unbind h
    obtain ⟨⟨rc,v,words⟩,read,h⟩ := unbind h
    dsimp! only at h
    split at h
    · simp at h
    obtain ⟨step,status,h⟩ := unbind h
    cases step with
    | More | Failed => simp at h
    | Done stop =>
      obtain ⟨raw,view,h⟩ := unbind h
      obtain ⟨count,div,h⟩ := unbind h
      obtain ⟨_ | data,take,h⟩ := unbind h
      · simp! [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
          core.convert.From.Blanket.from] at h
      simp! only [core.option.Option.ok_or,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch] at h
      obtain ⟨res,parsed,h⟩ := unbind h
      cases res with
      | Err =>
        simp! [core.result.Result.map_err,os_ops.aux_value_ops.closure.Insts.CoreOpsFunctionFnOnceTupleErrorI32,
          os_ops.aux_value_ops.closure.Insts.CoreOpsFunctionFnOnceTupleErrorI32.call_once] at h
      | Ok value =>
        simp! [core.result.Result.map_err] at h
        rw [h.1] at parsed
        obtain ⟨a,b,eq,hk,hv⟩ := aux_success data key answer parsed
        exact ⟨buf,r,u,arr,dst,words,raw,data,back,rc,stop,count,a,b,init,reach,done,
          mutSlice,h.2 ▸ read,status,view,div,take,parsed,eq,hk,hv⟩
  · simp at h

abbrev Request := Usize × Usize × Usize × Usize × Usize × Usize

theorem validate_data (x n f lo hi pg : Usize) :
    os_ops.validate (x,n,f,lo,hi,pg) = abi.VerifiedProtect.new x n f lo hi pg := rfl



private theorem spec_total {A : Type} {m : RustM A} {p : A → Prop} (h : WP.spec m p) :
    Total m := by
  cases m using RustM.cases <;> simp_all [Total]

private theorem checked_total (x n : Usize) : Total (core.num.Usize.checked_add x n) := by
  simp! only [core.num.Usize.checked_add,core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize,bind_ok]
  generalize UScalar.overflowing_add x n = pair
  obtain ⟨v,b⟩ := pair
  cases b <;> exact ⟨_,rfl⟩

private theorem masked_monotone (x m z : Usize) (h : x.val + m.val ≤ z.val) :
    (x &&& ~~~m).val ≤ (z &&& ~~~m).val := by
  have low (a b : Usize) : (a &&& b).val ≤ a.val := by
    change (a.bv &&& b.bv).toNat ≤ a.bv.toNat
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  have bits : (z.bv &&& ~~~m.bv) ||| (m.bv &&& z.bv) = z.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true]
    cases m.bv.getLsbD i <;> simp
  have upper : z.val ≤ (z &&& ~~~m).val + (m &&& z).val := by
    have eq := congrArg BitVec.toNat bits
    rw [BitVec.toNat_or] at eq
    exact le_trans (le_of_eq eq.symm) Nat.or_le_add
  have := low x (~~~m)
  have := low m z
  omega

private theorem pages_total (x n pg : Usize) : Total (layout.pages x n pg) := by
  by_cases big : pg ≥ 4096#usize
  · obtain ⟨m,sub⟩ := spec_total (Usize.sub_bv_spec (x := pg) (y := 1#usize) (by scalar_tac))
    simp only [layout.pages,layout.valid_page,big,ite_true,sub,bind_ok,lift]
    split
    case isFalse => exact ⟨_,rfl⟩
    split
    case isTrue => exact ⟨_,rfl⟩
    obtain ⟨_ | endAddr,ha⟩ := checked_total x n
    · rw [ha,bind_ok]
      simp [Total,core.option.Option.and_then,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from]
    have he := checked_size _ _ _ ha
    simp only [ha,bind_ok,core.option.Option.and_then,
      layout.pages.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once]
    obtain ⟨_ | rounded,hz⟩ := checked_total endAddr m
    · simp [Total,hz,core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from]
    have last := checked_size _ _ _ hz
    have le := masked_monotone x m rounded (by omega)
    obtain ⟨len,hl⟩ := spec_total (Usize.sub_bv_spec le)
    simp! only [hz,core.option.Option.ok_or,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,hl]
    exact ⟨_,rfl⟩
  · simp only [layout.pages,layout.valid_page,big,ite_false,bind_ok]
    exact ⟨_,rfl⟩

theorem protect_total (x n f lo hi pg : Usize) : Total (abi.VerifiedProtect.new x n f lo hi pg) := by
  obtain ⟨res,h⟩ := pages_total x n pg
  rw [abi.VerifiedProtect.new,h,bind_ok]
  cases res with
  | Err => exact ⟨_,rfl⟩
  | Ok pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨_,_,m,z,_,_,_,eq⟩ := protection_span _ _ _ _ _ h
    have fits : a.val + b.val ≤ Usize.max := by
      rw [eq,Usize.max_def]
      have bound := (z &&& ~~~m).hmax
      simp [UScalarTy.Usize_numBits_eq,Usize.numBits] at bound ⊢
      omega
    obtain ⟨stop,hs⟩ := spec_total (Usize.add_bv_spec fits)
    dsimp! only
    split
    · exact ⟨_,rfl⟩
    split <;> simp! only [bind_ok,lift,hs] <;>
      repeat' first | split | exact ⟨_,rfl⟩

theorem walk_step (o : os_ops.DarwinOs S) (s z : S) (x stop lo hi f mask next : Usize)
    (want : Option Usize) (r j : Iter) (hn : advance r = ok (some r.start,j))
    (region : o.region s x = ok (.Ok (lo,hi,f),z))
    (select : core.option.Option.unwrap_or want f = ok mask)
    (cover : maps.cover x stop lo hi f mask = ok next) :
    os_ops.darwin_walk_loop.body o stop r s x want =
      if next > x then
        if next = stop then ok (.done (.Ok mask,z)) else ok (.cont (j,z,next,some mask))
      else ok (.done (.Err abi.EOPNOTSUPP,z)) := by
  unfold advance at hn
  simp! only [os_ops.darwin_walk_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,region,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,select,cover]

theorem self_overlap (linux : os_ops.Protect S) (darwin : os_ops.DarwinOs V)
    (s : S) (v : V) (x n f lo hi pg restore : Usize) (pc : Nat)
    (drop : OS.dropExec f) (active : OS.Active lo hi pc)
    (hit : OS.pageSpan x.val n.val pg.val pc) :
    os_ops.linux_protect_ops linux s (x,n,f,lo,hi,pg) = ok (abi.EACCES,s) ∧
    os_ops.darwin_protect_ops darwin v (x,n,f,lo,hi,pg) restore = ok (abi.EACCES,v) := by
  obtain ⟨_ | p,h⟩ := protect_total x n f lo hi pg
  · rw [os_ops.linux_protect_ops,os_ops.darwin_protect_ops,validate_data,h,bind_ok,bind_ok]
    exact ⟨rfl,rfl⟩
  have safe := OS.verified_protect h
  obtain ⟨low,high⟩ := (safe.span pc).mp hit
  exact (safe.disjoint (safe.exactFlags.symm ▸ drop) pc active
    (fun a b c => ⟨c.2.2.1.trans low, high.trans_le c.2.2.2⟩)).elim

theorem linux_data (o : os_ops.Protect S) (s : S) (req : Request) (p : abi.VerifiedProtect)
    (h : os_ops.validate req = ok (some p)) :
    os_ops.linux_protect_ops o s req = o.apply s p false := by
  rw [os_ops.linux_protect_ops,h,bind_ok]

-- A mismatch selects the caller's original permission, even when the query
-- failed. Validation and the actual OS result remain visible in this equation.
def rollback (o : os_ops.DarwinOs S) (v : S) (p : abi.VerifiedProtect)
    (lo hi pg restore : Usize) : RustM (I32 × S) := do
  let valid ← abi.VerifiedProtect.new p.addr p.size restore lo hi pg
  match valid with
  | none => ok (abi.EACCES,v)
  | some back =>
    let (_,z) ← o.ProtectInst.apply v back false
    ok (abi.EACCES,z)

def verifyRegion (o : os_ops.DarwinOs S) (s : S) (p : abi.VerifiedProtect)
    (lo hi pg restore : Usize) : RustM (I32 × S) := do
  let (region,v) ← os_ops.darwin_perms_ops o s p.addr p.size
  let observed ← core.result.Result.unwrap_or region 0#usize
  let result ← abi.revert p.flags observed restore
  match result with
  | none => ok (0#i32,v)
  | some mask => rollback o v p lo hi pg mask

theorem darwin_rollback (o : os_ops.DarwinOs S) (s v : S) (p : abi.VerifiedProtect)
    (lo hi pg observed : Usize) (region : core.result.Result Usize I32)
    (query : os_ops.darwin_perms_ops o s p.addr p.size = ok (region,v))
    (obs : core.result.Result.unwrap_or region 0#usize = ok observed) (bad : p.flags ≠ observed) :
    verifyRegion o s p lo hi pg abi.RX = rollback o v p lo hi pg abi.RX ∧
    verifyRegion o s p lo hi pg abi.READ = rollback o v p lo hi pg abi.READ ∧
    verifyRegion o s p lo hi pg abi.RW = rollback o v p lo hi pg abi.RW := by
  obtain ⟨text,got,fresh⟩ := darwin_protect_rollback _ _ bad
  simp! [verifyRegion,query,obs,text,got,fresh]

def tryProtect (o : os_ops.DarwinOs S) (s : S) (p : abi.VerifiedProtect)
    (lo hi pg restore : Usize) : RustM (I32 × S) := do
  let (rc,v) ← o.ProtectInst.apply s p false
  if rc != 0#i32 then
    if p.flags &&& 2#usize = 0#usize then ok (abi.EACCES,v)
    else
      let (retry,z) ← o.ProtectInst.apply v p true
      if retry != 0#i32 then ok (abi.EACCES,z) else verifyRegion o z p lo hi pg restore
  else verifyRegion o v p lo hi pg restore

theorem darwin_data (o : os_ops.DarwinOs S) (s : S) (x n f lo hi pg restore : Usize)
    (p : abi.VerifiedProtect) (h : os_ops.validate (x,n,f,lo,hi,pg) = ok (some p)) :
    os_ops.darwin_protect_ops o s (x,n,f,lo,hi,pg) restore =
      if p.flags &&& 4#usize = 0#usize then
        (do let (safe,v) ← o.spares_callees s p
            if safe then tryProtect o v p lo hi pg restore else ok (abi.EACCES,v))
      else tryProtect o s p lo hi pg restore := by
  obtain ⟨addr,size,flags⟩ := OS.protect_fields p
  simp! only [os_ops.darwin_protect_ops,h,bind_ok,addr,size,flags,lift]
  rfl

theorem darwin_perms (o : os_ops.DarwinOs S) (s : S) (x n stop : Usize)
    (sum : core.num.Usize.checked_add x n = ok (some stop)) (ne : x ≠ stop) :
    os_ops.darwin_perms_ops o s x n = os_ops.darwin_walk o s x stop := by
  simp! [os_ops.darwin_perms_ops,sum,ne,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

theorem perms_data (line : Slice U8) (x n f : Usize) (h : maps.lookup line x n = ok (.Ok f)) :
    os_ops.perms_ops line x n = ok (some f) := by
  rw [os_ops.perms_ops,h,bind_ok]
  rfl

theorem candidates_data (line : Slice U8) (pc stop page low covered a b f next larger : Usize)
    (arm : Bool) (out out' : Array Usize 64#usize) (count count' : Usize) (rx : Usize × Usize)
    (parse : maps.parse_line line = ok (some (a,b,f)))
    (cov : maps.cover covered stop a b f abi.RX = ok next)
    (cand : layout.candidate out count pc page arm low a = ok (count',out'))
    (advanceLow : layout.larger low b = ok larger) :
    os_ops.candidates_ops line pc stop page arm (low,covered) (out,count,rx) =
      ok ((larger,next), (out',count',if f = abi.RX ∧ a ≤ pc ∧ pc < b then (a,b) else rx)) := by
  simp! only [os_ops.candidates_ops,parse,cov,bind_ok]
  by_cases exec : f = abi.RX <;> by_cases left : a ≤ pc <;> by_cases right : pc < b <;>
    simp! only [exec,left,right,ite_true,ite_false,decide_true,decide_false,bind_ok,cand,advanceLow,
      Bool.false_eq_true,and_true,true_and,false_and,and_false]

theorem darwin_candidates_denied (o : os_ops.DarwinOs S) (s v : S) (pc n page f : Usize) (arm : Bool)
    (h : os_ops.darwin_perms_ops o s pc n = ok (.Ok f,v)) (bad : f ≠ abi.RX) :
    os_ops.darwin_candidates_ops o s pc n page arm = ok (.Err abi.EOPNOTSUPP,v) := by
  simp! only [os_ops.darwin_candidates_ops,h,bind_ok,bne_iff_ne,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  exact ite_eq_left bad

theorem candidate_step (o : os_ops.DarwinOs S) (s v : S) (pc page a b x stop hi next f : Usize)
    (arm : Bool) (out out' : Array Usize 64#usize) (n n' : Usize) (r j : Iter)
    (hn : advance r = ok (some r.start,j)) (inside : x < stop)
    (region : o.region s x = ok (.Ok (hi,next,f),v))
    (cand : layout.candidate out n pc page arm x hi = ok (n',out')) :
    os_ops.darwin_candidates_ops_loop.body o pc page arm a b stop r s x out n =
      if next ≤ x then ok (.done (.Err abi.EOPNOTSUPP,v)) else ok (.cont (j,v,next,out',n')) := by
  unfold advance at hn
  simp! [os_ops.darwin_candidates_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,not_le.mpr inside,region,cand,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

def header (line : Slice U8) (bytes : Array U8 8#usize) := do
  let s ← core.array.Array.as_slice bytes
  core.slice.Slice.starts_with core.U8.Insts.CoreCmpPartialEqU8 line s

theorem threads_data (line : Slice U8) (found tr yes : Bool)
    (head : header line (Array.make 8#usize
      [84#u8,104#u8,114#u8,101#u8,97#u8,100#u8,115#u8,58#u8]) = ok true)
    (parsed : maps.single_threaded line = ok yes) :
    os_ops.single_threaded_ops line tr found =
      if found || tr || !yes then ok (.Err abi.EBUSY,found) else ok (.Ok false,true) := by
  unfold header at head
  obtain ⟨s,hs,h⟩ := unbind head
  cases found <;> cases tr <;> cases yes <;> simp! [os_ops.single_threaded_ops,hs,h,parsed]

theorem guarded_data (line flags : Slice U8) (pc : Usize) (b : Bool)
    (head : header line (Array.make 8#usize
      [86#u8,109#u8,70#u8,108#u8,97#u8,103#u8,115#u8,58#u8]) = ok true)
    (tail : core.slice.Slice.get (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      line ⟨8#usize⟩ = ok (some flags)) (check : os_ops.bti_ops flags = ok b) :
    os_ops.guarded_ops line pc true false = ok (.Ok (some b),true) := by
  unfold header at head
  obtain ⟨s,hs,h⟩ := unbind head
  simp! [os_ops.guarded_ops,hs,h,tail,check,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

theorem darwin_search (o : os_ops.DarwinOs S) (s u v : S) (pc n page a b low stop : Usize)
    (arm : Bool) (out : Array Usize 64#usize)
    (h : os_ops.darwin_perms_ops o s pc n = ok (.Ok abi.RX,u))
    (region : o.region u pc = ok (.Ok (a,b,abi.RX),v)) (left : a ≤ pc) (right : pc < b)
    (search : layout.search pc arm = ok (low,stop))
    (init : core.array.repeat 64#usize core.Usize.Insts.CoreCloneClone 0#usize = ok out) :
    os_ops.darwin_candidates_ops o s pc n page arm =
      os_ops.darwin_candidates_ops_loop o (first sync.MAX_VMA_STEPS) v pc page arm a b low stop out 0#usize := by
  simp! only [os_ops.darwin_candidates_ops,h,bind_ok,region,bne_self_eq_false,Bool.false_eq_true,
    ite_false,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  have rx : abi.RX.val = 5 := by unfold abi.RX; simp
  simp! only [rx,left,right,bind_ok,ite_true,search,init,first]

theorem token_match (flags token : Slice U8) (a : Usize) (r j : Iter)
    (hn : advance r = ok (some r.start,j)) (space : Slice.index_usize flags r.start = ok 32#u8)
    (piece : core.slice.Slice.get (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        flags ⟨a,r.start⟩ = ok (some token)) (matchToken : maps.bti_token token = ok true) :
    os_ops.bti_ops_loop.body flags r a = ok (.done true) := by
  unfold advance at hn
  simp! only [os_ops.bti_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    hn,bind_ok,space,piece,matchToken,ite_true]
  split <;> first | solve | simp! | contradiction

theorem permission_miss (line : Slice U8) (x n : Usize) (e : inline_hook_core.Error)
    (h : maps.lookup line x n = ok (.Err e)) : os_ops.perms_ops line x n = ok none := by
  rw [os_ops.perms_ops,h,bind_ok]
  rfl

end inline_hook_core.OsOps
