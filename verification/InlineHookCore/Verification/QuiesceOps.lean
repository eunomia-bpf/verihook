import InlineHookCore.Verification.Quiesce
import InlineHookCore.Verification.OsOps

namespace inline_hook_core.QuiesceOps
open inline_hook_core.Sync inline_hook_core.OsOps
open inline_hook_core CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable {S C : Type} (o : quiesce.QuiesceOs S)
abbrev Disposition := Array Usize 4#usize
abbrev Status := core.result.Result I32 I32
abbrev Round := quiesce.Round

-- Every successful continuation carries precisely the successor returned by
-- Range.next. Completion additionally assumes returning reachable iterations,
-- as in OsOps.Counted. Neither scheduling nor elapsed time enters the rank.
local macro "rank_step " h:ident " into " y:ident " using " dec:ident : tactic =>
  `(tactic| repeat' first
    | solve | simp at $h:ident
    | solve | simp at $h:ident; subst $y; exact $dec
    | split at $h:ident
    | simp only [bind_ok,bind_assoc] at $h:ident
    | obtain ⟨mid,part, $h⟩ := unbind $h
      try
        split at part <;> repeat' first
          | solve | simp at part
          | (simp at part; subst mid)
          | split at part
          | obtain ⟨_,_,part⟩ := unbind part
          | dsimp! only at part
    | dsimp! only at $h:ident)

theorem save_pending_bound (s : S) (old : Disposition) :
    Counted (fun (r,u) => quiesce.save_pending_loop.body o old r u)
      s 4#usize (quiesce.save_pending_loop o (first 4#usize) s old) := by
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.save_pending_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem pending_data (s t : S) (sig : Usize) (old : Disposition)
    (saved : quiesce.save_pending_loop o (first 4#usize) s old = ok t) :
    quiesce.save_pending o s sig old = o.save_signal t sig := by
  unfold first at saved
  rw [quiesce.save_pending,saved,bind_ok]

theorem release_slot (s a : S) (i : Usize)
    (clear : o.store s i .StartTime 0#usize = ok a) :
    quiesce.retire o s i = o.store a i .TidState 0#usize := by
  rw [quiesce.retire,clear,bind_ok]

-- A different handler belongs to the host. Leave it in place.
theorem preserve_handler (s a b : S) (sig park active : Usize) (handler current old : Disposition)
    (ours : o.handler s = ok (handler,a)) (addr : Array.index_usize handler 0#usize = ok park)
    (query : o.action a sig none = ok (.Ok current,b))
    (observed : Array.index_usize current 0#usize = ok active) (foreign : active ≠ park) :
    quiesce.restore_disposition o s sig old = ok (true,b) := by
  simp! only [quiesce.restore_disposition,ours,addr,query,observed,bind_ok,
    bne_iff_ne.mpr foreign,ite_true]

theorem pc_check (s a : S) (i pid pc : Usize)
    (load : o.load s i .SavedPc = ok (pc,a)) :
    quiesce.Wait.check o (.Pc i pid) s =
      (if pc != 0#usize then ok (core.result.Result.Ok true,a) else do
        let (tid,b) ← o.load a i .TidState
        let (rc,c) ← o.signal b pid tid 0#usize
        if rc != abi.ESRCH then ok (core.result.Result.Ok false,c) else ok (core.result.Result.Err abi.EBUSY,c)) := by
  simp! only [quiesce.Wait.check,load,bind_ok]

theorem exit_dead (s a b : S) (i pid me sig tid expected state mask : Usize)
    (gone : o.signal s pid tid 0#usize = ok (abi.ESRCH,a))
    (read : o.load a i .TidState = ok (state,b)) (bit : quiesce.LEAVING = ok mask) :
    quiesce.Wait.check o (.Exit i pid me sig tid expected) s = ok (.Ok true,b) := by
  simp! only [quiesce.Wait.check,gone,bind_ok,ite_true,read,bit,lift,lifecycle.drained]

theorem exit_mask (s a b c : S) (i pid me sig tid state mask : Usize) (rc : Isize)
    (alive : o.signal s pid tid 0#usize = ok (rc,a)) (present : rc ≠ abi.ESRCH)
    (read : o.load a i .TidState = ok (state,b)) (bit : quiesce.LEAVING = ok mask)
    (leaving : state &&& mask ≠ 0#usize) (other : tid ≠ me) (blocked : Bool)
    (check : quiesce.blocked o b tid sig = ok (.Ok blocked,c)) :
    quiesce.Wait.check o (.Exit i pid me sig tid 0#usize) s = ok (.Ok (!blocked),c) := by
  have left := bne_iff_ne.mpr leaving
  cases blocked <;> simp! only [quiesce.Wait.check,alive,ite_eq_right present,read,bit,lift,
    left,ite_eq_right other,check,lifecycle.drained,bind_ok,bne_self_eq_false,
    Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true]

theorem drain_slots_bound (s : S) (p me sig n d : Usize) (limit : n ≤ quiesce.SLOTS_MAX) :
    Counted (fun (r,u,status) => quiesce.drain_slots_loop.body o p me sig d r u status)
      (s, .Ok ()) n (quiesce.drain_slots o s p me sig n d) := by
  rw [quiesce.drain_slots,ite_eq_left limit]
  apply counted
  rintro r ⟨u,status⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.drain_slots_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem recover_pending_bound (s : S) :
    Counted (fun (r,u) => quiesce.recover_pending_loop.body o  r u)
      s quiesce.SLOTS_MAX (quiesce.recover_pending_loop o (first quiesce.SLOTS_MAX) s) := by
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.recover_pending_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem on_park_bound (s : S) (tid pc : Usize) :
    Counted (fun (r,u) => quiesce.on_park_loop.body o tid pc r u)
      s quiesce.SLOTS_MAX (quiesce.on_park o s tid pc) := by
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.on_park_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem install_bound (s t : S) (top n : Usize) (a : Disposition)
    (handler : o.handler s = ok (a,t)) (size : core.num.Usize.saturating_sub top 36#usize = ok n) :
    Counted (fun (r,u) => quiesce.install_loop.body o top a r u)
      t n (quiesce.install o s top) := by
  simp! only [quiesce.install,handler,bind_ok,size,bind_ok]
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.install_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem invite_bound (q : Round) (s : S) (tid : Usize) :
    Counted (fun (r,u) => quiesce.Round.invite_loop.body o q.pid q.sig q.used q.masked tid r u)
      s q.used (quiesce.Round.invite_loop o (first q.used) q.pid q.sig q.used q.masked s tid) := by
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.invite_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem scan_bound (q : Round) (s : S) (fd : Usize) (buf : Array U8 2048#usize)
    (init : core.array.repeat 2048#usize core.U8.Insts.CoreCloneClone 0#u8 = ok buf) :
    Counted (fun (r,q1,u,seen,found,b) => quiesce.Round.scan_loop.body o fd r q1 u seen found b)
      (q,s,0#usize,false,buf) sync.MAX_PROC_READS (quiesce.Round.scan o q s fd) := by
  rw [quiesce.Round.scan,init,bind_ok]
  apply counted
  rintro r ⟨q1,u,seen,found,b⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.scan_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem await_slots_bound (q : Round) (s : S) :
    Counted (fun (r,u) => quiesce.Round.await_slots_loop.body o q.pid q.deadline r u)
      s q.used (quiesce.Round.await_slots o q s) := by
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.await_slots_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem outside_bound (q : Round) (s : S) (lo hi : Usize) :
    Counted (fun (r,u) => quiesce.Round.outside_loop.body o lo hi r u)
      s q.used (quiesce.Round.outside o q s lo hi) := by
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.outside_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem park_all_bound (q : Round) (s : S) (lo hi : Usize) :
    Counted (fun (r,q1,u) => quiesce.Round.park_all_loop.body o lo hi r q1 u)
      (q,s) 8#usize (quiesce.Round.park_all o q s lo hi) := by
  apply counted
  rintro r ⟨q1,u⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.park_all_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem all_still_parked_bound (q : Round) (s : S) (limit : q.used ≤ quiesce.SLOTS_MAX) :
    Counted (fun (r,u) => quiesce.Round.all_still_parked_loop.body o  r u)
      s q.used (quiesce.Round.all_still_parked o q s) := by
  rw [quiesce.Round.all_still_parked,ite_eq_right (not_lt.mpr limit)]
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.all_still_parked_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem lower_free_bound (q : Round) (s : S) (n : Usize)
    (size : core.num.Usize.saturating_sub q.sig 37#usize = ok n) :
    Counted (fun (r,u) => quiesce.Round.lower_free_loop.body o q.sig r u)
      s n (quiesce.Round.lower_free o q s) := by
  rw [quiesce.Round.lower_free,size,bind_ok]
  apply counted
  rintro r u y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.lower_free_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem settle_bound (q : Round) (s : S) (a b : S) (lo hi : Usize) (k : quiesce.Commit C) (c : C)
    (pid : o.writer_pid s q.pid = ok a) (tid : o.writer_tid a q.me = ok b) :
    Counted (fun (r,p,t,sig,d,n,mask,escape,u) => quiesce.Round.settle_loop.body o k lo hi c r p t sig d n mask escape u)
      (q.pid,q.me,q.sig,q.deadline,q.used,q.masked,q.escaped,b) 16#usize (quiesce.Round.settle o k q s lo hi c) := by
  rw [quiesce.Round.settle,pid,bind_ok,tid,bind_ok]
  apply counted
  rintro r ⟨p,t,sig,d,n,mask,escape,u⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.settle_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem futex_refusal (s a t : S) (lo hi : Usize) (k : quiesce.Commit C) (c : C)
    (rc : core.result.Result Unit I32) (probe : o.futex_ready s = ok (false,a))
    (recover : quiesce.recover_if_pending o a = ok (rc,t)) :
    quiesce.with_quiesced_threads o k s lo hi c = ok ((match rc with
      | .Ok _ => .Err abi.EOPNOTSUPP
      | .Err e => .Err e),t,c) := by
  cases rc <;> simp! only [quiesce.with_quiesced_threads,probe,recover,bind_ok,
    Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem with_quiesced_threads_bound (s a t : S) (lo hi me d pid : Usize) (p : U32) (k : quiesce.Commit C) (c : C)
    (probe : o.futex_ready s = ok (true,a))
    (claim : quiesce.acquire_round o a = ok (.Ok (p,me,d),t))
    (cast : UScalar.cast .Usize p = pid) :
    Counted (fun (r,u,cb,top,q) => quiesce.with_quiesced_threads_loop.body o k lo hi p d r u cb top q)
      (t,c,64#usize,⟨pid,me,0#usize,d,0#usize,false,false⟩) sync.MAX_RT_SIGNALS (quiesce.with_quiesced_threads o k s lo hi c) := by
  simp! only [quiesce.with_quiesced_threads,probe,ite_true,claim,lift,bind_ok,cast,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  apply counted
  rintro r ⟨u,cb,top,q⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.with_quiesced_threads_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem entries_bound (q : Round) (s : S) (data : Slice U8) (flag : Bool) (n len : Usize)
    (size : core.slice.Slice.len data = ok len) :
    Counted (fun (r,q1,u,f,count,pos) => quiesce.Round.entries_loop.body o data r q1 u f count pos)
      (q,s,flag,n,0#usize) len (quiesce.Round.entries o q s data flag n) := by
  rw [quiesce.Round.entries,size,bind_ok]
  apply counted
  rintro r ⟨q1,u,f,count,pos⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.entries_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    rank_step h into y using dec
  · rank_step h into y using hn

theorem invite_result (q : Round) (s t : S) (tid n : Usize) (mask : Bool)
    (rc : core.result.Result Unit I32) (limit : q.used ≤ quiesce.SLOTS_MAX)
    (run : quiesce.Round.invite_loop o (first q.used) q.pid q.sig q.used q.masked s tid =
      ok (rc,n,mask,t)) :
    quiesce.Round.invite o q s tid = ok (rc,{q with used := n, masked := mask},t) := by
  unfold first at run
  simp! only [quiesce.Round.invite,limit,ite_true,run,bind_ok]

-- A refused pre-check leaves the one-shot callback untouched. A successful
-- pre-check threads the callback result through a second scan, including errors.
theorem commit_gate (k : quiesce.Commit C) (q : Round) (s t : S) (c : C) (ready : Bool)
    (check : quiesce.Round.all_still_parked o q s = ok (ready,t)) :
    quiesce.Round.commit_if_parked o k q s c =
      if ready then do
        let (time,u) ← o.now t
        match time with
        | .Err e => ok (core.result.Result.Err e,q,u,c)
        | .Ok now =>
          if now < q.deadline then do
            let (rc,c') ← k.commit c
            let (parked,v) ← quiesce.Round.all_still_parked o q u
            ok (rc,{q with escaped := !parked},v,c')
          else ok (core.result.Result.Err abi.EBUSY,q,u,c)
      else ok (.Err abi.EBUSY,q,t,c) := by
  simp! only [quiesce.Round.commit_if_parked,check,bind_ok]
  cases ready
  · rfl
  simp only [ite_true]
  congr 1
  funext ⟨time,u⟩
  cases time <;> simp! [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

-- Evidence from the successful pass, including the state on both sides of
-- the task scan and the exact clock and PC observations that ended the loop.
def Snapshot (q : Round) (t : S) (lo hi : Usize) : Prop :=
  ∃ prior s a b c d path key before seen after now,
    quiesce.status_field o s path key 10#u32 = ok (.Ok before,a) ∧
    o.tasks a prior = ok (.Ok seen,b,q) ∧
    quiesce.status_field o b path key 10#u32 = ok (.Ok after,c) ∧
    q.used ≤ quiesce.SLOTS_MAX ∧
    lifecycle.snapshot prior.used q.used seen before after = ok true ∧
    o.now c = ok (.Ok now,d) ∧ now < q.deadline ∧
    quiesce.Round.outside o q d lo hi = ok (true,t)

theorem park_all_snapshot (q q' : Round) (s t : S) (lo hi : Usize)
    (park : quiesce.Round.park_all o q s lo hi = ok (.Ok true,q',t)) :
    Snapshot o q' t lo hi := by
  obtain ⟨⟨r,prior,u⟩,_,h⟩ := (park_all_bound o q s lo hi).2.1 _ park
  change quiesce.Round.park_all_loop.body o lo hi r prior u = _ at h
  rcases advance_cases r with ⟨j,_,_,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [quiesce.Round.park_all_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  case inr => simp at h
  obtain ⟨path,_,h⟩ := unbind h
  obtain ⟨key,_,h⟩ := unbind h
  obtain ⟨⟨before,a⟩,pre,h⟩ := unbind h
  cases before <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  case Err => simp at h
  obtain ⟨⟨seen,b,next⟩,scan,h⟩ := unbind h
  cases seen <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  case Err => simp at h
  split at h
  · rename_i limit
    split at h
    · obtain ⟨⟨after,c⟩,post,h⟩ := unbind h
      cases after <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from] at h
      case Err => simp at h
      obtain ⟨stable,snap,h⟩ := unbind h
      cases stable
      · simp only [Bool.false_eq_true,ite_false] at h
        obtain ⟨⟨rc,_⟩,_,h⟩ := unbind h
        cases rc <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
          core.convert.From.Blanket.from] at h <;> simp at h
      simp only [ite_true] at h
      obtain ⟨⟨time,d⟩,clock,h⟩ := unbind h
      cases time <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from] at h
      case Err => simp at h
      split at h
      · rename_i early
        obtain ⟨⟨outside,v⟩,pc,h⟩ := unbind h
        simp at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨prior,u,a,b,c,d,path,key,_,_,_,_,pre,scan,post,limit,snap,clock,early,pc⟩
      simp at h
    · obtain ⟨⟨rc,_⟩,_,h⟩ := unbind h
      cases rc <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
        core.convert.From.Blanket.from] at h <;> simp at h
  simp at h

theorem settle_commit (k : quiesce.Commit C) (q q' : Round) (s a b u v t : S)
    (lo hi now : Usize) (r j : Iter) (c c' : C) (rc : Status) (parked : Bool)
    (next : advance r = ok (some r.start,j)) (reset : o.reset s = ok a)
    (park : quiesce.Round.park_all o {q with masked := false, escaped := false} a lo hi =
      ok (.Ok true,q',b))
    (unmasked : q'.masked = false)
    (check : quiesce.Round.all_still_parked o q' b = ok (true,u))
    (clock : o.now u = ok (.Ok now,v)) (early : now < q'.deadline)
    (commit : k.commit c = ok (rc,c'))
    (post : quiesce.Round.all_still_parked o q' v = ok (parked,t)) :
    Snapshot o q' b lo hi ∧
    quiesce.Round.settle_loop.body o k lo hi c r q.pid q.me q.sig q.deadline
      q.used q.masked q.escaped s = ok (.done (rc,{q' with escaped := !parked},t,c')) := by
  refine ⟨park_all_snapshot o _ _ _ _ _ _ park, ?_⟩
  unfold advance at next
  have gate := commit_gate o k q' b u c true check
  simp! only [ite_true,clock,bind_ok,early,commit,post] at gate
  simp! only [quiesce.Round.settle_loop.body,
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,reset,park,
    bind_ok,unmasked,Bool.false_eq_true,ite_false,ite_true,gate]

theorem release_data (q : Round) (s a b t : S) (now deadline : Usize)
    (rc : core.result.Result Unit I32)
    (wake : o.wake s = ok a) (clock : o.now a = ok (.Ok now,b))
    (budget : core.num.Usize.saturating_add now 100000000#usize = ok deadline)
    (drain : quiesce.drain_slots o b q.pid 0#usize q.sig q.used deadline = ok (rc,t)) :
    quiesce.Round.release o q s = ok (rc,match rc with
      | .Ok _ => {q with used := 0#usize}
      | .Err _ => q,t) := by
  cases rc <;> simp! [quiesce.Round.release,wake,clock,budget,drain,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]

-- Separate the result visible to a handle owner from the cleanup obligation.
-- In particular escape alone never poisons the process gate.
def outcome (clean : Bool) (rc : Status) : Status :=
  if clean then rc else match rc with
    | .Err _ => .Err (-5)#i32
    | .Ok code => .Ok (if code = 0#i32 then (-5)#i32 else code)

theorem finish_data (q q' : Round) (s a b u v w t : S) (old : Disposition)
    (rc : Status) (keep clean : Bool) (released : core.result.Result Unit I32)
    (release : quiesce.Round.release o q s = ok (released,q',a))
    (restore : match released with
      | .Err _ => clean = false ∧ b = a
      | .Ok _ => quiesce.restore_disposition o a q'.sig old = ok (clean,b))
    (tid : o.writer_tid b 0#usize = ok u) (pid : o.writer_pid u 0#usize = ok v)
    (save : (if clean then quiesce.clear_pending o v else o.save_used v q'.used) = ok w)
    (gate : o.finish w (!clean) keep (UScalar.cast .U32 q'.pid) = ok t) :
    quiesce.Round.finish o q s old rc keep =
      ok (outcome (!q'.escaped) (outcome clean rc),q',t) := by
  have firstStatus : lifecycle.finish clean rc = ok (!clean,outcome clean rc) :=
    Live.finish_spec clean rc
  have escape : lifecycle.finish (!q'.escaped) (outcome clean rc) =
      ok (!!q'.escaped,outcome (!q'.escaped) (outcome clean rc)) :=
    Live.finish_spec _ _
  rw [Bool.not_not] at escape
  rw [show (!q'.escaped) = decide (¬ q'.escaped = true) by cases q'.escaped <;> rfl] at escape ⊢
  cases released with
  | Err e =>
    obtain ⟨rfl,rfl⟩ := restore
    simp only [Bool.false_eq_true,ite_false] at save
    simp! only [bind_ok,ite_true,ite_false,Bool.false_eq_true,quiesce.Round.finish,
        release,core.result.Result.is_ok,tid,pid,save,firstStatus,escape,gate,lift]
  | Ok v' =>
    cases clean <;> simp only [Bool.false_eq_true,ite_false,ite_true] at save <;>
      simp! only [bind_ok,ite_true,ite_false,Bool.false_eq_true,quiesce.Round.finish,
        release,core.result.Result.is_ok,restore,tid,pid,save,firstStatus,escape,gate,lift]

theorem reset_step (s a t : S) (r j : Iter)
    (next : advance r = ok (some r.start,j))
    (retire : quiesce.retire o s r.start = ok a) (clear : o.store a r.start .SavedPc 0#usize = ok t) :
    quiesce.recover_pending_loop.body o r s = ok (.cont (j,t)) := by
  unfold advance at next
  simp! only [quiesce.recover_pending_loop.body,
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,retire,clear,bind_ok]

-- The child never polls parent TIDs. Its only slot traversal resets the
-- entire array. Both branches still owe restoration of the borrowed signal.
theorem recover_data (s a b c d e f : S) (p : U32) (me deadline sig : Usize)
    (reset : Bool) (drained : Bool)
    (wake : o.wake s = ok a) (tid : o.writer_tid a 0#usize = ok b)
    (pid : o.writer_pid b 0#usize = ok c) (pending : o.pending c = ok (sig,d))
    (work : if reset then o.save_used d 0#usize = ok e ∧
        quiesce.recover_pending_loop o (first quiesce.SLOTS_MAX) e = ok f ∧ drained = true
      else ∃ n rc, o.used d = ok (n,e) ∧
        quiesce.drain_slots o e (UScalar.cast .Usize p) me sig n deadline = ok (rc,f) ∧
        core.result.Result.is_ok rc = ok drained) :
    quiesce.recover_pending o s p me deadline reset =
      (if drained then
        if sig != 0#usize then do
          let (old,t) ← o.previous f
          let (restored,u) ← quiesce.restore_disposition o t sig old
          if ¬ restored then do
            let v ← o.finish u true false p
            ok (.Err abi.EBUSY,v)
          else do
            let v ← quiesce.clear_pending o u
            ok (.Ok (),v)
        else do
          let v ← quiesce.clear_pending o f
          ok (.Ok (),v)
      else do
        let v ← o.finish f true false p
        ok (.Err abi.EBUSY,v)) := by
  cases reset <;> simp only [Bool.false_eq_true,ite_false,ite_true] at work
  · obtain ⟨n,rc,used,run,done⟩ := work
    simp! only [bind_ok,ite_false,Bool.false_eq_true,quiesce.recover_pending,
      wake,tid,pid,pending,used,run,done,lift]
  · obtain ⟨used,run,rfl⟩ := work
    unfold first at run
    simp! only [bind_ok,ite_true,quiesce.recover_pending,wake,tid,pid,pending,used,run]

theorem reclaim_pending (s a b c d t : S) (p tid : U32) (now deadline me : Usize)
    (stale drain : Bool) (rc : core.result.Result Unit I32)
    (time : o.now s = ok (.Ok now,a)) (budget : core.num.Usize.saturating_add now 90000000#usize = ok deadline)
    (pid : o.pid a = ok (.Ok p,b)) (thread : o.tid b = ok (.Ok tid,c))
    (cast : UScalar.cast .Usize tid = me) (positive : me > 0#usize) (upper : Usize) (leaving : quiesce.LEAVING = ok upper) (valid : me < upper)
    (claim : o.acquire c p = ok (.Ok (stale,drain),d)) (pending : stale || drain)
    (recover : quiesce.recover_pending o d p me deadline stale = ok (rc,t)) :
    quiesce.acquire_round o s = ok ((match rc with
      | .Ok _ => .Ok (p,me,deadline)
      | .Err err => .Err err),t) := by
  cases stale <;> cases drain <;> cases rc <;> simp at pending <;>
    simp! only [bind_ok,ite_true,ite_false,Bool.false_eq_true,quiesce.acquire_round,time,budget,pid,thread,cast,positive,valid,claim,recover,
      leaving,lift,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]

theorem recovery_unlock (s a b t : S) (p : U32) (me d : Usize)
    (busy : o.busy s = ok (true,a)) (claim : quiesce.acquire_round o a = ok (.Ok (p,me,d),b))
    (unlock : o.finish b false false p = ok t) :
    quiesce.recover_if_pending o s = ok (.Ok (),t) := by
  simp! only [quiesce.recover_if_pending,busy,claim,unlock,bind_ok,ite_true,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

abbrev fromIdx := core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8

theorem bad_dirent (data piece : Slice U8) (pos : Usize)
    (tail : core.slice.Slice.get fromIdx data ⟨pos⟩ = ok (some piece))
    (bad : maps.parse_dirent64 piece = ok none) :
    quiesce.entry data pos = ok (.Err abi.EBUSY) := by
  simp! [quiesce.entry,tail,bad,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]

theorem field_data (s t : S) (path field bytes value : Slice U8) (radix : U32)
    (empty raw : Array U8 64#usize) (n : Usize) (rc : core.result.Result Usize I32)
    (init : core.array.repeat 64#usize core.U8.Insts.CoreCloneClone 0#u8 = ok empty)
    (read : o.read_field s path field empty = ok (.Ok (n,false),t,raw))
    (buf : core.array.Array.as_slice raw = ok bytes)
    (part : core.slice.Slice.get (upto U8) bytes ⟨n⟩ = ok (some value))
    (parse : maps.parse_uint value radix = ok rc) :
    quiesce.status_field o s path field radix = ok (rc,t) := by
  simp! [quiesce.status_field,init,read,buf,part,maps.unique_field,parse,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

theorem blocked_data (s t : S) (tid sig start mask : Usize) (path : Array U8 24#usize)
    (bytes file key : Slice U8) (b : Bool)
    (fmt : maps.format_proc_status tid = ok (path,start))
    (buf : core.array.Array.as_slice path = ok bytes)
    (slice : core.slice.Slice.get fromIdx bytes ⟨start⟩ = ok (some file))
    (field : core.array.Array.as_slice (Array.make 7#usize
      [83#u8,105#u8,103#u8,66#u8,108#u8,107#u8,58#u8]) = ok key)
    (read : quiesce.status_field o s file key 16#u32 = ok (.Ok mask,t))
    (check : maps.signal_is_blocked mask sig = ok b) :
    quiesce.blocked o s tid sig = ok (.Ok b,t) := by
  simp! [quiesce.blocked,fmt,buf,slice,field,read,check,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

end inline_hook_core.QuiesceOps
