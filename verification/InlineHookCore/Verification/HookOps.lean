import InlineHookCore.Verification.Retention
import InlineHookCore.Verification.OsOps

namespace inline_hook_core.HookOps
open inline_hook_core CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow OsOps
set_option maxHeartbeats 2000000

variable {S O L : Type} (o : ops.HookOs S O L)

theorem error_codes (e : inline_hook_core.Error) :
    inline_hook_core.I32.Insts.CoreConvertFromError.from e = ok (match e with
      | .Invalid => (-22)#i32
      | .Duplicate => (-17)#i32
      | .Unsupported => (-95)#i32
      | .Range => (-34)#i32
      | .Capacity => (-28)#i32
      | .Validation => (-74)#i32) := by
  cases e <;> rfl

theorem callbacks_data (cfg : ops.HookConfig) (a b c : S) (user : O) :
    ops.HookConfig.callbacks cfg a b c user = ok
      ⟨if cfg.entry then some a else none, if cfg.leave then some b else none,
        if cfg.replace then some c else none, user, cfg.flags⟩ := by
  rcases cfg with ⟨(_|_),(_|_),(_|_),flags⟩ <;> simp! [ops.HookConfig.callbacks]

theorem emission_data (site : ops.SiteData S O L) (addr entry : U64) (machine : U16) :
    ops.SiteData.emission site addr entry machine =
      ok ⟨site.code,addr,site.target,entry,machine,site.got.1 != 0#usize,site.plan⟩ := rfl

theorem frame_window_data (target start stop lo hi a b : Usize) (plan : lifecycle.Plan)
    (auto : plan.stack_frame = false) (left : start ≤ target) (right : target < stop)
    (lower : core.num.Usize.saturating_sub target 65536#usize = ok a)
    (upper : core.num.Usize.saturating_add target 65536#usize = ok b)
    (low : layout.larger a start = ok lo) (high : layout.smaller b stop = ok hi)
    (valid : lo ≠ 0#usize) (size : lo < hi) :
    ops.frame_window target (start,stop) plan 0#usize = ok (some (lo,hi)) := by
  simp! only [ops.frame_window,auto,bne_self_eq_false,Bool.false_eq_true,ite_false,
    ite_eq_right (not_lt.mpr left),ite_eq_right (not_le.mpr right),lower,upper,low,high,
    ite_eq_right valid,ite_eq_right (not_le.mpr size),bind_ok]

theorem prepare_data (target code page original : Usize) (slot : Usize × Bool)
    (ret : Usize × Usize) (index : U16) (plan : lifecycle.Plan)
    (enabled active : S) (opts : O) (leave : L)
    (entry : code + plan.continuation = ok original) :
    ops.prepare_ops (target,code,page) slot ret index plan (enabled,active) (opts,leave) =
      ok ⟨enabled,active,target,code,page,original,slot,ret,(false,false),plan,opts,leave,index,none⟩ := by
  simp! only [ops.prepare_ops,entry,bind_ok]

-- The index passed to prepare fits unchanged in a pending return frame.
theorem site_index (index : Usize) (bound : index.val < registry.CAPACITY.val) :
    (UScalar.cast .U16 index).val = index.val := by
  unfold registry.CAPACITY at bound
  scalar_tac

theorem attach_inline (s a b c d e t : S) (opts : O)
    (target index site id : Usize) (plan : lifecycle.Plan) (state : lifecycle.State)
    (prep : o.prepare s (target,0#usize) (UScalar.cast .U16 index) plan opts = ok (.Ok site,a))
    (mark : o.dirty a = ok b)
    (reserve : o.reserve b site target 0#usize = ok (.Ok id,c))
    (pin : o.set_return c index site = ok d)
    (publish : o.change d site false = ok (.Ok 0#i32,e))
    (decision : lifecycle.published true true = ok (some state))
    (enable : o.enable e site state = ok t) :
    ops.attach_ops o s opts target 0#usize index plan = ok (.Ok (id,0#i32),t) := by
  simp! only [ops.attach_ops,prep,lift,bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,mark,reserve,pin,bne_self_eq_false,
    Bool.false_eq_true,ite_false,publish,core.result.Result.is_ok,decision,enable,
    core.result.Result.unwrap_or]
  conv => lhs; arg 1; arg 1; change (ok true : RustM Bool)
  simp! only [bind_ok,decision,enable]

theorem attach_reserve_fail (s a b c t : S) (opts : O)
    (target got index site : Usize) (plan : lifecycle.Plan) (err : I32)
    (prep : o.prepare s (target,got) (UScalar.cast .U16 index) plan opts = ok (.Ok site,a))
    (mark : o.dirty a = ok b)
    (reserve : o.reserve b site target got = ok (.Err err,c))
    (free : o.release c site = ok t) :
    ops.attach_ops o s opts target got index plan = ok (.Err err,t) := by
  simp! only [ops.attach_ops,prep,lift,bind_ok,mark,reserve,free,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

-- The slot path enables before the attempted exchange. Either path takes the
-- generation back and clears the return slot before releasing the same site.
theorem attach_rollback (s a b c d enabled e f g t : S) (opts : O)
    (target got index site id : Usize) (plan : lifecycle.Plan) (err : I32)
    (prep : o.prepare s (target,got) (UScalar.cast .U16 index) plan opts = ok (.Ok site,a))
    (mark : o.dirty a = ok b)
    (reserve : o.reserve b site target got = ok (.Ok id,c))
    (pin : o.set_return c index site = ok d)
    (arm : (if got != 0#usize then o.enable d site .Enabled else ok d) = ok enabled)
    (change : o.change enabled site false = ok (.Err err,e))
    (take : o.take e id = ok (.Ok site,f))
    (clear : o.set_return f index 0#usize = ok g)
    (free : o.release g site = ok t) :
    ops.attach_ops o s opts target got index plan = ok (.Err err,t) := by
  simp! only [ops.attach_ops,prep,lift,bind_ok,mark,reserve,pin,arm,change,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.is_ok,lifecycle.published,Bool.false_eq_true,ite_false,
    take,clear,free,core.result.Result.err,core.option.Option.unwrap_or]

theorem toggle_data (s t : S) (id site i st active : Usize)
    (ev : Option lifecycle.Event) (next : lifecycle.State)
    (step : lifecycle.toggle st ev active = ok (.Ok next))
    (keep : lifecycle.State.Insts.CoreCmpPartialEqState.eq next .Reclaimed = ok false)
    (write : o.enable s site next = ok t) :
    ops.toggle_ops o s id site i (st,active) ev = ok (.Ok 0#i32,t) := by
  simp! only [ops.toggle_ops,step,bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,keep,Bool.false_eq_true,ite_false,write]

theorem reclaim_data (s a b c d e t : S) (id site i st active old : Usize)
    (ev : Option lifecycle.Event)
    (step : lifecycle.toggle st ev active = ok (.Ok .Reclaimed))
    (mark : o.dirty s = ok a) (change : o.change a site true = ok (.Ok 0#i32,b))
    (remove : o.take b id = ok (.Ok old,c))
    (write : o.enable c site .Reclaimed = ok d) (clear : o.set_return d i 0#usize = ok e)
    (free : o.release e old = ok t) :
    ops.toggle_ops o s id site i (st,active) ev = ok (.Ok 0#i32,t) := by
  have checked : ops.checked 0#i32 = ok (.Ok ()) := by simp [ops.checked]
  have eq : lifecycle.State.Insts.CoreCmpPartialEqState.eq .Reclaimed .Reclaimed = ok true := rfl
  simp! only [ops.toggle_ops,step,bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,eq,ite_true,mark,change,checked,remove,write,clear,free]

theorem leave_data (s t : S) (cb : L) (result : core.result.Result Unit I32)
    (check : o.check_leave s cb = ok (result,t)) :
    ops.check_leave o s cb = ok ((match result with
      | .Ok _ => .Ok cb
      | .Err e => .Err e),t) := by
  cases result <;> simp! [ops.check_leave,check,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem set_leave_data (s t : S) (site : Usize) (cb : L) (result : core.result.Result Unit I32)
    (check : o.check_leave s cb = ok (result,t)) :
    ops.set_leave_ops o s site cb = match result with
      | .Ok _ => do
        let published ← o.set_leave t site cb
        ok (.Ok 0#i32, published)
      | .Err e => ok (.Err e, t) := by
  cases result <;> simp! [ops.set_leave_ops, leave_data o s t cb _ check,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem protection_data (os : os_ops.Protect S) (s : S) (x n flags lo hi page : Usize)
    (prot : abi.VerifiedProtect) (valid : abi.VerifiedProtect.new x n flags lo hi page = ok (some prot)) :
    ops.protection (lo,hi) x n flags page = ok (.Ok (x,n,flags,lo,hi,page)) ∧
    os_ops.linux_protect_ops os s (x,n,flags,lo,hi,page) = os.apply s prot false := by
  constructor
  · simp! only [ops.protection,validate_data,valid,bind_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  exact linux_data _ _ _ _ valid

theorem replace_data (slot : ops.SlotOs S) (s a b c t : S) (lo hi x page old src dst : Usize)
    (retry won : Bool) (code : I32) (result : core.result.Result I32 I32)
    (rw : ops.protection (lo,hi) x 8#usize abi.RW page = ok (.Ok (x,8#usize,abi.RW,lo,hi,page)))
    (ro : ops.protection (lo,hi) x 8#usize abi.READ page = ok (.Ok (x,8#usize,abi.READ,lo,hi,page)))
    (load : slot.load s = ok (old,a)) (act : got.slot_action old src dst retry = ok .Exchange)
    (enable : slot.protect a (x,8#usize,abi.RW,lo,hi,page) = ok (0#i32,b))
    (cas : slot.exchange b src dst = ok (won,c))
    (restore : slot.protect c (x,8#usize,abi.READ,lo,hi,page) = ok (code,t))
    (report : got.exchange_result won code = ok result) :
    ops.replace_ops slot s (lo,hi) x page (src,dst) true retry = ok (result,t) := by
  have checked : ops.checked 0#i32 = ok (.Ok ()) := by simp [ops.checked]
  simp! only [ops.replace_ops,rw,ro,bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,load,act,ite_true,enable,checked,cas,restore,report]

-- A mask error stops publication. After a returning commit, carry the
-- restore state out even when the commit's own error has priority.
def publishText (os : ops.TextOs S) (s : S) (bytes : Slice U8)
    (word : Option U64) (masked : Bool) : RustM (core.result.Result I32 I32 × S) :=
  if masked then do
    let (result,u) ← os.mask s
    match result with
    | .Err e => ok (.Err e,u)
    | .Ok old =>
      let (rc,v) ← os.commit_text u bytes word true
      let (restored,w) ← os.restore_mask v old
      let result := match rc, restored with
        | .Ok code, .Err err => .Ok (if code = 0#i32 then err else code)
        | _, _ => rc
      ok (result,w)
  else os.commit_text s bytes word false

private theorem bind_ext {A B : Type} {m : RustM A} {f g : A → RustM B}
    (step : ∀ v, f v = g v) : (m >>= f) = (m >>= g) := by
  rw [funext step]

theorem patch_data (os : ops.TextOs S) (s t : S) (lo hi len : Usize)
    (p : patch.Patch) (site : ops.SiteData S O L) (restore arm masked : Bool)
    (buf : Array U8 32#usize) (data bytes : Slice U8) (cur word : U64)
    (valid : ops.protection (lo,hi) p.at p.len abi.RW site.page = ok (.Ok (p.at,p.len,abi.RW,lo,hi,site.page)))
    (pub : patch.publication p site.plan restore arm = ok (len,true,masked))
    (repl : patch.replacement p restore arm = ok buf) (view : core.array.Array.as_slice buf = ok data)
    (take : core.slice.Slice.get (upto U8) data ⟨len⟩ = ok (some bytes))
    (load : os.load_word s = ok (cur,t))
    (merge : patch.qword p cur restore = ok (.Ok word)) :
    ops.patch_text_ops os s (lo,hi) p site restore arm =
      publishText os t bytes (some word) masked := by
  simp! only [ops.patch_text_ops,valid,bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,pub,repl,view,take,
    core.option.Option.ok_or,ite_true,lift,load,merge,core.result.Result.map_err]
  unfold publishText
  cases masked
  · rfl
  simp only [ite_true]
  congr 1
  funext ⟨res,u⟩
  cases res <;> simp! [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]
  apply bind_ext
  rintro ⟨rc,v⟩
  apply bind_ext
  rintro ⟨restored,w⟩
  cases rc <;> cases restored <;> try rfl
  dsimp! only
  split <;> simp_all [show (0#32#iscalar : I32).val = 0 from rfl]

theorem patch_non_atomic_data (os : ops.TextOs S) (s : S) (lo hi len : Usize)
    (p : patch.Patch) (site : ops.SiteData S O L) (restore arm masked : Bool)
    (buf : Array U8 32#usize) (data bytes : Slice U8)
    (valid : ops.protection (lo,hi) p.at p.len abi.RW site.page = ok (.Ok (p.at,p.len,abi.RW,lo,hi,site.page)))
    (pub : patch.publication p site.plan restore arm = ok (len,false,masked))
    (repl : patch.replacement p restore arm = ok buf) (view : core.array.Array.as_slice buf = ok data)
    (take : core.slice.Slice.get (upto U8) data ⟨len⟩ = ok (some bytes)) :
    ops.patch_text_ops os s (lo,hi) p site restore arm =
      publishText os s bytes none masked := by
  simp! only [ops.patch_text_ops,valid,bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,pub,repl,view,take,
    core.option.Option.ok_or,Bool.false_eq_true,ite_false]
  unfold publishText
  cases masked
  · rfl
  simp only [ite_true]
  congr 1
  funext ⟨res,u⟩
  cases res <;> simp! [core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]
  apply bind_ext
  rintro ⟨rc,v⟩
  apply bind_ext
  rintro ⟨restored,w⟩
  cases rc <;> cases restored <;> try rfl
  dsimp! only
  split <;> simp_all [show (0#32#iscalar : I32).val = 0 from rfl]

open return_stack

theorem reserve_data (f f' : Frames) (d n sp pc carrier bias : Usize) (i : U16)
    (step : reserve_step d = ok (some n))
    (save : Frames.save f d i sp pc carrier bias = ok (true,f')) :
    ops.reserve_leave_ops f d i sp pc (carrier,bias) = ok (some n,f') := by
  simp! only [ops.reserve_leave_ops,step,core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,save,bind_ok]

theorem pop_data (f : Frames) (d sp saved : Usize) (mode ret : Option Bool)
    (tls stack returning owns resume : Bool) (frame : Record)
    (select : pop_mode mode ret tls = ok stack) (test : core.option.Option.is_some ret = ok returning)
    (owner : owns_frame stack returning saved sp tls = ok owns)
    (top : Frames.top f d sp returning owns = ok (some (frame,resume))) :
    ops.pop_ops f d sp saved tls mode ret = ok (some (frame,resume,stack)) := by
  simp! only [ops.pop_ops,select,test,owner,top,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]

theorem resolve_start (os : ops.ReturnOs S) (s : S) (f : Frames) (pc sp cur lim : Usize) :
    ops.resolve_return_pc_ops os s f pc sp cur lim =
      ops.resolve_return_pc_ops_loop os s f pc sp cur lim (if cur < lim then cur else lim) none := by
  unfold ops.resolve_return_pc_ops
  split <;> rw [bind_ok]

theorem resolve_hit (os : ops.ReturnOs S) (s t : S) (f : Frames) (pc sp lim pos cur prev signed next : Usize)
    (hit : Option Usize) (frame : Record) (ret : Usize × Usize)
    (live : pc ≠ 0#usize) (more : 0#usize < cur) (dec : cur - 1#usize = ok prev)
    (peek : Frames.peek f prev lim sp hit = ok (.Frame frame))
    (link : os.link s frame.site frame.sp = ok (some (ret,signed),t))
    (matchPC : resolve pc frame.pc ret signed = ok (some next)) :
    ops.resolve_return_pc_ops_loop.body os f sp lim s pc pos cur hit =
      ok (.cont (t,next,prev,prev,some frame.sp)) := by
  simp! only [ops.resolve_return_pc_ops_loop.body,bne_iff_ne,ite_eq_left live,more,ite_true,dec,bind_ok,peek,link,matchPC]

theorem override_data (ctx : abi.Context) (v : U64) :
    ops.Context.set_override ctx v = ok {ctx with override_value := v, overridden := 1#u64} := rfl

-- A retry after a successful exchange must only restore read permissions.
-- The mismatch branch cannot invoke either protection or exchange.
theorem slot_no_exchange (slot : ops.SlotOs S) (s a t : S)
    (bounds : Usize × Usize) (x page old src dst : Usize)
    (retry : Bool) (rw ro : Request) (code : I32)
    (write : ops.protection bounds x 8#usize abi.RW page = ok (.Ok rw))
    (read : ops.protection bounds x 8#usize abi.READ page = ok (.Ok ro))
    (load : slot.load s = ok (old,a)) :
    (got.slot_action old src dst retry = ok .Reject →
      ops.replace_ops slot s bounds x page (src,dst) true retry = ok (.Err abi.EEXIST,a)) ∧
    (got.slot_action old src dst retry = ok .RestoreOnly → slot.protect a ro = ok (code,t) →
      ops.replace_ops slot s bounds x page (src,dst) true retry = ok (.Ok code,t)) := by
  constructor
  · intro reject
    simp! only [ops.replace_ops,write,read,bind_ok,load,reject,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]
  · intro retryOnly restore
    simp! only [ops.replace_ops,write,read,bind_ok,load,retryOnly,ite_true,restore,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch]

-- Connect a successful frame save to both consumers. A matching raw stub
-- resolves to the original PC even when the stored link wraps under bias.
theorem frame_round_trip (os : ops.ReturnOs S) (s t : S) (f g : Frames)
    (d n sp pc carrier bias raw signed : Usize) (site : U16)
    (push : reserve_step d = ok (some n))
    (save : f.save d site sp pc carrier bias = ok (true,g))
    (link : os.link s site sp = ok (some ((raw,bias),signed),t))
    (live : raw ≠ 0#usize) :
    ops.reserve_leave_ops f d site sp pc (carrier,bias) = ok (some n,g) ∧
    ops.resolve_return_pc_ops_loop.body os g sp n s raw n n none =
      ok (.cont (t,pc,d,d,some sp)) ∧
    ∃ stored, ops.pop_ops g n sp sp true (some false) (some false) =
        ok (some (⟨site,sp,stored,carrier⟩,true,false)) ∧
      core.num.Usize.wrapping_add stored bias = ok pc := by
  refine ⟨reserve_data _ _ _ _ _ _ _ _ _ push save, ?_, ?_⟩
  · obtain ⟨_,_,_,_,stored,peek,addr⟩ :=
      Retention.reserve_then_peek f g d n sp site sp pc carrier bias push save le_rfl
    obtain ⟨_,size,step⟩ := Retention.drain _ _ push
    have more : 0#usize < n := by scalar_tac
    have dec : n - 1#usize = ok d := by
      unfold release_step at step
      split at step
      · simp at step
      split at step
      · simp at step
      obtain ⟨v,h,step⟩ := unbind step
      simp at step
      exact step ▸ h
    apply resolve_hit os s t g raw sp n n n d signed pc none ⟨site,sp,stored,carrier⟩
      (raw,bias) live more dec peek link
    simp! [resolve,addr]
  · obtain ⟨stored,top,addr⟩ := Retention.saved_return f g d n site sp pc carrier bias sp push save
    refine ⟨stored, ?_, addr⟩
    exact pop_data g n sp sp (some false) (some false) true false true true true _
      ((Retention.pop_mode_spec _ _ _).1 _ rfl) rfl rfl top


-- The adapter maps None to the override stub. On a stack-frame entry
-- the original PC goes in scratch space and the dispatcher enters a stub.
def destination (flag : U64) (original override enter : Usize) (stack : Bool) :
    RustM Usize := do
  let pc ← abi.original flag original
  match pc with
  | none => ok override
  | some target => ok (if stack then enter else target)

theorem destination_spec (flag : U64) (original override enter : Usize) (stack : Bool) :
    destination flag original override enter stack =
      ok (if flag = 0#u64 then if stack then enter else original else override) := by
  unfold destination
  rw [original_spec]
  split <;> rw [bind_ok]

-- Matching SP gives ownership in stack mode. TLS mode instead needs
-- the carrier comparison to succeed. Either returns the previous carrier.
theorem return_transfer (f g : Frames) (d n sp pc carrier bias : Usize) (site : U16)
    (push : reserve_step d = ok (some n)) (save : f.save d site sp pc carrier bias = ok (true,g)) :
    ops.reserve_leave_ops f d site sp pc (carrier,bias) = ok (some n,g) ∧
    ∃ stored, (∀ stack tls, (stack = true ∨ tls = true) →
      ops.pop_ops g n sp sp tls (some stack) (some stack) =
        ok (some (⟨site,sp,stored,carrier⟩,true,stack))) ∧
      pop_destination stored (some bias) 0#usize = ok pc := by
  obtain ⟨stored,top,addr⟩ := Retention.saved_return f g d n site sp pc carrier bias sp push save
  refine ⟨reserve_data _ _ _ _ _ _ _ _ _ push save,stored,?_,
    ((Retention.pop_destination_spec _ _ _).1 bias rfl).trans addr⟩
  intro stack tls owns
  apply pop_data g n sp sp (some stack) (some stack) tls stack true true true _
    ((Retention.pop_mode_spec _ _ _).1 _ rfl) rfl _ top
  cases stack
  · cases tls
    · simp at owns
    · rfl
  · exact (Retention.owns_frame_spec sp sp tls).2.2.1

section
variable (perms : core.ops.function.FnOnce S (Usize × Usize) (core.result.Result Usize I32))
  (s : S) (x : Usize)

open core.result.Result.Insts

theorem slot_admission :
    (got.valid_slot x = ok false → ops.pointer_perms perms x s = ok (.Err abi.EINVAL)) ∧
    (got.valid_slot x = ok true →
      (∀ e, perms.call_once s (x,8#usize) = ok (.Err e) →
        ops.pointer_perms perms x s = ok (.Err e)) ∧
      (∀ mask, perms.call_once s (x,8#usize) = ok (.Ok mask) →
        (mask.val ≠ 1 → mask.val ≠ 3 →
          abi.slot_write mask = ok (.Err .Unsupported) ∧
          ops.pointer_perms perms x s = ok (.Err abi.EOPNOTSUPP)) ∧
        (∀ ro, abi.slot_write mask = ok (.Ok ro) → ops.pointer_perms perms x s = ok (.Ok ro)))) := by
  constructor
  · intro bad
    simp! [ops.pointer_perms,bad]
  intro valid
  simp! only [ops.pointer_perms,valid,ite_true,bind_ok]
  constructor
  · intro e query
    simp! [query,CoreOpsTry_traitTryTResultInfallibleE.branch,
      CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
  intro mask query
  rw [query]
  simp! only [bind_ok,CoreOpsTry_traitTryTResultInfallibleE.branch]
  constructor
  · intro notRead notReadWrite
    have reject : abi.slot_write mask = ok (.Err .Unsupported) := by
      unfold abi.slot_write
      split <;> simp_all
    refine ⟨reject,?_⟩
    simp! [reject,core.result.Result.map_err,abi.EOPNOTSUPP,
      ops.pointer_perms.closure.Insts.CoreOpsFunctionFnOnceTupleErrorI32.call_once]
    rfl
  · intro ro accept
    simp! [accept,core.result.Result.map_err]

-- Neither the permissions query nor the slot load needs to return to
-- reject an invalid slot.
theorem invalid_slot (load : core.ops.function.FnOnce O Unit Usize) (t : O)
    (flags : U64) (arm : Bool) (bad : got.valid_slot x = ok false) :
    ops.target_ops perms load x true flags arm s t = ok (.Err abi.EINVAL) := by
  simp! [ops.target_ops,(slot_admission perms s x).1 bad,
    CoreOpsTry_traitTryTResultInfallibleE.branch,
    CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

-- No assumption about load on denial, or about plan for a null target.
theorem target_selection (load : core.ops.function.FnOnce O Unit Usize) (t : O)
    (flags : U64) (arm : Bool) :
    let target := fun indirect => ops.target_ops perms load x indirect flags arm s t
    (∀ e, ops.pointer_perms perms x s = ok (.Err e) → target true = ok (.Err e)) ∧
    (∀ indirect pc, (if indirect then
        (∃ ro, ops.pointer_perms perms x s = ok (.Ok ro)) ∧ load.call_once t () = ok pc
      else pc = x) →
      (pc = 0#usize → target indirect = ok (.Err abi.EINVAL)) ∧
      (pc ≠ 0#usize →
        (∀ e rc, lifecycle.plan pc flags indirect arm = ok (.Err e) →
          inline_hook_core.I32.Insts.CoreConvertFromError.from e = ok rc →
          target indirect = ok (.Err rc)) ∧
        (∀ plan, lifecycle.plan pc flags indirect arm = ok (.Ok plan) →
          target indirect = ok (.Ok (pc,if indirect then x else 0#usize,plan))))) := by
  dsimp only
  constructor
  · intro e denied
    simp! only [ops.target_ops,ite_true,denied,bind_ok]
    simp! [CoreOpsTry_traitTryTResultInfallibleE.branch,
      CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
  intro indirect pc selected
  cases indirect <;> simp only [Bool.false_eq_true,ite_false,ite_true] at selected ⊢
  case' false =>
    subst pc
    simp! only [ops.target_ops,Bool.false_eq_true,ite_false]
  case' true =>
    obtain ⟨⟨ro,valid⟩,read⟩ := selected
    simp! only [ops.target_ops,valid,read,ite_true,bind_ok,
      CoreOpsTry_traitTryTResultInfallibleE.branch]
  all_goals
    constructor
    · intro zero
      simp [zero]
    intro live
    rw [ite_eq_left (bne_iff_ne.mpr live)]
    constructor
    · intro e rc failure code
      simp! [failure,CoreOpsTry_traitTryTResultInfallibleE.branch,
        CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,code]
    · intro plan success
      simp! [success,CoreOpsTry_traitTryTResultInfallibleE.branch]

-- Specify the remaining queries in order. Each error branch is independent
-- of every subsequent operation, including a nonreturning size query.
theorem preflight_data (size : core.ops.function.FnOnce O Unit (core.result.Result Usize I32))
    (t : O) (bounds : Usize × Usize) (slot : Usize) :
    let run := ops.preflight_ops perms size (x,slot) bounds s t
    (slot ≠ 0#usize → ∀ e, ops.pointer_perms perms slot s = ok (.Err e) → run = ok (.Err e)) ∧
    (∀ ro, (if slot = 0#usize then ro = false else ops.pointer_perms perms slot s = ok (.Ok ro)) →
      (∀ e, size.call_once t () = ok (.Err e) → run = ok (.Err e)) ∧
      (∀ raw, size.call_once t () = ok (.Ok raw) →
        (∀ e, os_ops.page_size raw = ok (.Err e) → run = ok (.Err e)) ∧
        (∀ page, os_ops.page_size raw = ok (.Ok page) →
          if slot = 0#usize then
            (∀ e, ops.protection bounds x 1#usize abi.RW page = ok (.Err e) → run = ok (.Err e)) ∧
            (∀ req, ops.protection bounds x 1#usize abi.RW page = ok (.Ok req) → run = ok (.Ok (ro,page)))
          else run = ok (.Ok (ro,page))))) := by
  dsimp only
  constructor
  · intro nz e denied
    simp! only [ops.preflight_ops,ite_eq_left (bne_iff_ne.mpr nz),denied,bind_ok]
    simp! [CoreOpsTry_traitTryTResultInfallibleE.branch,
      CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
  intro ro admitted
  by_cases zero : slot = 0#usize
  case' pos =>
    subst slot
    simp at admitted
    subst ro
    simp! only [ops.preflight_ops,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true]
  case' neg =>
    rw [ite_eq_right zero] at admitted
    simp! only [ops.preflight_ops,ite_eq_left (bne_iff_ne.mpr zero),ite_eq_right zero,admitted,bind_ok,
      CoreOpsTry_traitTryTResultInfallibleE.branch]
  all_goals
    constructor
    · intro e failure
      simp! [failure,CoreOpsTry_traitTryTResultInfallibleE.branch,
        CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
    intro raw query
    rw [query]
    simp! only [bind_ok,CoreOpsTry_traitTryTResultInfallibleE.branch]
    constructor
    · intro e invalid
      simp! [invalid,CoreOpsTry_traitTryTResultInfallibleE.branch,
        CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
    intro page valid
    simp! only [valid,bind_ok,CoreOpsTry_traitTryTResultInfallibleE.branch]
  constructor <;> intro result protect <;>
    simp! [protect,CoreOpsTry_traitTryTResultInfallibleE.branch,
      CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,core.convert.From.Blanket.from]
end

theorem authentication (dest : Option Usize) (stack site : Usize) (ret : Bool)
    (h : abi.is_return site = ok ret) :
    ops.needs_auth dest stack site =
      ok (!ret && (dest.isNone || stack != 0#usize)) := by
  cases dest <;> cases ret <;> simp! [ops.needs_auth,h,core.option.Option.is_none]

-- An override must not depend on the callback query returning.
theorem routing (leave : core.ops.function.FnOnce S Unit Bool) (s : S) (flag : U64) (pc : Usize) :
    ops.route_decision leave flag pc s =
      if flag = 0#u64 then (do let enabled ← leave.call_once s (); ok (some pc,enabled))
      else ok (none,false) := by
  by_cases override : flag = 0#u64 <;>
    simp! [ops.route_decision,original_spec,override,core.option.Option.is_some]

open Sync
section
variable (ibt : core.ops.function.FnMut S Unit Bool) (s : S) (page : patch.Page)
  (bytes source : Slice U8) (linux : Bool)

abbrev synthesisBody (ibt : core.ops.function.FnMut S Unit Bool) (source : Slice U8) (linux : Bool) :=
  fun (r,p,b,t) => ops.synthesize_ops_loop.body ibt source linux r p b t

theorem synthesis_bound :
    Counted (synthesisBody ibt source linux)
      (page,bytes,s) 3#usize (ops.synthesize_ops ibt page bytes source linux s) := by
  apply counted
  rintro r ⟨p,b,t⟩ y h
  rcases advance_cases r with ⟨j,lt,eq,hn⟩ | ⟨_,hn⟩ <;> unfold advance at hn <;>
    simp! only [synthesisBody,ops.synthesize_ops_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,hn,bind_ok] at h
  · have dec : remaining ⟨j,r.end⟩ < remaining r := by unfold remaining; dsimp; omega
    obtain ⟨⟨result,out⟩,_,h⟩ := unbind h
    cases result with
    | Ok => simp! at h
    | Err e =>
      cases e <;> simp! [ops.synthesize_ops.closure.Insts.CoreOpsFunctionFnOnceTupleErrorI32.call_once] at h
      obtain ⟨retry,_,h⟩ := unbind h
      cases retry <;> simp! at h
      · subst y; exact dec
      · obtain ⟨landing,_,h⟩ := unbind h
        cases landing <;> simp! at h
        obtain ⟨⟨enabled,_⟩,_,h⟩ := unbind h
        cases enabled <;> simp! at h
        subst y; exact dec
  · simp at h

-- Follow actual continuations from the initial three-attempt iterator.
-- This transports every terminal equation back to the original call.
theorem synthesis_suffix (r : Iter) (p : patch.Page) (b : Slice U8) (t : S)
    (reach : Reaches (synthesisBody ibt source linux) (first 3#usize,page,bytes,s) (r,p,b,t)) :
    ops.synthesize_ops ibt page bytes source linux s =
      ops.synthesize_ops_loop ibt r p b source linux t := by
  let body := synthesisBody ibt source linux
  suffices ∀ x, Reaches body (first 3#usize,page,bytes,s) x →
      loop body (first 3#usize,page,bytes,s) = loop body x from this _ reach
  intro x path
  induction path with
  | begin => rfl
  | next _ step ih =>
    rw [ih,loop,step,bind_ok]

-- A hard error at any reachable attempt preserves that attempt's plan,
-- error code and encoder output, without requiring an IBT response.
theorem synthesis_error (r j : Iter) (p : patch.Page) (b : Slice U8) (t : S)
    (reach : Reaches (synthesisBody ibt source linux) (first 3#usize,page,bytes,s) (r,p,b,t))
    (next : advance r = ok (some r.start,j))
    (e : inline_hook_core.Error) (rc : I32) (out : Slice U8)
    (failure : patch.synthesize p b source = ok (.Err e,out))
    (hard : e ≠ .Unsupported) (code : inline_hook_core.I32.Insts.CoreConvertFromError.from e = ok rc) :
    ops.synthesize_ops ibt page bytes source linux s = ok (.Err rc,p,out) := by
  unfold advance at next
  rw [synthesis_suffix ibt s page bytes source linux r p b t reach,ops.synthesize_ops_loop,loop]
  simp! only [ops.synthesize_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    next,bind_ok,failure]
  rw [error_codes] at code
  cases e <;> simp at code hard <;> subst rc <;>
    simp! [ops.synthesize_ops.closure.Insts.CoreOpsFunctionFnOnceTupleErrorI32.call_once] <;> rfl

-- The exhausted iterator rejects without another encoder or IBT call.
theorem synthesis_exhausted :
    ops.synthesize_ops_loop ibt ⟨3#usize,3#usize⟩ page bytes source linux s =
      ok (.Err abi.EOPNOTSUPP,page,bytes) := by
  rcases advance_cases (⟨3#usize,3#usize⟩ : Iter) with ⟨_,lt,_⟩ | ⟨_,stop⟩
  · exact False.elim (Nat.lt_irrefl _ lt)
  unfold advance at stop
  rw [ops.synthesize_ops_loop,loop]
  simp! only [ops.synthesize_ops_loop.body,
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,stop,bind_ok]

theorem synthesis_step (r j : Iter) (out : Slice U8) (next : advance r = ok (some r.start,j)) :
    let step := ops.synthesize_ops_loop.body ibt source linux r page bytes s
    (∀ result, patch.synthesize page bytes source = ok (.Ok result,out) →
      step = ok (.done (.Ok result,page,out))) ∧
    (patch.synthesize page bytes source = ok (.Err .Unsupported,out) →
      (lifecycle.retry page.plan page.machine page.got linux = ok .Stop →
        step = ok (.done (.Err abi.EOPNOTSUPP,page,out))) ∧
      (lifecycle.retry page.plan page.machine page.got linux = ok .Quiesce →
        step = ok (.cont (j,{page with plan := {page.plan with quiescent_live := true}},out,s))) ∧
      (lifecycle.retry page.plan page.machine page.got linux = ok .CheckLanding →
        (patch.has_endbr64 source = ok false → step = ok (.done (.Err abi.EOPNOTSUPP,page,out))) ∧
        (∀ enabled t, patch.has_endbr64 source = ok true → ibt.call_mut s () = ok (enabled,t) →
          step = if enabled then ok (.done (.Err abi.EOPNOTSUPP,page,out)) else
            ok (.cont (j,{page with plan := {page.plan with overwrite_landing := true}},out,t))))) := by
  unfold advance at next
  simp! only [ops.synthesize_ops_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,bind_ok]
  constructor
  · intro result success
    simp! [success,core.result.Result.map_err]
  · intro unsupported
    refine ⟨?_,?_,?_⟩
    · intro stop
      simp! [unsupported,stop]
    · intro quiet
      simp! [unsupported,quiet]
    · intro check
      constructor
      · intro absent
        simp! [unsupported,check,absent]
      · intro enabled t landing query
        cases enabled <;> simp! [unsupported,check,landing,query]
end

section
variable (os : ops.PopOs S) (s : S) (frames : Frames) (base : Usize) (ctx : abi.Context)
  (carrier : U64) (depth : Usize) (ret : Option Bool)

abbrev drainBody (os : ops.PopOs S) (frames : Frames) (base : Usize) (carrier : U64)
    (ret : Option Bool) (sp : Usize) :=
  fun (d,t,c) => ops.drain_ops_loop.body os frames base carrier ret sp d t c

-- Only pruning can repeat. A returning iteration always consumes one
-- frame on this edge, independently of callback state and carrier values.
theorem drain_bound :
    let body := drainBody os frames base carrier ret (UScalar.cast .Usize ctx.sp)
    (∀ x, Reaches body (depth,s,ctx) x → Total (body x)) →
      Bounded body (depth,s,ctx) depth.val (ops.drain_ops os s frames base ctx carrier depth ret) := by
  intro body total
  rw [ops.drain_ops,lift,bind_ok,ops.drain_ops_loop]
  refine bounded_reachable body (fun x => x.1.val) ?_ _ total _ .begin
  rintro ⟨d,t,c⟩ y h
  unfold body at h
  unfold drainBody ops.drain_ops_loop.body at h
  obtain ⟨top,_,h⟩ := unbind h
  cases top with
  | none => simp at h
  | some p =>
    rcases p with ⟨idx,saved⟩
    dsimp! only at h
    obtain ⟨prev,dec,h⟩ := unbind h
    have smaller := value Usize.sub_spec dec
    repeat' first
      | solve | simp at h
      | solve | simp at h; subst y; dsimp; scalar_tac
      | obtain ⟨_,_,h⟩ := unbind h
      | dsimp! only at h
      | split at h

theorem drain_empty (empty : Frames.peek_top frames depth = ok none) :
    ops.drain_ops os s frames base ctx carrier depth ret = ok (none,s,ctx,carrier,depth) := by
  rw [ops.drain_ops,lift,bind_ok,ops.drain_ops_loop,loop]
  simp! [ops.drain_ops_loop.body,empty]

theorem drain_step (prev saved addr fallback : Usize) (idx : U16) (t : S)
    (mode : Option Bool) (offset : Option Usize) (frame : Record) (stack : Bool)
    (peek : Frames.peek_top frames depth = ok (some (idx,saved))) (dec : depth - 1#usize = ok prev)
    (address : carrier_address base prev = ok addr)
    (pending : os.pending s idx = ok (t,mode,offset,fallback)) :
    let step := ops.drain_ops_loop.body os frames base carrier ret (UScalar.cast .Usize ctx.sp) depth s ctx
    let pop := ops.pop_ops frames depth (UScalar.cast .Usize ctx.sp) saved
      (decide (addr = UScalar.cast .Usize carrier)) mode ret
    (pop = ok none → step = ok (.done (none,s,ctx,carrier,depth))) ∧
    (∀ u c, pop = ok (some (frame,false,stack)) → os.finish t ctx none = ok (u,c) →
      step = ok (.cont (prev,u,c))) ∧
    (∀ bias dest u c, pop = ok (some (frame,true,stack)) →
      (if stack then ok 0#usize else return_stack.bias fallback) = ok bias →
      pop_destination frame.pc offset bias = ok dest →
      os.finish t {ctx with sp := UScalar.cast .U64 frame.sp} (some dest) = ok (u,c) →
      step = ok (.done (some dest,u,c,if stack then carrier else UScalar.cast .U64 frame.carrier,depth))) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro keep
    simp! [ops.drain_ops_loop.body,peek,dec,address,lift,pending,keep,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  · intro u c prune finish
    simp! [ops.drain_ops_loop.body,peek,dec,address,lift,pending,prune,finish,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  · intro bias dest u c resume offsetEq destination finish
    simp! only [ops.drain_ops_loop.body,peek,dec,address,lift,pending,resume,bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
    cases stack <;> simp! only [Bool.false_eq_true,ite_false,ite_true] at offsetEq ⊢
    · simp! [offsetEq,destination,finish]
    · simp at offsetEq
      subst bias
      simp! [destination,finish]
end

end inline_hook_core.HookOps
