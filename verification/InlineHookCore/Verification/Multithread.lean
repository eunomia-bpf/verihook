import InlineHookCore.Verification.QuiesceOps
import InlineHookCore.Verification.HookOps
import InlineHookCore.Verification.WeakMemory

namespace inline_hook_core.Multi
open inline_hook_core CoreModels Aeneas Sync WeakMemory
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow

set_option maxHeartbeats 2000000

structure SlotState where
  tid_state : Usize := 0#usize
  start_time : Usize := 0#usize
  saved_pc : Usize := 0#usize

abbrev Lane := Fin 1024

structure Shared where
  wake : U32 := 0#u32
  writer_pid : Usize := 0#usize
  writer_tid : Usize := 0#usize
  pending_sig : Usize := 0#usize
  used : Usize := 0#usize
  saved_disp : QuiesceOps.Disposition
  active_disp : QuiesceOps.Disposition
  finishWord : Option U32 := none
  slots : Lane → SlotState := fun _ => {}

def Shared.read (s : Shared) (i : Usize) : SlotState :=
  if h : i.val < 1024 then s.slots ⟨i.val,h⟩ else {}

def Shared.put (s : Shared) (i : Usize) (f : quiesce.Field) (v : Usize) : Shared :=
  {s with slots := fun j =>
    let a := s.slots j
    if j.val = i.val then match f with
      | .TidState => {a with tid_state := v}
      | .SavedPc => {a with saved_pc := v}
      | .StartTime => {a with start_time := v}
    else a}

-- Kernel observations and the effects of other threads during a wait
-- remain parameters. Slot access itself is interpreted on the shared array.
abbrev Kernel := quiesce.QuiesceOs Shared

def adapter (k : Kernel) : Kernel :=
  {k with
    load := fun s i f => ok ((match f with
      | .TidState => (s.read i).tid_state
      | .SavedPc => (s.read i).saved_pc
      | .StartTime => (s.read i).start_time),s)
    store := fun s i f v => ok (s.put i f v)
    reset := fun s => ok {s with wake := 0#u32}
    wake := fun s => ok {s with wake := 1#u32}
    writer_pid := fun s p => ok {s with writer_pid := p}
    writer_tid := fun s t => ok {s with writer_tid := t}
    used := fun s => ok (s.used,s)
    save_used := fun s n => ok {s with used := n}
    pending := fun s => ok (s.pending_sig,s)
    save_signal := fun s n => ok {s with pending_sig := n}
    finish := fun s d keep pid => do
      let w ← sync.gate_release d keep pid
      ok {s with finishWord := some w}
    previous := fun s => ok (s.saved_disp,s)}

-- Split the extracted matched iteration at the call to wait. Its result
-- may include arbitrarily many intervening changes, including a writer wake.
theorem park_iteration (k : Kernel) (r j : Iter) (s u : Shared) (tid pc mask : Usize)
    (next : advance r = ok (some r.start,j))
    (hit : (s.read r.start).tid_state = tid)
    (wait : k.wait (s.put r.start .SavedPc pc) = ok u)
    (bit : quiesce.LEAVING = ok mask) :
    quiesce.on_park_loop.body (adapter k) tid pc r s =
      ok (.done (u.put r.start .TidState (tid ||| mask))) := by
  unfold advance at next
  simp! only [quiesce.on_park_loop.body,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    next,adapter,hit,bind_ok,ite_true,wait,bit,lift]

-- Invert every successful iteration of outside, including the last one.
theorem outside_slots (k : Kernel) (r : Iter) (s u : Shared) (lo hi : Usize)
    (run : quiesce.Round.outside_loop (adapter k) r s lo hi = ok (true,u)) :
    s = u ∧ ∀ i : Lane, r.start.val ≤ i.val → i.val < r.end.val →
      (u.slots i).tid_state ≠ 0#usize ∧
      (u.slots i).tid_state &&& 2147483648#usize = 0#usize ∧
      (u.slots i).saved_pc ≠ 0#usize ∧ lifecycle.pc_disjoint (u.slots i).saved_pc lo hi = ok true := by
  let body := fun x : Iter × Shared => quiesce.Round.outside_loop.body (adapter k) lo hi x.1 x.2
  change loop body (r,s) = _ at run
  rw [loop] at run
  generalize eqTail : loop body = tail at run
  unfold body at run
  rcases advance_cases r with ⟨j,lt,eq,next⟩|⟨stop,next⟩ <;> unfold advance at next <;>
    simp! only [quiesce.Round.outside_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,adapter,bind_ok] at run
  · rw [Live.slot_parked_outside_spec,bind_ok] at run
    split at run
    · rename_i check
      rw [bind_ok,← eqTail] at run
      have rest := outside_slots k ⟨j,r.end⟩ s u lo hi run
      refine ⟨rest.1,?_⟩
      intro i lower upper
      by_cases atHead : i.val = r.start.val
      · have h : s.read r.start = u.slots i := by
          rw [rest.1,Shared.read,dite_eq_left (show r.start.val < 1024 by omega)]
          exact congrArg u.slots (Fin.ext atHead.symm)
        rw [h] at check
        obtain ⟨tid,here,nz,away⟩ := of_decide_eq_true check
        exact ⟨tid,here,nz,(pc_outside _ _ _).mpr away⟩
      exact rest.2 i (by dsimp; omega) upper
    · simp at run
  · simp at run
    exact ⟨run,fun i a b => by omega⟩
termination_by remaining r
decreasing_by unfold remaining; dsimp; omega

-- Only the success arm of the current offset can return a signal.
-- Skipping an occupied disposition advances the same bounded iterator.
private theorem install_range (k : Kernel) (r : Iter) (s u : Shared) (top sig : Usize)
    (handler old : QuiesceOps.Disposition) (cap : r.end.val ≤ top.val - 36)
    (run : quiesce.install_loop k r s top handler = ok (.Ok (sig,old),u)) :
    36 < sig.val ∧ sig.val ≤ top.val := by
  let body := fun x : Iter × Shared => quiesce.install_loop.body k top handler x.1 x.2
  change loop body (r,s) = _ at run
  rw [loop] at run
  generalize tailEq : loop body = tail at run
  unfold body at run
  rcases advance_cases r with ⟨j,lt,eq,next⟩|⟨_,next⟩ <;> unfold advance at next <;>
    simp! only [quiesce.install_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,bind_ok] at run
  case inr => simp at run
  obtain ⟨out,h,rest⟩ := unbind run
  obtain ⟨v,sub,h⟩ := unbind h
  have value := UScalar.sub_equiv top r.start
  rw [sub] at value
  simp at value
  obtain ⟨⟨res,a⟩,_,h⟩ := unbind h
  cases res <;> simp! only [bind_ok,core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from] at h
  case Err => simp at h; subst out; simp at rest
  obtain ⟨_,_,h⟩ := unbind h
  split at h
  · simp at h; subst out; rw [← tailEq] at rest
    exact install_range k ⟨j,r.end⟩ a u top sig handler old cap rest
  have range : 36 < v.val ∧ v.val ≤ top.val := by omega
  repeat' first
    | split at h
    | obtain ⟨_,_,h⟩ := unbind h
    | dsimp! only at h
  all_goals simp at h; subst out; simp at rest
  all_goals exact rest.1 ▸ range
termination_by remaining r
decreasing_by unfold remaining; dsimp; omega

theorem install_signal (k : Kernel) (s u : Shared) (top sig : Usize) (old : QuiesceOps.Disposition)
    (run : quiesce.install k s top = ok (.Ok (sig,old),u)) :
    36 < sig.val ∧ sig.val ≤ top.val := by
  unfold quiesce.install at run
  obtain ⟨⟨handler,a⟩,_,run⟩ := unbind run
  obtain ⟨n,size,run⟩ := unbind run
  apply install_range k ⟨0#usize,n⟩ a u top sig handler old _ run
  simp [core.num.Usize.saturating_sub,rust_primitives.arithmetic.saturating_sub_usize] at size
  subst n
  change (UScalar.saturating_sub top 36#usize).val ≤ _
  rw [UScalar.saturating_sub,UScalar.val,BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _)]
  exact Nat.mod_le _ _

inductive FutexResult where
  | wake | spurious | eagain | timeout | eperm | enosys | eintr

inductive WaitEffect where
  | waited | raced | yielded

def FutexResult.effect : FutexResult → WaitEffect
  | .wake | .spurious | .timeout => .waited
  | .eagain => .raced
  | .eperm | .enosys | .eintr => .yielded

structure Task where
  alive : Bool := true
  starttime : Usize
  pc : Usize
  sigmask : Bool := false
  pending_sig : Bool := false
  parked_state : Option Usize := none
  lastWait : Option WaitEffect := none
  waits : Nat := 0
  attempts : Nat := 0

-- The dispatch log and tickets are the existing return-stack semantics.
-- Guard, depth, slot and active counts are projections, never independent
-- guesses about the number of retained frames.
structure OsState where
  pid : U32
  threads : U32 → Task
  control : U64 := 0#u64
  quiesce_lock : U32 := 0#u32
  shared : Shared
  site : World
  tlsKey : U32 → Nat := fun t => t.val
  patch_lo : Usize
  patch_hi : Usize
  forked : Bool := false
  guards : List (U32 × U32) := []
  gates : List U32 := []
  recovering : Option Bool := none
  activeRound : Option quiesce.Round := none
  roundAttempts : Nat := 0
  signalTop : Nat := 64
  deadline : Usize := 0#usize
  ownerKey : Nat := 0

structure TLS where
  guard : Bool
  depth : Nat
  slots : Nat → Nat

def OsState.tls (s : OsState) (t : U32) : TLS :=
  let key := s.tlsKey t
  let frames := s.site.pins.filter fun p => p.tid == key && p.slot.isSome
  { guard := decide (current s.site.log (.guard key) ≠ 0)
    depth := current s.site.log (.depth key)
    slots := fun i => ((frames.reverse[i]?).map fun p => p.link.val).getD 0
  }

def OsState.holding_control (s : OsState) (t : U32) :=
  (s.pid,t) ∈ s.guards ∧ s.tlsKey t = s.ownerKey

def OsState.holding_quiesce (s : OsState) (t : U32) :=
  t ∈ s.gates ∧ s.tlsKey t = s.ownerKey

def OsState.dirty_scope (s : OsState) :=
  UScalar.cast .U32 s.control &&& sync.DIRTY ≠ 0#u32

def OsState.update (s : OsState) (t : U32) (u : Task) :=
  {s with threads := fun j => if j = t then u else s.threads j}

-- A recycled kernel TID receives a fresh TLS identity. Outstanding pins
-- of an exited thread remain charged to the old identity.
def OsState.recycled (s : OsState) (t : U32) (start pc : Usize) (key : Nat) :=
  {s.update t {starttime := start, pc := pc} with
    tlsKey := fun j => if j = t then key else s.tlsKey j}

def OsState.child (s : OsState) (caller p : U32) :=
  {s with pid := p, forked := true, guards := [], gates := [], recovering := none
          activeRound := none, roundAttempts := 0, signalTop := 64, deadline := 0#usize
          tlsKey := fun t => if t = p then s.tlsKey caller else s.tlsKey t
          threads := fun t =>
            if t = p then
              {(s.threads caller) with pending_sig := false, parked_state := none, attempts := 0, lastWait := none}
            else {(s.threads t) with alive := false}}

def Runnable (s : OsState) (t : U32) :=
  (s.threads t).alive = true ∧ (s.threads t).parked_state = none ∧ t ≠ 0#u32

-- The signal frame binds the lane to the interrupted task. The successful
-- outside scan supplies the LEAVING and nonzero PC checks independently.
def Bound (s : OsState) (t : U32) (i : Lane) :=
  (s.shared.slots i).tid_state = UScalar.cast .Usize t ∧
  (s.shared.slots i).saved_pc = (s.threads t).pc ∧
  ∃ j, (s.threads t).parked_state = some j ∧ j.val = i.val

def ParkedSlot (s : OsState) (t : U32) (i : Lane) :=
  Bound s t i ∧ (s.shared.slots i).tid_state &&& 2147483648#usize = 0#usize ∧
    (s.shared.slots i).saved_pc ≠ 0#usize

structure Authorization (k : Kernel) (sys : SystemAssumptions) (s : OsState) (writer : U32) where
  hook : Hook
  complete : CompleteSnapshot sys hook
  window : hook.window.start.toNat = s.patch_lo.val ∧
    hook.window.start.toNat + hook.window.len = s.patch_hi.val
  round : quiesce.Round
  active : s.activeRound = some round
  owner : s.holding_quiesce writer
  ready : s.recovering = none
  pid : round.pid = UScalar.cast .Usize s.pid
  me : round.me = UScalar.cast .Usize writer
  process : s.shared.writer_pid = round.pid
  thread : s.shared.writer_tid = round.me
  park : quiesce.Round.park_all (adapter k) {round with masked := false, escaped := false}
    {s.shared with wake := 0#u32} s.patch_lo s.patch_hi =
    ok (.Ok true,round,s.shared)
  checked : quiesce.Round.all_still_parked (adapter k) round s.shared = ok (true,s.shared)
  now : Usize
  clock : k.now s.shared = ok (.Ok now,s.shared)
  early : now < round.deadline
  unmasked : round.masked = false
  live : ∀ t, (s.threads t).alive = true → t ≠ writer →
    sys.liveThread hook.id.val t.val ∧ t.val ≠ 0
  bindSlot : ∀ t, t.val ∈ hook.savedPCs.map Prod.fst →
    ∃ i : Lane, i.val < round.used.val ∧ Bound s t i ∧
      (t.val,(s.threads t).pc) ∈ hook.savedPCs

theorem patch_exclusion {k sys s writer} (a : Authorization k sys s writer)
    (t : U32) (live : (s.threads t).alive = true) (peer : t ≠ writer) :
    (∃ i : Lane, i.val < a.round.used.val ∧ ParkedSlot s t i) ∧
    ((s.threads t).pc.val < s.patch_lo.val ∨ s.patch_hi.val ≤ (s.threads t).pc.val) := by
  obtain ⟨i,lt,bound,_⟩ := a.bindSlot t ((a.complete.2.2.2.1 t.val).mpr (a.live t live peer))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,outside⟩ :=
    QuiesceOps.park_all_snapshot (adapter k) _ _ _ _ _ _ a.park
  have h := (outside_slots k ⟨0#usize,a.round.used⟩ _ _ _ _ outside).2 i (Nat.zero_le _) lt
  obtain ⟨_,here,nz,h⟩ := h
  rw [bound.2.1] at h
  exact ⟨⟨i,lt,bound,here,nz⟩,(pc_outside _ _ _).mp h⟩

-- Acquire loads supply both arguments to tgkill(pid,tid,0). The probe
-- result can change each slice and is independent of logical task exit.
abbrev Probe := Usize → Usize → Isize

def WriterAlive (s : OsState) (probe : Probe) : Bool :=
  let pid := s.shared.writer_pid
  let tid := s.shared.writer_tid
  pid != 0#usize && tid != 0#usize && probe pid tid != abi.ESRCH

def OsState.waitMore (s : OsState) (t : U32) (n : Usize) (result : FutexResult) :=
  s.update t {(s.threads t) with waits := n.val + 1, lastWait := some result.effect}

def OsState.resume (s : OsState) (t : U32) (i mask : Usize) :=
  {s.update t {(s.threads t) with parked_state := none} with
    shared := s.shared.put i .TidState (UScalar.cast .Usize t ||| mask)}

def OsState.park (s : OsState) (t : U32) (i : Usize) :=
  {s.update t {(s.threads t) with pending_sig := false, parked_state := some i, waits := 0, lastWait := none} with
    shared := s.shared.put i .SavedPc (s.threads t).pc}

def WaitTest (s : OsState) (t : U32) (i n : Usize) (probe : Probe) (more : Bool) :=
  (s.threads t).parked_state = some i ∧ (s.threads t).waits = n.val ∧
  sync.event_should_wait s.shared.wake (n == 0#usize || WriterAlive s probe) n
    sync.PARK_MAX_WAITS = ok more

-- Operations that can run on a sibling without a control-plane guard.
inductive Peer (k : Kernel) (s : OsState) (t : U32) : OsState → Prop
  | run (pc mask) (free : Runnable s t) :
      Peer k s t (s.update t {(s.threads t) with pc := pc, sigmask := mask})
  | exit : Peer k s t (s.update t {(s.threads t) with alive := false})
  | reuse (start pc key) (dead : (s.threads t).alive = false)
      (generation : (s.pid,t) ∈ s.guards → key ≠ s.ownerKey)
      (unused : ∀ j, s.tlsKey j ≠ key)
      (empty : current s.site.log (.guard key) = 0 ∧ current s.site.log (.depth key) = 0)
      (noPins : ∀ p ∈ s.site.pins, p.tid ≠ key) :
      Peer k s t (s.recycled t start pc key)
  | send (writer : U32) (owner : s.holding_quiesce writer) (free : Runnable s writer)
      (peer : t ≠ writer) (live : (s.threads t).alive = true)
      (q : quiesce.Round) (q' u) (active : s.activeRound = some q)
      (pid : q.pid = UScalar.cast .Usize s.pid)
      (me : q.me = UScalar.cast .Usize writer) (openScan : q.masked = false)
      (invite : quiesce.Round.invite (adapter k) q s.shared (UScalar.cast .Usize t) =
        ok (.Ok (),q',u)) (sent : q.used.val < q'.used.val) :
      Peer k s t {s.update t {(s.threads t) with pending_sig := true} with
        shared := {u with saved_disp := s.shared.saved_disp}, activeRound := some q'}
  | deliver (i : Usize) (free : Runnable s t) (pending : (s.threads t).pending_sig = true)
      (unmasked : (s.threads t).sigmask = false) (bound : i.val < 1024)
      (matchTid : (s.shared.read i).tid_state = UScalar.cast .Usize t)
      (mask : Usize) (bit : quiesce.LEAVING = ok mask)
      (handler : quiesce.on_park (adapter {k with wait := fun a => ok a}) s.shared
        (UScalar.cast .Usize t) (s.threads t).pc =
        ok ((s.park t i).shared.put i .TidState (UScalar.cast .Usize t ||| mask))) :
      Peer k s t (s.park t i)
  | sleep (i n probe) (check : WaitTest s t i n probe true) (result : FutexResult) :
      Peer k s t (s.waitMore t n result)
  | leave (i n mask probe) (check : WaitTest s t i n probe false) (bit : quiesce.LEAVING = ok mask) :
      Peer k s t (s.resume t i mask)

-- Tickets carry the TLS frame for each reservation. Only control actions
-- may change the registry. The selected thread must own the ticket.
def AllowedAction (k : Kernel) (sys : SystemAssumptions) (s : OsState) (t : U32)
    (u : World) : Action → Prop
  | .install h _ _ =>
      if h.quiescentLive && !h.singleThread then
        h.allParked = true ∧ ∃ a : Authorization k sys s t, a.hook = h
      else
        s.holding_control t ∧
        (h.singleThread = true → ∀ j, (s.threads j).alive = true → j = t) ∧
        (h.quiescentLive = true → h.window.start.toNat = s.patch_lo.val ∧
          h.window.start.toNat + h.window.len = s.patch_hi.val)
  | .enter j _ _ | .callback j _ => j = s.tlsKey t
  | .reserve pc q => ∃ p ∈ s.site.pins, p.tid = s.tlsKey t ∧ p.link = pc ∧ p.slot = none ∧ p ∉ u.pins ∧
      ops.reserve_leave_ops q.before q.n q.site q.sp pc (q.carrier,q.bias) =
        ok (some q.d,q.after)
  | .leave p _ => p.tid = s.tlsKey t
  | .finish => ∃ p ∈ s.site.pins, p.tid = s.tlsKey t ∧ p.slot = none ∧ p ∉ u.pins
  | .overflow _ => True
  | .reclaim h n => s.holding_control t ∧ ∃ (S O L : Type) (o : ops.HookOs S O L) (a b : S),
      ops.toggle_ops o a h.id h.ptr h.idx (2#usize,n) none = ok (.Ok 0#i32,b)
  | _ => s.holding_control t

def Attempt (s : OsState) (t : U32) (a : Usize) :=
  (s.threads t).attempts = a.val ∧ a.val < sync.MAX_CONTROL_ATTEMPTS.val

def OsState.resetAttempt (s : OsState) (t : U32) :=
  s.update t {(s.threads t) with attempts := 0}

def OsState.claimed (s : OsState) (t : U32) (w : U64) :=
  {s.resetAttempt t with control := w, guards := (s.pid,t)::s.guards, ownerKey := s.tlsKey t}

def OsState.acquired (s : OsState) (t w : U32) (stale drain : Bool) (deadline : Usize) :=
  {s with quiesce_lock := w, gates := t::s.gates, signalTop := 64
          activeRound := none, roundAttempts := 0, deadline := deadline
          recovering := if stale || drain then some stale else none}

def OsState.released (s : OsState) (w : U32) :=
  {s with quiesce_lock := w, gates := [], activeRound := none, roundAttempts := 0, signalTop := 64}

structure InstallReady (s : OsState) (t : U32) (top : Usize) : Prop where
  free : Runnable s t
  owner : s.holding_quiesce t
  ready : s.recovering = none
  idle : s.activeRound = none
  budget : s.roundAttempts < sync.MAX_RT_SIGNALS.val
  limit : top.val = s.signalTop

def OsState.newRound (s : OsState) (t : U32) (sig : Usize) : quiesce.Round :=
  ⟨UScalar.cast .Usize s.pid,UScalar.cast .Usize t,sig,s.deadline,0#usize,false,false⟩

def OsState.installed (s : OsState) (t : U32) (sig : Usize) (old : QuiesceOps.Disposition) (u : Shared) :=
  {s with activeRound := some (s.newRound t sig), roundAttempts := s.roundAttempts + 1
          shared := {u with saved_disp := old, writer_pid := UScalar.cast .Usize s.pid
                            writer_tid := UScalar.cast .Usize t, wake := 0#u32}}

-- Only a clean retry retains the active word. A failed drain records
-- DRAINING even when the caller requested another signal.
def OsState.finished (s : OsState) (u : Shared) (keep : Bool) (sig : Usize) :=
  let w := u.finishWord.getD 0#u32
  let retry := keep && w == s.quiesce_lock
  {s with shared := u, quiesce_lock := w, activeRound := none
          signalTop := if retry then sig.val - 1 else 64
          roundAttempts := if retry then s.roundAttempts else 0
          gates := if retry then s.gates else []}

def RetrySignal (k : Kernel) (s : Shared) (q : quiesce.Round) (rc : QuiesceOps.Status) :=
  q.masked = true ∧ (∃ e, rc = .Err e) ∧ q.sig > 37#usize ∧
    ∃ now, k.now s = ok (.Ok now,s) ∧ now < q.deadline

-- Successful RMWs consume the current word. Lost races only spend an
-- iteration. A guard survives task death as an outstanding obligation.
inductive MtStep (k : Kernel) (sys : SystemAssumptions) (s : OsState) : OsState → Prop
  | peer (t u) (op : Peer k s t u) : MtStep k sys s u
  | dispatch (t a u) (free : Runnable s t) (allow : AllowedAction k sys s t u a)
      (op : WeakMemory.Step sys s.site a u) : MtStep k sys s {s with site := u}
  | fork (t p) (live : (s.threads t).alive = true) (fresh : p ≠ s.pid) (valid : ValidPid p) :
      MtStep k sys s (s.child t p)
  | claim (t a e d w) (free : Runnable s t) (valid : ValidPid s.pid)
      (attempt : Attempt s t a) (step : sync.mutex_step s.control s.pid t a e d = ok (.TryClaim s.control w)) :
      MtStep k sys s (s.claimed t w)
  | poison (t a e d) (free : Runnable s t) (valid : ValidPid s.pid)
      (attempt : Attempt s t a) (step : sync.mutex_step s.control s.pid t a e d = ok (.TryPoison s.control)) :
      MtStep k sys s {s.resetAttempt t with control := sync.POISONED_U64}
  | mark (t : U32) (a : Usize) (e d w) (free : Runnable s t) (valid : ValidPid s.pid)
      (attempt : Attempt s t a)
      (step : sync.mutex_step s.control s.pid t a e d = ok (.MarkWaiters s.control w)) :
      MtStep k sys s {s.update t {(s.threads t) with attempts := a.val + 1} with control := w}
  | reject (t a e d rc) (free : Runnable s t) (attempt : Attempt s t a)
      (fail : sync.mutex_step s.control s.pid t a e d = ok (.Fail rc)) :
      MtStep k sys s (s.resetAttempt t)
  | exhausted (t) (free : Runnable s t)
      (cap : (s.threads t).attempts = sync.MAX_CONTROL_ATTEMPTS.val) :
      MtStep k sys s (s.resetAttempt t)
  | contend (t : U32) (a : Usize) (e d observed result) (free : Runnable s t)
      (attempt : Attempt s t a) (step : sync.mutex_step observed s.pid t a e d = ok result)
      (effect : Option WaitEffect)
      (retry : match result with
        | .Yield => effect = some .yielded
        | .Sleep .. => ∃ rc : FutexResult, effect = some rc.effect
        | .TryClaim .. | .MarkWaiters .. => observed ≠ s.control ∧ effect = none
        | _ => False) :
      MtStep k sys s (s.update t {(s.threads t) with attempts := a.val + 1, lastWait := effect})
  | mutate (t wait dirty w) (free : Runnable s t) (owner : s.holding_control t)
      (old : sync.encode_mutex s.pid t wait dirty = ok (some s.control))
      (new : sync.encode_mutex s.pid t wait (!dirty) = ok (some w)) :
      MtStep k sys s {s with control := w}
  | unlock (t wake) (free : Runnable s t) (owner : s.holding_control t)
      (outer : s.gates = []) (signal : sync.needs_wake (UScalar.cast .U32 s.control) = ok wake) :
      MtStep k sys s {s.resetAttempt t with control := 0#u64, guards := []}
  | acquire (t w stale drain deadline) (free : Runnable s t) (outer : s.holding_control t)
      (valid : ValidPid s.pid) (enc : sync.encode_owner s.pid false false = ok (some w))
      (step : sync.gate_acquire s.quiesce_lock s.pid =
        ok (.TryClaim s.quiesce_lock w stale drain)) : MtStep k sys s (s.acquired t w stale drain deadline)
  | cleanup (t u d stale) (close : Bool) (free : Runnable s t) (owner : s.holding_quiesce t)
      (pending : s.recovering = some stale)
      (work : quiesce.recover_pending (adapter k) s.shared s.pid (UScalar.cast .Usize t) d stale =
        ok (.Ok (),u)) (gate : close = true → sync.gate_release false false s.pid = ok 0#u32) :
      MtStep k sys s { (if close then s.released 0#u32 else s) with shared := u, recovering := none}
  | failed (t u d stale w) (free : Runnable s t) (owner : s.holding_quiesce t)
      (pending : s.recovering = some stale)
      (work : quiesce.recover_pending (adapter k) s.shared s.pid (UScalar.cast .Usize t) d stale =
        ok (.Err abi.EBUSY,u)) (gate : sync.gate_release true false s.pid = ok w) :
      MtStep k sys s {s.released w with shared := u, recovering := none}
  | install (t sig old u top) (start : InstallReady s t top)
      (run : quiesce.install (adapter k) s.shared top = ok (.Ok (sig,old),u)) :
      MtStep k sys s (s.installed t sig old u)
  | installFailed (t rc u top w) (start : InstallReady s t top)
      (run : quiesce.install (adapter k) s.shared top = ok (.Err rc,u))
      (gate : sync.gate_release (rc == abi.EIO) false s.pid = ok w) :
      MtStep k sys s {s.released w with shared := u}
  -- A blocked invitation sends nothing. Settle can return early with
  -- EBUSY when a lower disposition is free, keeping all accepted slots.
  | masked (t peer q a u) (free : Runnable s t) (owner : s.holding_quiesce t)
      (active : s.activeRound = some q) (other : peer ≠ t) (openScan : q.masked = false)
      (invite : quiesce.Round.invite (adapter k) q s.shared (UScalar.cast .Usize peer) =
        ok (.Err abi.EBUSY,{q with masked := true},a))
      (lower : quiesce.Round.lower_free (adapter k) {q with masked := true} a = ok (true,u)) :
      MtStep k sys s {s with
        shared := {u with saved_disp := s.shared.saved_disp}, activeRound := some {q with masked := true}}
  | wake (t) (free : Runnable s t) (owner : s.holding_quiesce t) :
      MtStep k sys s {s with shared := {s.shared with wake := 1#u32}}
  | finish (t) (q q' : quiesce.Round) (u rc status) (keep : Bool)
      (free : Runnable s t) (owner : s.holding_quiesce t)
      (ready : s.recovering = none) (active : s.activeRound = some q)
      (pid : q.pid = UScalar.cast .Usize s.pid)
      (settled : q.masked = true → rc = .Err abi.EBUSY)
      (retry : keep = true ↔ RetrySignal k s.shared q rc)
      (run : quiesce.Round.finish (adapter k) q s.shared s.shared.saved_disp rc keep =
        ok (status,q',u)) :
      MtStep k sys s (s.finished u keep q.sig)

inductive MtTrace (k : Kernel) (sys : SystemAssumptions) : OsState → Prop
  | start (s : OsState) (pid : ValidPid s.pid) (free : s.control = 0#u64) (idle : s.quiesce_lock = 0#u32)
      (initial : s.forked = false) (noGuard : s.guards = []) (noGate : s.gates = [])
      (idleRound : s.activeRound = none) (attempts : s.roundAttempts = 0) (top : s.signalTop = 64)
      (site : WeakMemory.Trace sys [] s.site) : MtTrace k sys s
  | next {s u} : MtTrace k sys s → MtStep k sys s u → MtTrace k sys u

variable {k : Kernel} {sys : SystemAssumptions} {s u : OsState}

theorem finish_word {q q' : quiesce.Round} {a rc status keep}
    (pid : q.pid = UScalar.cast .Usize s.pid)
    (run : quiesce.Round.finish (adapter k) q s.shared s.shared.saved_disp rc keep =
      ok (status,q',a)) :
    ∃ drain w, sync.gate_release drain keep s.pid = ok w ∧ a.finishWord = some w ∧
      (drain = true → (∃ e, rc = .Err e) → status = .Err abi.EIO) := by
  unfold quiesce.Round.finish at run
  obtain ⟨⟨r,b,x⟩,released,run⟩ := unbind run
  have same : b.pid = q.pid := by
    unfold quiesce.Round.release at released
    repeat' first
      | solve | simp at released; rw [← released.2.1]
      | split at released
      | obtain ⟨_,_,released⟩ := unbind released
  dsimp! only at run
  obtain ⟨okRelease,_,run⟩ := unbind run
  obtain ⟨⟨c,y,clean⟩,restore,run⟩ := unbind run
  have hc : c = b := by
    split at restore
    · obtain ⟨⟨_,_⟩,_,restore⟩ := unbind restore
      simp at restore
      exact restore.1.symm
    simp at restore
    exact restore.1.symm
  subst c
  dsimp! only at run
  obtain ⟨_,_,run⟩ := unbind run
  obtain ⟨_,_,run⟩ := unbind run
  obtain ⟨⟨z,v⟩,saved,run⟩ := unbind run
  have hz : z = b := by
    split at saved <;> obtain ⟨_,_,saved⟩ := unbind saved <;> simp at saved <;> exact saved.1.symm
  subst z
  dsimp! only at run
  obtain ⟨⟨drain,mid⟩,outcome,run⟩ := unbind run
  dsimp! only at run
  obtain ⟨⟨_,_⟩,escape,run⟩ := unbind run
  have cast : UScalar.cast .U32 b.pid = s.pid := by
    rw [same,pid]
    scalar_tac
  simp! only [lift,bind_ok,cast,adapter,bind_assoc] at run
  obtain ⟨_,store,run⟩ := unbind run
  obtain ⟨w,gate,store⟩ := unbind store
  simp at run store
  refine ⟨drain,w,gate,by rw [← run.2.2,← store],?_⟩
  rw [← run.1]
  rintro rfl ⟨e,rfl⟩
  cases clean <;> simp [Live.finish_spec] at outcome
  rw [← outcome] at escape
  cases b.escaped <;> simp [Live.finish_spec,abi.EIO] at escape ⊢ <;> exact escape.2.symm

theorem active_busy {p w} (valid : ValidPid p)
    (enc : sync.encode_owner p false false = ok (some w)) :
    sync.gate_acquire w p = ok .Busy := by
  obtain ⟨v,eq,nz,_,pid,_,clean⟩ := (encode_owner_spec p false false).2 valid.1 valid.2
  rw [enc] at eq
  simp at eq
  subst v
  exact (gate_acquire_spec w p).2.2.1 valid.1 valid.2 nz pid (by simpa using clean)

def Invariant (sys : SystemAssumptions) (s : OsState) : Prop :=
  ValidPid s.pid ∧ MutexTrace s.forked s.pid s.control s.guards ∧
  GateTrace s.pid s.quiesce_lock ∧ s.gates.length ≤ 1 ∧
  (∀ t ∈ s.gates, (s.pid,t) ∈ s.guards ∧
    sync.encode_owner s.pid false false = ok (some s.quiesce_lock)) ∧
  ∃ xs, WeakMemory.Trace sys xs s.site

theorem invariant (trace : MtTrace k sys s) : Invariant sys s := by
  induction trace with
  | start s pid free idle init guards gates _ _ _ site =>
    unfold Invariant
    rw [free,idle,init,guards,gates]
    exact ⟨pid,.start _,.start _,by decide,by simp,_,site⟩
  | @next s u _ op ih =>
    obtain ⟨pid,mutex,gate,num,nested,xs,world⟩ := ih
    unfold Invariant
    cases op with
    | peer _ _ p => cases p <;> exact ⟨pid,mutex,gate,num,nested,_,world⟩
    | dispatch _ _ _ _ _ step => exact ⟨pid,mutex,gate,num,nested,_,.next world step⟩
    | fork _ _ _ fresh valid =>
      exact ⟨valid,.fork mutex fresh,.fork gate fresh valid,by simp [OsState.child],
        by simp [OsState.child],_,world⟩
    | claim _ _ _ _ _ free _ _ step =>
      refine ⟨pid,.claim mutex pid free.2.2 step,gate,num,?_,_,world⟩
      exact fun j h => ⟨List.mem_cons_of_mem _ (nested j h).1,(nested j h).2⟩
    | poison _ _ _ _ free _ _ step =>
      exact ⟨pid,.poison mutex pid free.2.2 step,gate,num,nested,_,world⟩
    | mark _ _ _ _ _ free _ _ step =>
      exact ⟨pid,.mark mutex pid free.2.2 step,gate,num,nested,_,world⟩
    | mutate _ _ _ _ _ owner old new =>
      exact ⟨pid,.mutate mutex owner.1 old new,gate,num,nested,_,world⟩
    | unlock t _ _ owner outer signal =>
      have one : s.guards = [(s.pid,t)] := by
        have h := mutex_trace_mutual_exclusion mutex
        have m := owner.1
        cases e : s.guards with
        | nil => simp [e] at m
        | cons x l =>
          rw [e,List.length_cons] at h
          have nil := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
          simp [e,nil] at m
          simp [nil,m]
      rw [one] at mutex
      exact ⟨pid,.unlock mutex signal,gate,num,by simp [OsState.resetAttempt,OsState.update,outer],_,world⟩
    | acquire t w _ _ _ _ outer _ enc step =>
      have nil : s.gates = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a mem
        rw [active_busy pid (nested a mem).2] at step
        simp at step
      refine ⟨pid,mutex,.claim gate pid step,?_,?_,_,world⟩
      · simp [OsState.acquired,nil]
      · simpa [OsState.acquired,nil] using And.intro outer.1 enc
    | cleanup t _ _ _ close _ owner _ _ release =>
      cases close
      · exact ⟨pid,mutex,gate,num,nested,_,world⟩
      exact ⟨pid,mutex,.finish gate pid (nested t owner.1).2 (release rfl),by simp [OsState.released],
        by simp [OsState.released],_,world⟩
    | failed t _ _ _ _ _ owner _ _ step =>
      exact ⟨pid,mutex,.finish gate pid (nested t owner.1).2 step,by simp [OsState.released],
        by simp [OsState.released],_,world⟩
    | installFailed t _ _ _ _ start _ release =>
      exact ⟨pid,mutex,.finish gate pid (nested t start.owner.1).2 release,by simp [OsState.released],
        by simp [OsState.released],_,world⟩
    | finish t _ _ _ _ _ keep _ owner _ _ process _ _ run =>
      obtain ⟨drain,w,release,word,_⟩ := finish_word process run
      simp only [OsState.finished,word,Option.getD_some]
      refine ⟨pid,mutex,.finish gate pid (nested t owner.1).2 release,?_,?_,_,world⟩
      · split <;> simp [num]
      · split
        · rename_i held
          rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp held).2]
          exact nested
        simp
    | _ => exact ⟨pid,mutex,gate,num,nested,_,world⟩

theorem exclusion (trace : MtTrace k sys s) :
    s.guards.length ≤ 1 ∧ s.gates.length ≤ 1 ∧
    (∀ t, s.holding_quiesce t → s.holding_control t) ∧
    GateSafe s.quiesce_lock ∧ GateRecoverable s.quiesce_lock ∧
    (s.forked = false → s.control ≠ sync.POISONED_U64) ∧
    (∀ t, s.holding_control t → ∀ e d,
      sync.mutex_step s.control s.pid t 0#usize e d = ok (.Fail abi.EBUSY)) := by
  obtain ⟨_,m,g,n,outer,_⟩ := invariant trace
  refine ⟨mutex_trace_mutual_exclusion m,n,fun t h => ⟨(outer t h.1).1,h.2⟩,
    gate_trace_never_poisons g,gate_trace_always_recoverable g,?_,
    fun _ h => mutex_trace_reentry_fails_immediately m h.1⟩
  intro same
  rw [same] at m
  exact mutex_trace_same_pid_never_poisons m

-- A round starts at an actual installation. Each accepted send extends
-- the prefix of slots. A masked invitation changes only the mask flag.
inductive RoundHistory (k : Kernel) (base : OsState) : quiesce.Round → Prop
  | install {t top sig old a} : InstallReady base t top →
      quiesce.install (adapter k) base.shared top = ok (.Ok (sig,old),a) →
      RoundHistory k base (base.newRound t sig)
  | send {q q' a b tid} : RoundHistory k base q →
      quiesce.Round.invite (adapter k) q a tid = ok (.Ok (),q',b) →
      q.used.val < q'.used.val → RoundHistory k base q'
  | masked {q a b tid} : RoundHistory k base q →
      quiesce.Round.invite (adapter k) q a tid = ok (.Err abi.EBUSY,{q with masked := true},b) →
      RoundHistory k base {q with masked := true}

theorem RoundHistory.bounds {q} (h : RoundHistory k s q) :
    s.roundAttempts < 28 ∧ 36 < q.sig.val ∧ q.sig.val ≤ s.signalTop := by
  induction h with
  | install start run =>
    have range := install_signal _ _ _ _ _ _ run
    rw [start.limit] at range
    exact ⟨by simpa [sync.MAX_RT_SIGNALS] using start.budget,range⟩
  | masked _ _ ih => exact ih
  | send _ invite _ ih =>
    unfold quiesce.Round.invite at invite
    split at invite
    · obtain ⟨⟨_,_,_,_⟩,_,invite⟩ := unbind invite
      simp at invite
      rw [← invite.2.1]
      exact ih
    simp at invite

-- The pre-install state witnesses the single charge for this iteration,
-- even when peer or dispatch steps intervene before finish.
def Tracked (k : Kernel) (sys : SystemAssumptions) (s : OsState) (q : quiesce.Round) :=
  s.recovering = none ∧ (∃ t, t ∈ s.gates) ∧
  ∃ base, MtTrace k sys base ∧ RoundHistory k base q ∧
    s.signalTop = base.signalTop ∧ s.roundAttempts = base.roundAttempts + 1

theorem round_history (trace : MtTrace k sys s) :
    s.signalTop ≤ 64 ∧ ∀ q, s.activeRound = some q → Tracked k sys s q := by
  induction trace with
  | start _ _ _ _ _ _ _ idle _ top _ => simp [top,idle]
  | @next s u trace step ih =>
    cases step with
    | install t _ _ _ _ start run =>
      refine ⟨ih.1,fun q h => ?_⟩
      cases Option.some.inj h
      exact ⟨start.ready,⟨t,start.owner.1⟩,s,trace,.install start run,rfl,rfl⟩
    | peer _ _ op =>
      cases op with
      | send _ _ _ _ _ q _ _ active _ _ _ invite sent =>
        refine ⟨ih.1,fun _ h => ?_⟩
        cases Option.some.inj h
        obtain ⟨ready,held,b,past,hist,limit,count⟩ := ih.2 q active
        exact ⟨ready,held,b,past,.send hist invite sent,limit,count⟩
      | _ => exact ih
    | masked _ _ q _ _ _ _ active _ _ invite _ =>
      refine ⟨ih.1,fun _ h => ?_⟩
      cases Option.some.inj h
      obtain ⟨ready,held,b,past,hist,limit,count⟩ := ih.2 q active
      exact ⟨ready,held,b,past,.masked hist invite,limit,count⟩
    | finish _ q _ _ _ _ _ _ _ _ active =>
      obtain ⟨_,_,b,_,hist,limit,_⟩ := ih.2 q active
      have bound := hist.bounds.2.2.trans (limit ▸ ih.1)
      simp [OsState.finished]
      split <;> omega
    | unlock _ _ _ _ outer =>
      refine ⟨ih.1,fun q h => ?_⟩
      obtain ⟨t,mem⟩ := (ih.2 q h).2.1
      simp [outer] at mem
    | cleanup _ _ _ _ close _ _ pending =>
      cases close
      · refine ⟨ih.1,fun q h => ?_⟩
        rw [(ih.2 q h).1] at pending
        contradiction
      simp [OsState.released]
    | fork => simp [OsState.child]
    | acquire => simp [OsState.acquired]
    | failed | installFailed => simp [OsState.released]
    | _ => exact ih

-- No intervening step can shrink the prefix that finish must drain.
theorem active_slots (step : MtStep k sys s u) {q q'}
    (before : s.activeRound = some q) (after : u.activeRound = some q') :
    q.used.val ≤ q'.used.val ∧ s.roundAttempts = u.roundAttempts ∧ s.signalTop = u.signalTop := by
  cases step with
  | peer _ _ op =>
    cases op with
    | send _ _ _ _ _ _ _ _ active _ _ _ _ sent =>
      cases Option.some.inj (before.symm.trans active)
      cases Option.some.inj after
      exact ⟨sent.le,rfl,rfl⟩
    | _ =>
      cases Option.some.inj (before.symm.trans after)
      exact ⟨le_rfl,rfl,rfl⟩
  | masked _ _ _ _ _ _ _ active =>
    cases Option.some.inj (before.symm.trans active)
    cases Option.some.inj after
    exact ⟨le_rfl,rfl,rfl⟩
  | install _ _ _ _ _ start => rw [start.idle] at before; contradiction
  | cleanup _ _ _ _ close =>
    cases close
    · cases Option.some.inj (before.symm.trans after)
      exact ⟨le_rfl,rfl,rfl⟩
    cases after
  | _ =>
    first
    | cases after
    | cases Option.some.inj (before.symm.trans after); exact ⟨le_rfl,rfl,rfl⟩

-- Within a process, consuming the round can only be Round.finish on
-- that exact value, including every slot accumulated since install.
theorem finish_active (trace : MtTrace k sys s) (step : MtStep k sys s u)
    {q} (active : s.activeRound = some q) (done : u.activeRound = none) (same : u.pid = s.pid) :
    Tracked k sys s q ∧ ∃ rc keep status q' a,
      (keep = true ↔ RetrySignal k s.shared q rc) ∧
      quiesce.Round.finish (adapter k) q s.shared s.shared.saved_disp rc keep = ok (status,q',a) ∧
      u = s.finished a keep q.sig := by
  have hist := (round_history trace).2 q active
  refine ⟨hist,?_⟩
  cases step with
  | finish _ _ _ _ _ _ _ _ _ _ current _ _ retry run =>
    cases Option.some.inj (active.symm.trans current)
    exact ⟨_,_,_,_,_,retry,run,rfl⟩
  | fork _ _ _ fresh => exact (fresh same).elim
  | acquire _ _ _ _ _ _ _ valid _ claim =>
    obtain ⟨t,mem⟩ := hist.2.1
    rw [active_busy valid ((invariant trace).2.2.2.2.1 t mem).2] at claim
    simp at claim
  | cleanup _ _ _ _ _ _ _ pending | failed _ _ _ _ _ _ _ pending =>
    rw [hist.1] at pending
    contradiction
  | installFailed _ _ _ _ _ start => rw [start.idle] at active; contradiction
  | install | masked => cases done
  | peer _ _ op => cases op <;> first | cases done | cases active.symm.trans done
  | _ => cases active.symm.trans done

-- Compare the two loop heads. Install spends the attempt, and a clean
-- retry carries that charge through finish while lowering the ceiling.
theorem retry_progress (trace : MtTrace k sys s) (step : MtStep k sys s u)
    {q} (active : s.activeRound = some q) (done : u.activeRound = none)
    (same : u.pid = s.pid) (held : u.gates ≠ []) :
    u.signalTop = q.sig.val - 1 ∧ 37 ≤ u.signalTop ∧ u.signalTop < s.signalTop ∧ s.signalTop ≤ 64 ∧
    u.roundAttempts = s.roundAttempts ∧ u.roundAttempts ≤ 28 ∧
    ∃ base, MtTrace k sys base ∧ RoundHistory k base q ∧
      u.signalTop < base.signalTop ∧ base.roundAttempts < u.roundAttempts := by
  obtain ⟨⟨_,_,b,past,hist,limit,count⟩,_,_,_,_,_,condition,_,rfl⟩ :=
    finish_active trace step active done same
  obtain ⟨budget,lo,hi⟩ := hist.bounds
  have top := (round_history trace).1
  simp only [OsState.finished] at held ⊢
  split at held <;> rename_i retry
  · have lower := (condition.mp (Bool.and_eq_true_iff.mp retry).1).2.2.1
    have high : 37 < q.sig.val := by scalar_tac
    simp only [retry,ite_true]
    exact ⟨trivial,by omega,by omega,top,trivial,by omega,b,past,hist,by omega,by omega⟩
  contradiction

theorem install_failed_gate (trace : MtTrace k sys s) {t top rc a} (start : InstallReady s t top)
    (run : quiesce.install (adapter k) s.shared top = ok (.Err rc,a)) :
    ∃ u, MtStep k sys s u ∧ Invariant sys u ∧ u.shared = a ∧ u.activeRound = none ∧
      u.gates = [] ∧ u.roundAttempts = 0 ∧ u.signalTop = 64 ∧
      (rc = abi.EIO → sync.encode_owner s.pid false true = ok (some u.quiesce_lock) ∧
        GateClaim u.quiesce_lock s.pid false true) ∧
      (rc ≠ abi.EIO → u.quiesce_lock = 0#u32) := by
  have pid := (invariant trace).1
  by_cases io : rc = abi.EIO
  · obtain ⟨w,enc,nz,_,owner,_,dirty⟩ := (encode_owner_spec _ false true).2 pid.1 pid.2
    have release : sync.gate_release (rc == abi.EIO) false s.pid = ok w := by
      simp [io,sync.gate_release,enc,core.option.Option.unwrap_or]
    have step := MtStep.installFailed (sys := sys) t _ _ _ _ start run release
    obtain ⟨v,code,claim⟩ := (gate_acquire_spec _ s.pid).2.2.2.1 pid.1 pid.2 nz owner (bne_iff_ne.mp dirty)
    exact ⟨_,step,invariant (.next trace step),rfl,rfl,rfl,rfl,rfl,
      fun _ => ⟨enc,v,code,claim,rfl⟩,fun ne => (ne io).elim⟩
  have release : sync.gate_release (rc == abi.EIO) false s.pid = ok 0#u32 := by
    simp [io,sync.gate_release]
  have step := MtStep.installFailed (sys := sys) t _ _ _ _ start run release
  exact ⟨_,step,invariant (.next trace step),rfl,rfl,rfl,rfl,rfl,fun eq => (io eq).elim,fun _ => rfl⟩

-- When the outer loop actually retries (no EIO), the active gate
-- and its owner survive the release and disposition restoration.
theorem retry_held (trace : MtTrace k sys s) {t : U32} (owner : s.holding_quiesce t)
    {q q' : quiesce.Round} {a status} (pid : q.pid = UScalar.cast .Usize s.pid)
    (free : Runnable s t) (active : s.activeRound = some q)
    (retry : RetrySignal k s.shared q (.Err abi.EBUSY))
    (run : quiesce.Round.finish (adapter k) q s.shared s.shared.saved_disp (.Err abi.EBUSY) true =
      ok (status,q',a)) (again : status ≠ .Err abi.EIO) :
    MtStep k sys s (s.finished a true q.sig) ∧
    (s.finished a true q.sig).quiesce_lock = s.quiesce_lock ∧
    (s.finished a true q.sig).holding_quiesce t ∧ (s.finished a true q.sig).signalTop = q.sig.val - 1 := by
  have ready := ((round_history trace).2 q active).1
  refine ⟨.finish t q q' a _ status true free owner ready active pid (fun _ => rfl)
    (iff_of_true rfl retry) run,?_⟩
  obtain ⟨drain,w,release,word,fail⟩ := finish_word pid run
  have clean : drain = false := Bool.eq_false_iff.mpr fun d => again (fail d retry.2.1)
  subst drain
  have enc := ((invariant trace).2.2.2.2.1 t owner.1).2
  simp [sync.gate_release,enc,core.option.Option.unwrap_or] at release
  subst w
  simp [OsState.finished,word,OsState.holding_quiesce,owner.1,owner.2]

theorem fork_snapshot (trace : MtTrace k sys s) (caller p : U32)
    (live : (s.threads caller).alive = true) (fresh : p ≠ s.pid) (valid : ValidPid p) :
    let c := s.child caller p
    MtTrace k sys c ∧ c.control = s.control ∧ c.quiesce_lock = s.quiesce_lock ∧
    c.shared = s.shared ∧ c.site = s.site ∧ c.tls p = s.tls caller ∧
    (∀ t, (c.threads t).alive = true ↔ t = p) ∧
    (∀ e d, s.control = 0#u64 → ∃ w,
      sync.mutex_step c.control p p 0#usize e d = ok (.TryClaim c.control w)) ∧
    (∀ t, s.holding_control t → ∀ a e d,
      (s.dirty_scope → sync.mutex_step c.control p p a e d = ok (.TryPoison c.control)) ∧
      (¬s.dirty_scope → ∃ w, sync.encode_mutex p p false false = ok (some w) ∧
        sync.mutex_step c.control p p a e d = ok (.TryClaim c.control w))) := by
  have nz : p ≠ 0#u32 := by have := valid.1; scalar_tac
  refine ⟨.next trace (.fork caller p live fresh valid),rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · simp [OsState.child,OsState.tls]
  · intro t
    by_cases eq : t = p <;> simp [OsState.child,eq,live]
  · intro e d zero
    obtain ⟨w,_,run⟩ := (mutex_step_safety s.control p p 0#usize e d).2.2.1 valid.1 valid.2 nz zero
    exact ⟨w,by simpa [OsState.child,zero] using run⟩
  intro t owner a e d
  obtain ⟨wait,dirty,v,id,enc⟩ := held_encoding (invariant trace).2.1 owner.1
  obtain ⟨w,eq,nonzero,np,_,low,pid,_⟩ := (encode_mutex_spec _ _ wait dirty).2 v.1 v.2 id
  rw [enc] at eq
  simp at eq
  subst w
  have spec := mutex_step_safety s.control p p a e d
  exact ⟨spec.2.2.2.2.1 valid.1 valid.2 nz nonzero np low _ pid fresh.symm,
    fun clean => spec.2.2.2.1 valid.1 valid.2 nz nonzero np low _ pid fresh.symm
      (not_not.mp clean)⟩

theorem pinned (trace : MtTrace k sys s) :
    Pinned s.site ∧ (s.site.live = none → s.site.pins = []) ∧
    (∀ n : Usize, n.val = current s.site.log .active →
      lifecycle.toggle 2#usize none n = ok (.Ok .Reclaimed) →
      s.site.pins = [] ∧ current s.site.log .active = 0) := by
  obtain ⟨xs,history⟩ := (invariant trace).2.2.2.2.2
  have h := return_sites_pinned history
  exact ⟨h,h.empty,fun n count check =>
    ⟨h.drained count check,count.symm.trans (Retention.reclaim_zero n check)⟩⟩

-- Interpret Linux poll_wait through the extracted bounded loop. Wait.check
-- itself only needs slot loads and kernel observations.
def polling (k : Kernel) (yieldNow : Shared → RustM Shared) : Kernel :=
  {adapter k with poll_wait := fun a wait deadline limit =>
    sync.wait_until_ops ⟨quiesce.Wait.check (adapter k) wait,k.now,yieldNow⟩ a deadline limit}

def Retirable (k : Kernel) (a : Shared) (pid tid expected : Usize) :=
  k.signal a pid tid 0#usize = ok (abi.ESRCH,a) ∨
  ∃ rc actual, k.signal a pid tid 0#usize = ok (rc,a) ∧ rc ≠ abi.ESRCH ∧
    expected ≠ 0#usize ∧ k.task_starttime a tid = ok (.Some actual,a) ∧ actual ≠ expected

theorem exit_recycled (a : Shared) (i pid me sig tid expected mask : Usize)
    (bit : quiesce.LEAVING = ok mask) (gone : Retirable k a pid tid expected) :
    quiesce.Wait.check (adapter k) (.Exit i pid me sig tid expected) a = ok (.Ok true,a) := by
  rcases gone with dead|⟨rc,actual,signal,live,bound,sample,diff⟩
  · exact QuiesceOps.exit_dead (adapter k) a a a i pid me sig tid expected _ mask dead rfl bit
  simp! only [quiesce.Wait.check,adapter,signal,ite_eq_right live,bne_iff_ne.mpr bound,
    sample,bne_iff_ne.mpr diff,bind_ok,ite_true,bit,lift,lifecycle.drained]

def retired (a : Shared) (i : Usize) :=
  (a.put i .StartTime 0#usize).put i .TidState 0#usize

-- Any iteration, including after an earlier slot timed out. A successful
-- first check bypasses both the clock and the yield callback.
theorem drain_iteration (yieldNow : Shared → RustM Shared) (a : Shared)
    (pid me sig d mask tid : Usize) (r j : Iter) (status : core.result.Result Unit I32)
    (next : advance r = ok (some r.start,j)) (bit : quiesce.LEAVING = ok mask)
    (id : (a.read r.start).tid_state &&& (~~~mask) = tid) (nz : tid ≠ 0#usize)
    (gone : Retirable k a pid tid (a.read r.start).start_time) :
    quiesce.drain_slots_loop.body (polling k yieldNow) pid me sig d r a status =
      ok (.cont (j,retired a r.start,status)) := by
  let wait := quiesce.Wait.Exit r.start pid me sig tid (a.read r.start).start_time
  let o : sync.PollOs Shared := ⟨quiesce.Wait.check (adapter k) wait,k.now,yieldNow⟩
  have check : o.check a = ok (.Ok true,a) := exit_recycled a _ _ _ _ _ _ _ bit gone
  obtain ⟨j',head⟩ := first_next sync.POLL_MAX_ITERS (by unfold sync.POLL_MAX_ITERS; decide)
  have poll : (polling k yieldNow).poll_wait a wait d sync.POLL_MAX_ITERS = ok (.Ok (),a) := by
    change sync.wait_until_ops o a d sync.POLL_MAX_ITERS = _
    have firstCheck := poll_data o a a d sync.POLL_MAX_ITERS _ j' _ head check
    unfold first at firstCheck
    rw [sync.wait_until_ops,sync.wait_until_ops_loop,loop]
    simp! only [firstCheck,bind_ok]
  unfold advance at next
  unfold wait at poll
  have read (f) : (polling k yieldNow).load a r.start f = (adapter k).load a r.start f := rfl
  simp! only [quiesce.drain_slots_loop.body,
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,read,adapter,bit,
    lift,id,bne_iff_ne.mpr nz,ite_true,bind_ok,poll,quiesce.retire]
  simp! only [polling,adapter,bind_ok,retired]

-- Run the whole drain for a one-slot round and expose both cleared fields.
theorem drain_recycled (yieldNow : Shared → RustM Shared) (a : Shared)
    (pid me sig d mask tid : Usize) (bit : quiesce.LEAVING = ok mask)
    (id : (a.read 0#usize).tid_state &&& (~~~mask) = tid) (nz : tid ≠ 0#usize)
    (gone : Retirable k a pid tid (a.read 0#usize).start_time) :
    ∃ u, quiesce.drain_slots (polling k yieldNow) a pid me sig 1#usize d = ok (.Ok (),u) ∧
      (u.read 0#usize).tid_state = 0#usize ∧ (u.read 0#usize).start_time = 0#usize := by
  refine ⟨retired a 0#usize,?_,rfl,rfl⟩
  let r := first 1#usize
  rcases advance_cases r with ⟨j,_,eq,next⟩ | ⟨stop,_⟩
  · have head := drain_iteration yieldNow a pid me sig d mask tid r ⟨j,r.end⟩ (.Ok ())
      next bit id nz gone
    have stop : advance ⟨j,r.end⟩ = ok (none,⟨j,r.end⟩) := by
      rcases advance_cases ⟨j,r.end⟩ with ⟨_,lt,_⟩ | ⟨_,done⟩
      · simp [r] at eq lt; omega
      exact done
    unfold advance at stop
    unfold r first at head stop
    rw [quiesce.drain_slots,ite_eq_left (by unfold quiesce.SLOTS_MAX; decide),
      quiesce.drain_slots_loop,loop]
    simp! only [head,bind_ok]
    rw [loop]
    simp! only [quiesce.drain_slots_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,stop,bind_ok]
  · simp [r] at stop

theorem wait_progress {t i n probe} (test : WaitTest s t i n probe true) (result : FutexResult) :
    ((s.waitMore t n result).threads t).waits ≤ sync.PARK_MAX_WAITS.val ∧
    (s.threads t).waits < ((s.waitMore t n result).threads t).waits ∧
    (n ≠ 0#usize → WriterAlive s probe = true) := by
  obtain ⟨_,eq,h⟩ := test
  rw [(event_should_wait_spec _ _ _ _)] at h
  simp at h
  simp only [OsState.waitMore,OsState.update,ite_true,eq]
  exact ⟨h.2.2,Nat.lt_succ_self _,fun nz => h.2.1.resolve_left nz⟩

theorem writer_dead (s : OsState) (probe : Probe) (n : Usize) (probed : n ≠ 0#usize)
    (dead : s.shared.writer_pid = 0#usize ∨ s.shared.writer_tid = 0#usize ∨
      probe s.shared.writer_pid s.shared.writer_tid = abi.ESRCH) :
    sync.event_should_wait s.shared.wake (n == 0#usize || WriterAlive s probe) n
      sync.PARK_MAX_WAITS = ok false := by
  rw [event_should_wait_spec]
  rcases dead with h|h|h <;> simp [WriterAlive,h,probed]

theorem writer_responds (s : OsState) (probe : Probe)
    (pid : s.shared.writer_pid ≠ 0#usize) (tid : s.shared.writer_tid ≠ 0#usize)
    (present : probe s.shared.writer_pid s.shared.writer_tid ≠ abi.ESRCH) :
    WriterAlive s probe = true := by
  simp [WriterAlive,pid,tid,present]

def gateOs : sync.GateOs U32 where
  load w := ok (w,w)
  cas_u32 w old new := ok (decide (w = old),if w = old then new else w)
  store _ w := ok w

-- A PID-only active word cannot detect death of its acquiring thread.
theorem abandoned (trace : MtTrace k sys s) (t : U32) (owner : s.holding_quiesce t) :
    let dead := s.update t {(s.threads t) with alive := false}
    MtTrace k sys dead ∧ (dead.threads t).alive = false ∧
    sync.gate_acquire_ops gateOs dead.quiesce_lock dead.pid =
      ok (.Err abi.EBUSY,dead.quiesce_lock) := by
  obtain ⟨pid,_,_,_,held,_⟩ := invariant trace
  exact ⟨.next trace (.peer t _ .exit),by simp [OsState.update],
    gate_busy gateOs s.quiesce_lock _ _ _ rfl (active_busy pid (held t owner.1).2)⟩

theorem gate_cas {p w fresh stale drain}
    (claim : sync.gate_acquire w p = ok (.TryClaim w fresh stale drain)) :
    sync.gate_acquire_ops gateOs w p = ok (.Ok (stale,drain),fresh) := by
  obtain ⟨j,hn⟩ := first_next sync.GATE_MAX_RETRIES (by unfold sync.GATE_MAX_RETRIES; decide)
  have h := gate_data gateOs w w p w (first sync.GATE_MAX_RETRIES) j _ hn rfl claim
  unfold first at h
  rw [sync.gate_acquire_ops,sync.gate_acquire_ops_loop,loop]
  simp! only [h,bind_ok]
  simp! [gateOs]

def cleared (s : Shared) (n : Nat) : Shared :=
  {s with slots := fun j => if n ≤ j.val then {} else s.slots j}

-- Execute all 1024 retire/clear iterations symbolically, from any starting index.
theorem reset_slots (k : Kernel) (r : Iter) (s : Shared) (last : r.end.val = 1024) :
    quiesce.recover_pending_loop (adapter k) r s = ok (cleared s r.start.val) := by
  let body := fun x : Iter × Shared => quiesce.recover_pending_loop.body (adapter k) x.1 x.2
  change loop body (r,s) = _
  rw [loop]
  generalize eqTail : loop body = tail
  unfold body
  rcases advance_cases r with ⟨j,lt,eq,next⟩|⟨stop,next⟩ <;> unfold advance at next <;>
    simp! only [quiesce.recover_pending_loop.body,
      core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,next,adapter,
      quiesce.retire,bind_ok]
  · rw [← eqTail]
    let u := ((s.put r.start .StartTime 0#usize).put r.start .TidState 0#usize).put
      r.start .SavedPc 0#usize
    have h : cleared u j.val = cleared s r.start.val := by
      simp only [cleared,u,Shared.put,Shared.mk.injEq]
      simp only [true_and]
      funext i
      split_ifs <;> first | rfl | omega
    exact (reset_slots k ⟨j,r.end⟩ u last).trans (congrArg ok h)
  · have h : cleared s r.start.val = s := by
      cases s
      simp only [cleared,Shared.mk.injEq,true_and]
      funext i
      rw [ite_eq_right (show ¬ r.start.val ≤ i.val by omega)]
    rw [h]
termination_by remaining r
decreasing_by unfold remaining; dsimp; omega

def waking (s : Shared) : Shared :=
  {s with wake := 1#u32, writer_pid := 0#usize, writer_tid := 0#usize}

def Drain (k : Kernel) (s : OsState) (t : U32) (deadline : Usize)
    (stale : Bool) (u : Shared) : Prop :=
  if stale then u = cleared {waking s.shared with used := 0#usize} 0
  else quiesce.drain_slots (adapter k) (waking s.shared) (UScalar.cast .Usize s.pid)
    (UScalar.cast .Usize t) s.shared.pending_sig s.shared.used deadline = ok (.Ok (),u)

def Restored (k : Kernel) (sig : Usize) (u v : Shared) : Prop :=
  if sig != 0#usize then
    quiesce.restore_disposition (adapter k) u sig u.saved_disp = ok (true,v)
  else v = u

theorem recover (t : U32) (d : Usize) (stale : Bool) (a b : Shared)
    (drain : Drain k s t d stale a) (restore : Restored k s.shared.pending_sig a b) :
    quiesce.recover_pending (adapter k) s.shared s.pid (UScalar.cast .Usize t) d stale =
      ok (.Ok (),{b with used := 0#usize, pending_sig := 0#usize}) := by
  rw [QuiesceOps.recover_data (adapter k) s.shared _ _ (waking s.shared)
    (waking s.shared) (if stale then {waking s.shared with used := 0#usize} else waking s.shared)
    a _ _ d s.shared.pending_sig stale true rfl rfl rfl rfl]
  · unfold Restored at restore
    split at restore
    · rename_i sig
      simp! only [ite_true,sig,bind_ok,show (adapter k).previous a = ok (a.saved_disp,a) from rfl,
        restore,not_true_eq_false,ite_false]
      simp! only [quiesce.clear_pending,adapter,bind_ok]
    · rename_i sig
      subst b
      simp! only [ite_true,sig,Bool.false_eq_true,ite_false,quiesce.clear_pending,adapter,bind_ok]
  · cases stale <;> simp only [Drain,ite_true,Bool.false_eq_true,ite_false] at drain ⊢
    · exact ⟨_,_,rfl,drain,rfl⟩
    · subst a
      exact ⟨rfl,reset_slots k _ _ (by simp [quiesce.SLOTS_MAX]),trivial⟩

-- A nonempty gate is claimable exactly on the two recovery paths.
theorem retryable (trace : MtTrace k sys s) (busy : s.quiesce_lock ≠ 0#u32)
    (inactive : sync.encode_owner s.pid false false ≠ ok (some s.quiesce_lock)) :
    ∃ stale, GateClaim s.quiesce_lock s.pid stale (!stale) := by
  obtain ⟨pid,_,g,_⟩ := invariant trace
  rcases gate_trace_always_recoverable g with ⟨free,_⟩|⟨p,d,_,enc,child,drain,_⟩
  · exact (busy free).elim
  by_cases same : p = s.pid
  · subst p
    cases d
    · exact (inactive enc).elim
    exact ⟨false,drain rfl⟩
  exact ⟨true,child _ pid same⟩

-- Recovery-only calls close the gate after cleanup. The CAS is witnessed
-- by gate_acquire_ops. Drain and restoration may fail on a real kernel.
theorem recovery_trace (trace : MtTrace k sys s) (t : U32) (free : Runnable s t)
    (outer : s.holding_control t) (stale : Bool)
    (claim : GateClaim s.quiesce_lock s.pid stale (!stale)) (d : Usize) (a b : Shared)
    (drain : Drain k s t d stale a) (restore : Restored k s.shared.pending_sig a b) :
    ∃ w v y, sync.gate_acquire_ops gateOs s.quiesce_lock s.pid = ok (.Ok (stale,!stale),w) ∧
      MtStep k sys s v ∧ MtStep k sys v y ∧ MtTrace k sys y ∧
      y.quiesce_lock = 0#u32 ∧ y.shared.used = 0#usize ∧ y.shared.pending_sig = 0#usize ∧
      y.control = s.control ∧ y.holding_control t := by
  obtain ⟨w,enc,step,release⟩ := claim
  let v := s.acquired t w stale (!stale) d
  let y := {v.released 0#u32 with shared := {b with used := 0#usize, pending_sig := 0#usize}, recovering := none}
  have own : v.holding_quiesce t := ⟨List.mem_cons_self,outer.2⟩
  have cas : MtStep k sys s v := .acquire t _ _ _ d free outer (invariant trace).1 enc step
  have clean : MtStep k sys v y :=
    .cleanup t _ d stale true free own (by simp [v,OsState.acquired])
      (recover t d stale a b drain restore) (fun _ => release)
  exact ⟨w,v,y,gate_cas step,cas,clean,.next (.next trace cas) clean,rfl,rfl,rfl,rfl,outer⟩

def gateAdapter (k : Kernel) (word : U32) : Kernel :=
  {k with acquire := fun s p => do
    let (flags,_) ← sync.gate_acquire_ops gateOs word p
    ok (flags,s)}

-- Project the successful CAS into the Linux trait result. The primitive
-- observations of clock, identity and disposition must return.
theorem round_recovery (s : OsState) (t : U32) (now d top : Usize) (stale : Bool)
    (claim : GateClaim s.quiesce_lock s.pid stale (!stale))
    (time : k.now s.shared = ok (.Ok now,s.shared))
    (budget : core.num.Usize.saturating_add now 90000000#usize = ok d)
    (process : k.pid s.shared = ok (.Ok s.pid,s.shared))
    (thread : k.tid s.shared = ok (.Ok t,s.shared))
    (positive : UScalar.cast .Usize t > 0#usize) (bit : quiesce.LEAVING = ok top)
    (valid : UScalar.cast .Usize t < top)
    (a b : Shared) (drain : Drain (gateAdapter k s.quiesce_lock) s t d stale a)
    (restore : Restored (gateAdapter k s.quiesce_lock) s.shared.pending_sig a b) :
    quiesce.acquire_round (adapter (gateAdapter k s.quiesce_lock)) s.shared =
      ok (.Ok (s.pid,UScalar.cast .Usize t,d),{b with used := 0#usize, pending_sig := 0#usize}) := by
  obtain ⟨_,_,step,_⟩ := claim
  let o := adapter (gateAdapter k s.quiesce_lock)
  have take : o.acquire s.shared s.pid = ok (.Ok (stale,!stale),s.shared) := by
    simp! only [o,adapter,gateAdapter,gate_cas step,bind_ok]
  exact QuiesceOps.reclaim_pending o _ _ _ _ _ _ _ _ _ _ _ _ _ (.Ok ())
    time budget process thread rfl positive top bit valid take (by simp)
    (recover t d stale a b drain restore)

-- Successful preflight is interpreted at the actual commit boundary.
theorem commit_result {t} (auth : Authorization k sys s t) {C : Type}
    (job : quiesce.Commit C) (c c' : C) (rc : QuiesceOps.Status)
    (call : job.commit c = ok (rc,c')) :
    quiesce.Round.commit_if_parked (adapter k) job auth.round s.shared c =
      ok (rc,{auth.round with escaped := false},s.shared,c') := by
  have clock : (adapter k).now s.shared = ok (.Ok auth.now,s.shared) := auth.clock
  rw [QuiesceOps.commit_gate _ _ _ _ _ _ _ auth.checked]
  simp! only [ite_true,clock,bind_ok,auth.early,call,auth.checked]
  rfl

theorem peer_preserves (op : Peer k s t u) :
    u.control = s.control ∧ u.guards = s.guards ∧ u.quiesce_lock = s.quiesce_lock ∧
    u.gates = s.gates ∧ u.site = s.site := by
  cases op <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- The none-to-some edge selects Step.attach even for an idempotent byte write.
def InstalledSafely (s u : OsState) (h : Hook) : Prop :=
  u.site.mem = Isa.write s.site.mem h.window.start h.window.len h.window.bytes ∧
  ∃ writer, Runnable s writer ∧ s.holding_control writer ∧
    (h.singleThread = true → ∀ t, (s.threads t).alive = true → t = writer) ∧
    (h.quiescentLive = true →
      (h.window.start.toNat = s.patch_lo.val ∧
       h.window.start.toNat + h.window.len = s.patch_hi.val) ∧
      (h.singleThread = false → h.allParked = true ∧ s.holding_quiesce writer ∧
        s.shared.writer_pid = UScalar.cast .Usize s.pid ∧
        s.shared.writer_tid = UScalar.cast .Usize writer) ∧
      ∀ t, (s.threads t).alive = true → t ≠ writer →
        (s.threads t).pc.val < s.patch_lo.val ∨ s.patch_hi.val ≤ (s.threads t).pc.val)

theorem commit_exclusion (trace : MtTrace k sys s) (step : MtStep k sys s u)
    (h : Hook) (before : s.site.live = none) (after : u.site.live = some h) :
    InstalledSafely s u h := by
  have changed : u.site.live ≠ s.site.live := by simp [before,after]
  cases step with
  | peer _ _ op => exact (changed (congrArg World.live (peer_preserves op).2.2.2.2)).elim
  | cleanup _ _ _ _ close => cases close <;> exact (changed rfl).elim
  | dispatch writer a v free allow op =>
    cases op with
    | attach hook cb restored =>
      change some hook = some h at after
      have eq := Option.some.inj after
      subst h
      simp only [AllowedAction] at allow
      split at allow
      · rename_i coop
        obtain ⟨_,multi⟩ := Bool.and_eq_true_iff.mp coop
        obtain ⟨all,auth,matchHook⟩ := allow
        simp at multi
        exact ⟨rfl,writer,free,(exclusion trace).2.2.1 writer auth.owner,by simp [multi],fun _ =>
          ⟨matchHook ▸ auth.window,fun _ => ⟨all,auth.owner,auth.process.trans auth.pid,
            auth.thread.trans auth.me⟩,
           fun t alive peer => (patch_exclusion auth t alive peer).2⟩⟩
      · rename_i ordinary
        obtain ⟨control,single,window⟩ := allow
        refine ⟨rfl,writer,free,control,single,fun live => ?_⟩
        have one : hook.singleThread = true := by simpa [live] using ordinary
        exact ⟨window live,by simp [one],fun t alive peer => (peer (single one t alive)).elim⟩
    | reclaim_quiescent => contradiction
    | _ => exact (changed rfl).elim
  | _ => exact (changed rfl).elim

theorem settle_result {t} (auth : Authorization k sys s t) {C : Type}
    (job : quiesce.Commit C) (c c' : C) (rc : QuiesceOps.Status)
    (call : job.commit c = ok (rc,c')) (r j : Iter) (next : advance r = ok (some r.start,j)) :
    let q := auth.round
    quiesce.Round.settle_loop.body (adapter k) job s.patch_lo s.patch_hi c r q.pid q.me q.sig
      q.deadline q.used q.masked q.escaped s.shared =
      ok (.done (rc,{auth.round with escaped := false},s.shared,c')) :=
  (QuiesceOps.settle_commit (adapter k) job auth.round auth.round s.shared _ _ _ _ _
    _ _ auth.now r j c c' rc true next rfl auth.park auth.unmasked auth.checked auth.clock
    auth.early call auth.checked).2

-- Only the child is running. The claim/poison CAS sees the fork snapshot.
-- No yield, elapsed-time query or futex behavior is needed in either case.
theorem child_lock {S : Type} (trace : MtTrace k sys s) (caller p t : U32)
    (live : (s.threads caller).alive = true) (fresh : p ≠ s.pid) (valid : ValidPid p)
    (held : s.holding_control t) (o : sync.MutexOs S) (x y : S) (d : Usize)
    (load : o.load x = ok (s.control,y))
    (cas : ∀ w claim, ∃ z, o.cas_u64 y s.control w claim = ok (true,z)) :
    let c := s.child caller p
    (s.dirty_scope → ∃ z, sync.lock_ops o x p p d = ok (.Err abi.EBUSY,z) ∧
      MtTrace k sys {c.resetAttempt p with control := sync.POISONED_U64}) ∧
    (¬s.dirty_scope → ∃ w z, sync.lock_ops o x p p d = ok (.Ok (),z) ∧
      MtTrace k sys (c.claimed p w) ∧ (c.claimed p w).holding_control p) := by
  obtain ⟨child,_,_,_,_,_,_,_,decision⟩ := fork_snapshot trace caller p live fresh valid
  have firstAttempt : Attempt (s.child caller p) p 0#usize :=
    ⟨by simp [OsState.child],by unfold sync.MAX_CONTROL_ATTEMPTS; decide⟩
  obtain ⟨wait,dirty,hp,ht,enc⟩ := held_encoding (invariant trace).2.1 held.1
  obtain ⟨v,eq,_,_,_,low,_⟩ := (encode_mutex_spec _ _ wait dirty).2 hp.1 hp.2 ht
  rw [enc] at eq
  simp at eq
  subst v
  have run : Runnable (s.child caller p) p := by
    have nz : p ≠ 0#u32 := by have := valid.1; scalar_tac
    simp [Runnable,OsState.child,live,nz]
  obtain ⟨j,next⟩ := first_next sync.MAX_CONTROL_ATTEMPTS (by unfold sync.MAX_CONTROL_ATTEMPTS; decide)
  have lt : 0#usize < sync.YIELD_LIMIT := by unfold sync.YIELD_LIMIT; decide
  have head {m : sync.MutexStep} := lock_data o x y y p p d s.control (first sync.MAX_CONTROL_ATTEMPTS)
    j none m next load low (ite_eq_left lt)
  obtain ⟨bad,good⟩ := decision t held 0#usize none d
  constructor
  · intro torn
    obtain ⟨z,success⟩ := cas sync.POISONED_U64 false
    refine ⟨z,?_,.next child (.poison p _ _ _ run valid firstAttempt (bad torn))⟩
    have h := head (bad torn)
    unfold first at h
    rw [sync.lock_ops,sync.lock_ops_loop,loop]
    simp! only [h,action,OsState.child,success,bind_ok]
  · intro clean
    obtain ⟨w,_,step⟩ := good clean
    obtain ⟨z,success⟩ := cas w true
    refine ⟨w,z,?_,.next child (.claim p _ _ _ _ run valid firstAttempt step),List.mem_cons_self,rfl⟩
    have h := head step
    unfold first at h
    rw [sync.lock_ops,sync.lock_ops_loop,loop]
    simp! only [h,action,OsState.child,success,bind_ok,ite_true]

-- Reach the abandoned state from a free pair of words, without assuming
-- an existing owner. Every rejected acquisition leaves the input unchanged.
theorem crash_prefix (trace : MtTrace k sys s) (t : U32) (free : Runnable s t)
    (start : (s.threads t).attempts = 0) (control : s.control = 0#u64) (gate : s.quiesce_lock = 0#u32) :
    ∃ a b c, MtStep k sys s a ∧ MtStep k sys a b ∧ MtStep k sys b c ∧ MtTrace k sys c ∧
      (c.threads t).alive = false ∧
      sync.gate_acquire_ops gateOs c.quiesce_lock c.pid = ok (.Err abi.EBUSY,c.quiesce_lock) := by
  have pid := (invariant trace).1
  obtain ⟨w,_,lock⟩ := (mutex_step_safety s.control s.pid t 0#usize none
    sync.CONTROL_TIMEOUT_NS).2.2.1 pid.1 pid.2 free.2.2 control
  let a := s.claimed t w
  have take : MtStep k sys s a := .claim t 0#usize none sync.CONTROL_TIMEOUT_NS w free pid
    ⟨start,by unfold sync.MAX_CONTROL_ATTEMPTS; decide⟩ (by simpa [control] using lock)
  obtain ⟨v,enc,acquire⟩ := (gate_acquire_spec s.quiesce_lock s.pid).2.1 pid.1 pid.2 gate
  have ready : Runnable a t := by
    simpa [a,OsState.claimed,OsState.resetAttempt,OsState.update,Runnable] using free
  let b := a.acquired t v false false 0#usize
  have enter : MtStep k sys a b :=
    .acquire t v false false 0#usize ready ⟨List.mem_cons_self,rfl⟩ pid enc (by
      change sync.gate_acquire s.quiesce_lock s.pid =
        ok (.TryClaim s.quiesce_lock v false false)
      rwa [← gate] at acquire)
  have death := abandoned (.next (.next trace take) enter) t ⟨List.mem_cons_self,rfl⟩
  exact ⟨a,b,_,take,enter,.peer t _ .exit,death⟩

-- Recover both locks in a single fork execution. A dirty parent is
-- excluded here because child_lock proves refusal in that case.
theorem fork_recovery (trace : MtTrace k sys s) (t caller p : U32)
    (held : s.holding_control t) (clean : ¬s.dirty_scope)
    (live : (s.threads caller).alive = true) (fresh : p ≠ s.pid) (valid : ValidPid p)
    (draining : Bool) (parent : sync.encode_owner s.pid false draining = ok (some s.quiesce_lock))
    (b : Shared) (restore : Restored k s.shared.pending_sig
      (cleared {waking s.shared with used := 0#usize} 0) b) :
    ∃ a v y, MtStep k sys (s.child caller p) a ∧ MtStep k sys a v ∧
      MtStep k sys v y ∧ MtTrace k sys y ∧
      y.quiesce_lock = 0#u32 ∧ y.shared.used = 0#usize ∧ y.shared.pending_sig = 0#usize ∧
      y.holding_control p := by
  obtain ⟨child,_,_,_,_,_,_,_,decision⟩ := fork_snapshot trace caller p live fresh valid
  have firstAttempt : Attempt (s.child caller p) p 0#usize :=
    ⟨by simp [OsState.child],by unfold sync.MAX_CONTROL_ATTEMPTS; decide⟩
  obtain ⟨w,_,lock⟩ := (decision t held 0#usize none sync.CONTROL_TIMEOUT_NS).2 clean
  have free : Runnable (s.child caller p) p := by
    have nz : p ≠ 0#u32 := by have := valid.1; scalar_tac
    simp [Runnable,OsState.child,live,nz]
  let a := (s.child caller p).claimed p w
  have take : MtStep k sys (s.child caller p) a :=
    .claim p _ _ _ _ free valid firstAttempt lock
  have ready : Runnable a p := by
    simpa [a,OsState.claimed,OsState.resetAttempt,OsState.update,Runnable] using free
  have pid := (invariant trace).1
  obtain ⟨v,enc,nz,_,owner,_⟩ := (encode_owner_spec _ false draining).2 pid.1 pid.2
  rw [parent] at enc
  simp at enc
  subst v
  obtain ⟨g,code,claim⟩ :=
    (gate_acquire_spec _ p).2.2.2.2 valid.1 valid.2 nz _ owner fresh.symm
  obtain ⟨_,v,y,_,cas,reset,run,zero,used,signal,_,own⟩ :=
    recovery_trace (.next child take) p ready ⟨List.mem_cons_self,rfl⟩ true
      ⟨g,code,claim,rfl⟩ 0#usize _ b (by simp [Drain]; rfl) restore
  exact ⟨a,v,y,take,cas,reset,run,zero,used,signal,own⟩

-- Count the scheduled slices of one handler. Interference can change
-- any other state, including WAKE and the writer's task record.
inductive ParkInterval (k : Kernel) (sys : SystemAssumptions) (t : U32) (i : Usize) :
    OsState → Nat → Prop
  | begin {s : OsState} : MtTrace k sys s → (s.threads t).parked_state = some i →
      (s.threads t).waits = 0 → ParkInterval k sys t i s 0
  | other {s u : OsState} {n} : ParkInterval k sys t i s n → MtStep k sys s u →
      u.threads t = s.threads t → ParkInterval k sys t i u n
  | slice {s : OsState} {n j probe} : ParkInterval k sys t i s n → WaitTest s t i j probe true →
      (result : FutexResult) → ParkInterval k sys t i (s.waitMore t j result) (n+1)

theorem park_bound {t i n} (run : ParkInterval k sys t i s n) :
    MtTrace k sys s ∧ (s.threads t).waits = n ∧ n ≤ sync.PARK_MAX_WAITS.val := by
  induction run with
  | begin trace _ count => exact ⟨trace,count,Nat.zero_le _⟩
  | other _ step same ih => exact ⟨.next ih.1 step,by rw [same,ih.2.1],ih.2.2⟩
  | @slice s n j probe _ test result ih =>
    have eq := ih.2.1.symm.trans test.2.1
    have count : ((s.waitMore t j result).threads t).waits = n+1 := by
      simp [OsState.waitMore,OsState.update,eq]
    exact ⟨.next ih.1 (.peer t _ (.sleep i j probe test result)),count,
      count ▸ (wait_progress test result).1⟩

end inline_hook_core.Multi
