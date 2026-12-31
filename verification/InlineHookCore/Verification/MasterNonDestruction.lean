import InlineHookCore.Verification.Multithread
import InlineHookCore.Verification.HookOps
import InlineHookCore.Verification.QuiesceOps
import InlineHookCore.Verification.Probes
import InlineHookCore.Isa.StackArgsRefinement
import InlineHookCore.Verification.OsOps
import InlineHookCore.Verification.Quiesce
import InlineHookCore.Verification.Live
import InlineHookCore.Verification.RuntimeOrder
import InlineHookCore.Verification.Boundary
import InlineHookCore.Verification.WeakMemory
import InlineHookCore.Verification.Registry
import InlineHookCore.Verification.Pages
import InlineHookCore.Verification.Landing
import InlineHookCore.Isa.EndToEnd
import InlineHookCore.Isa.PublicIsaRefinement

namespace inline_hook_core
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

theorem duplicate_refused (r : registry.Registry) (t g k : Usize) (e : registry.Entry)
    (bound : k.val < registry.CAPACITY.val) (occupied : Array.index_usize r.slots k = ok e)
    (conflict : registry.conflicts e t g = ok true) (idx id : Usize) :
    registry.Registry.plan r t g ≠ ok (.Ok (idx,id)) := by
  intro success
  have h := (plan_sound _ _ _ _ _ success).2.2 k e bound occupied
  rw [conflict] at h
  simp at h

open Isa X86_64

-- Includes the complete non-control, non-RIP sequential class of the
-- interpreter. Equal raw windows do not imply membership in this class.
def plainCopy (op : Op) : Bool :=
  match op with
  | .rip .. => false
  | _ => sequential op

theorem verbatim (s : State) (dst : Addr) (b : Bytes) (n : Nat) (op : Op)
    (decodeOK : decode b = (n,op)) (plain : plainCopy op)
    (ready : s.halted = false) (safe : s.fault = false) :
    let t := step s b
    step {s with rip := dst} b = {t with rip := dst + BitVec.ofNat 64 n} ∧
      t.rip = s.rip + BitVec.ofNat 64 n := by
  have linear : sequential op := by
    cases op <;> first | exact plain | cases plain
  let a := s.rip + BitVec.ofNat 64 n
  let z := dst + BitVec.ofNat 64 n
  have same : rebaseOp a z id op = op := by
    cases op <;> first | rfl | cases plain
  have h := sequential_effect (withIP s dst) s.rip a z op id linear
  rw [same] at h
  have running : (s.halted || s.fault) = false := by simp [ready,safe]
  simp only [step,decodeOK,running,Bool.false_eq_true,ite_false]
  exact ⟨h.1,h.2.2.2⟩

-- FF D0 uses no explicit PC-relative operand but the pushed link is observable.
theorem copied_call_differs (s : State) (a z : Addr) (different : a ≠ z) :
    (execute s (.indirectReg true 0) a).mem ≠ (execute s (.indirectReg true 0) z).mem := by
  intro eq
  have h := congrArg (fun m => Isa.read m (s.gpr 4 - 8) 8) eq
  simp only [execute,ite_true,push,put,Isa.roundtrip] at h
  exact different h

end inline_hook_core

open inline_hook_core CoreModels Aeneas Isa WeakMemory
open Aeneas.Std hiding namespace core alloc
open RustM

namespace Installation

def Exact (m m' : Memory) (w : PatchWindow) (data : BitVec (w.len * 8)) :=
  Isa.read m' w.start w.len = data ∧
  ∀ x : Addr, x.toNat < w.start.toNat ∨ w.start.toNat+w.len ≤ x.toNat → m' x = m x

theorem footprint (m : Memory) (w : PatchWindow) (data : BitVec (w.len * 8)) :
    Exact m (Isa.write m w.start w.len data) w data := by
  have fit := w.fits
  refine ⟨read_after_write _ _ _ _ (by omega),?_⟩
  intro x outside
  apply unchanged
  have a := w.start.isLt
  have b := x.isLt
  rw [BitVec.toNat_sub]
  omega

def Permissions (h : Hook) (restore : Bool) :=
  abi.RW &&& 4#usize = 0#usize ∧ abi.RX &&& 2#usize = 0#usize ∧
  (h.got = 0#usize → abi.text_write h.plan.live restore =
    ok (if h.plan.live then 7#usize else 3#usize))

theorem permissions (h : Hook) (restore : Bool) : Permissions h restore := by
  obtain ⟨a,b,c⟩ := text_wx h.plan.live restore
  exact ⟨b,c,fun _ => a⟩

theorem shadow_gate {sys : SystemAssumptions} {h cb} (check : Allowed sys h cb) :
    sys.shadow h.id.val → cb = 0 := by
  intro active
  rcases check with off|accepted
  · exact off
  obtain ⟨rc,bit⟩ := sys.kernel _ active
  rw [rc,shadow_status _ bit] at accepted
  simp at accepted

theorem window_bound {sys : SystemAssumptions} {h : Hook} (build : Built sys h) : h.window.len ≤ 32 := by
  cases build with
  | intel _ _ _ _ _ _ _ emit _ len _ _ => rw [len]; exact (intel_with_summary _ _ _ _ _ _ _ _ _ emit).1.1.1
  | arm _ _ _ _ _ _ emit _ len _ => rw [len,(arm_backup _ _ _ _ _ _ _ emit).1]; decide
  | slot _ _ len => rw [len]; decide

-- Both architectures need exclusion and a masked writer for the fallback.
def LiveSafe (sys : SystemAssumptions) (h : Hook) :=
  h.got = 0#usize → h.plan.live = true → h.quiescentLive = true →
    (h.singleThread = true ∨ h.allParked = true) ∧ h.signalsMasked = true ∧
    CompleteSnapshot sys h ∧
    (∀ t, sys.liveThread h.id.val t → t ≠ 0 →
      ∃ pc, (t,pc) ∈ h.savedPCs ∧ sys.parkedPC h.id.val t = some pc ∧
        (pc.val < h.window.start.toNat ∨ h.window.start.toNat + h.window.len ≤ pc.val)) ∧
    sys.noForeignExecutor h ∧ sys.noSuspendedPatchPC h

theorem live_safe {sys : SystemAssumptions} {h : Hook} (build : Built sys h)
    (quietCaller : h.quiescentLive = true → sys.noForeignExecutor h ∧ sys.noSuspendedPatchPC h) :
    LiveSafe sys h := by
  intro text live quiet
  have checked : QuietWindow sys h := by
    cases build with
    | intel _ _ _ _ _ _ _ _ _ _ q _ => exact q
    | arm _ _ _ _ _ _ _ _ _ q => exact q
    | slot nonzero _ _ => exact False.elim (nonzero text)
  obtain ⟨gate, snapshot, pcs⟩ := checked quiet
  have accepted := (live_quiescence _ _ _).mp gate
  simp [live] at accepted
  refine ⟨accepted.1, accepted.2, snapshot, ?_, quietCaller quiet⟩
  intro t alive sibling
  obtain ⟨_,_,_,coverage,saved⟩ := snapshot
  obtain ⟨⟨tid,pc⟩, mem, eq⟩ := List.mem_map.mp ((coverage t).mpr ⟨alive,sibling⟩)
  change tid = t at eq
  subst tid
  refine ⟨pc, mem, saved t pc mem, ?_⟩
  obtain ⟨lo,hi,start,stop,outside⟩ := pcs t pc mem
  simpa [start,stop] using (pc_outside _ _ _).mp outside

-- The actual emitted atomic window contains one decoded instruction and fits
-- a qword. Its containing store preserves every neighboring byte.
def AtomicSafe (h : Hook) :=
  h.arm = false → h.got = 0#usize → h.plan.live = true →
  h.plan.hotpatch = false → h.quiescentLive = false →
  ∃ atPC : Usize, h.window.start.toNat = atPC.val ∧
  5 ≤ h.window.len ∧ h.window.len ≤ 8 ∧
  (atPC &&& 7#usize).val + h.window.len ≤ 8 ∧
  (∃ src skip input i, patch.landing src = ok (.Ok skip) ∧
    window src skip (if skip = 0#usize then 32#usize else 28#usize) = ok (.Ok input) ∧ x86.decode input = ok (.Ok i) ∧
    i.len.val = h.window.len) ∧
  ∀ (orig out : U64) (rel : U32) (shift len : Usize),
    shift = atPC &&& 7#usize → len.val = h.window.len →
    patch.atomic_qword orig shift len rel = ok (.Ok out) →
    ∀ j : Nat, j < 8 → j < shift.val ∨ shift.val + len.val ≤ j →
      out.bv.extractLsb' (8*j) 8 = orig.bv.extractLsb' (8*j) 8

theorem atomic_safe {sys : SystemAssumptions} {h : Hook} (build : Built sys h) : AtomicSafe h := by
  intro intel text live hot quiet
  cases build with
  | intel src pad body out p arch got emit atPC len checked padding =>
    have empty : pad.length = 0 := by simpa [hot] using padding
    have plan : patch.intel src pad h.target true h.code body = ok (.Ok p,out) := by
      cases ow : h.overwriteLanding <;> simpa [live,quiet,ow,patch.intel,patch.intel_with,patch.intel_skip] using emit
    obtain ⟨skip,input,i,landing,bytes,decoded,_,size,lo,hi,fit⟩ :=
      (intel_summary _ _ _ _ _ _ _ _ plan).2 rfl empty
    refine ⟨p.at,atPC,by simpa [len] using lo,by simpa [len] using hi,?_,?_,?_⟩
    · simpa [len] using fit
    · exact ⟨src,skip,input,i,landing,bytes,decoded,by simp [len,size]⟩
    · intro orig result rel shift length _ _ written j bound outside
      exact AtomicQword.atomic_untouched_byte orig result rel shift length written j bound outside
  | arm _ _ _ _ arch _ _ _ _ _ => simp_all
  | slot nonzero _ _ => exact False.elim (nonzero text)

-- Locate the actual write and last maintenance instruction in the
-- execution log, allowing an arbitrary prefix and suffix.
def Maintenance (l : Log) (h : Hook) (c : Cell) (a n value : Nat) :=
  let ops := flush 0 c a (a+n) h.platform
  Maintained 0 c a (a+n) ops h.platform ∧
  ∃ pre post : Log, l = pre ++ [⟨0,.write,c,value⟩] ++ ops ++ post ∧
    (graph l).icache (pre.length+1,c) (pre.length+1+ops.length,c)

theorem maintenance {l : Log} (order : FetchOrder (graph l)) (h : Hook) (c : Cell)
    (a n value : Nat) (pre post : Log)
    (eq : l = pre ++ [⟨0,.write,c,value⟩] ++ flush 0 c a (a+n) h.platform ++ post) :
    Maintenance l h c a n value := by
  refine ⟨order.coverage _ _ _ _ _,pre,post,eq,?_⟩
  have last : ∃ (es : Log) (k : Kind) (v : Nat),
      flush 0 c a (a+n) h.platform = es ++ [⟨0,k,c,v⟩] ∧
      (k = .isb ∨ k = .cpuid ∨ k = .invalidate) := by
    cases h.platform with
    | linuxIntel => exact ⟨[⟨0,.mfence,c,0⟩],_,_,rfl,.inr (.inl rfl)⟩
    | darwin => exact ⟨[],_,_,rfl,.inr (.inr rfl)⟩
    | linuxArm ctr d i stride dp ip =>
      refine ⟨(lines a (a+n) d.val dp).map (fun q => ⟨0,.dcCvau,c,q⟩) ++
        [⟨0,.dsbIsh,c,0⟩] ++ (lines a (a+n) i.val ip).map (fun q => ⟨0,.icIvau,c,q⟩) ++
        [⟨0,.dsbIsh,c,0⟩],.isb,0,?_,.inl rfl⟩
      simp [flush,List.append_assoc]
  obtain ⟨es,k,v,fin,kind⟩ := last
  rw [fin] at eq ⊢
  let prior := pre ++ [Event.mk 0 .write c value] ++ es
  have loc : event l (prior.length+1,c) = ⟨0,k,c,v⟩ := by
    have e : l = prior ++ ⟨0,k,c,v⟩ :: post := by simp [eq,prior,List.append_assoc]
    simp [e,event]
  have lt : pre.length + 1 < prior.length+1 := by simp [prior]
  rw [show pre.length+1+(es ++ [Event.mk 0 k c v]).length = prior.length+1 by
    simp [prior,Nat.add_assoc]; omega]
  refine ⟨lt,(prior.length+1,c),lt,le_rfl,?_⟩
  rw [loc]
  exact kind

def WindowSafe (sys : SystemAssumptions) (h : Hook) :=
  h.window.start.toNat + h.window.len < 2^UScalarTy.Usize.numBits ∧
  ∀ pc, OS.Active sys.execLo sys.execHi pc →
    ¬ OS.pageSpan h.window.start.toNat h.window.len h.page pc

theorem window_safe {sys h} (gate : WindowGate sys h) : WindowSafe sys h := by
  obtain ⟨x,n,page,hx,hn,hp,passed⟩ := gate
  unfold WindowSafe
  rw [←hx,←hn,←hp]
  exact OS.page_disjoint passed

def Installed (sys : SystemAssumptions) (s u : World) (h : Hook) (cb : Nat) (restored : Bool) :=
  Exact s.mem u.mem h.window h.window.bytes ∧
  Isa.read s.mem h.window.start h.window.len = h.window.saved ∧ h.window.len ≤ 32 ∧
  lifecycle.permitted (h.flags &&& 7#u64) (decide (h.got ≠ 0#usize)) h.arm = ok true ∧
  lifecycle.published true restored = ok (.Some (if restored then .Enabled else .Disabled)) ∧
  (sys.shadow h.id.val → cb = 0) ∧ Permissions h false ∧
  Maintenance u.log h .code h.code.val h.page h.code.val ∧
  (h.got = 0#usize → Maintenance u.log h .text h.window.start.toNat h.window.len h.window.bytes.toNat) ∧
  h.idx.val < registry.CAPACITY.val ∧ (UScalar.cast .U16 h.idx).val = h.idx.val ∧
  h.id.val = s.reg.epoch.val+1 ∧
  (∀ (k : Usize) e, k.val < registry.CAPACITY.val → Array.index_usize s.reg.slots k = ok e →
    registry.conflicts e h.target h.got = ok false) ∧
  (∃ i : Usize, u.reg.slots.val = s.reg.slots.val.set i.val ⟨h.ptr,h.target,h.got,h.id⟩) ∧
  current u.log .site = h.ptr.val ∧ current u.log .metadata = h.target.val ∧ LiveSafe sys h ∧ AtomicSafe h ∧ WindowSafe sys h

def SavedLink (pc : Usize) (q : Saved pc) :=
  q.n.val < 22 ∧ q.d.val = q.n.val + 1 ∧
  return_stack.release_step q.d = ok (.Some q.n) ∧
  q.after.saving = q.before.saving ∧
  192 + 2*q.n.val < return_stack.SAVE_GUARD.val ∧ 416 + 8*q.n.val + 8 ≤ return_stack.TLS_SIZE.val ∧
  ops.reserve_leave_ops q.before q.n q.site q.sp pc (q.carrier,q.bias) = ok (some q.d,q.after) ∧
  (∃ stored, return_stack.pop_destination stored (some q.bias) 0#usize = ok pc ∧
    ∀ stack tls, (stack = true ∨ tls = true) →
      ops.pop_ops q.after q.d q.sp q.sp tls (some stack) (some stack) =
        ok (some (⟨q.site,q.sp,stored,q.carrier⟩,true,stack)) ∧
      Resume stack q.sp stored q.bias pc) ∧
  ∀ now, ∃ stored,
    q.after.top q.d now true true = ok (.Some (⟨q.site,q.sp,stored,q.carrier⟩,true)) ∧
    core.num.Usize.wrapping_add stored q.bias = ok pc

theorem saved_link (pc : Usize) (q : Saved pc) : SavedLink pc q := by
  obtain ⟨small,inc,pop⟩ := Retention.drain _ _ q.push
  have bound := save_bounds _ _ _ _ _ _ _ _ q.saved
  obtain ⟨reserve,resume⟩ := rust_return _ _ _ _ _ _ _ _ _ q.push q.saved
  refine ⟨small,inc,pop,bound.2,?_,?_,reserve,resume,fun now =>
    Retention.saved_return _ _ _ _ _ _ _ _ _ now q.push q.saved⟩
  all_goals simp [return_stack.SAVE_GUARD,return_stack.TLS_SIZE]; omega

open X86Dispatcher in
def IntelFrame (sp : Addr) :=
  (2767 ≤ sp.toNat → saveBase sp &&& 15 = 0) ∧
  tlsLayout.1 = return_stack.TLS_SIZE.val ∧
  (∀ busy fx resume, restored busy fx ((route busy fx resume).foldl trace {}) = true) ∧
  ∀ leave intOnly replace pending, (leave && (replace || pending)) = false →
    (pending && replace) = false →
    let ops := scan (quick leave intOnly) 64
    CallFrame.preserved ((ops.map Prod.snd).foldl (runOp leave intOnly replace pending)
      (CallFrame.initial false leave)) false leave intOnly replace pending = true

open AArch64Dispatcher in
def ArmFrame (sp : Addr) :=
  (sp &&& 15 = 0 → (sp - 800) &&& 15 = 0) ∧
  tlsLayout.1 = return_stack.TLS_SIZE.val ∧
  preserved (((returnCode.map AArch64.decode).take 4 ++ entryCode.map AArch64.decode ++
    overrideCode.map AArch64.decode).foldl trace {}) = true ∧
  ∀ leave intOnly replace pending, (leave && (replace || pending)) = false →
    (pending && replace) = false →
    CallFrame.preserved (((quick leave intOnly).map AArch64.decode).foldl
      (runOp leave intOnly replace pending) (CallFrame.initial true leave))
      true leave intOnly replace pending = true

theorem intel_frame (sp : Addr) : IntelFrame sp := by
  refine ⟨?_,by simp [X86Dispatcher.tlsLayout,return_stack.TLS_SIZE],X86Dispatcher.frame_round_trip,fun a b c d e f =>
    (X86Dispatcher.quick_preservation a b c d e f).2⟩
  intro room
  obtain ⟨eq,_,aligned,_⟩ := X86Dispatcher.call_alignment sp room
  rwa [←eq]

theorem arm_frame (sp : Addr) : ArmFrame sp := by
  refine ⟨?_,by simp [AArch64Dispatcher.tlsLayout,return_stack.TLS_SIZE],AArch64Dispatcher.frame_round_trip,AArch64Dispatcher.quick_preservation⟩
  intro aligned
  obtain ⟨eq,ok⟩ := AArch64Dispatcher.call_alignment sp aligned
  rwa [←eq]

end Installation

open Installation

-- Read events in an emitted block keep their source through every suffix.
theorem sample (l pre post : Log) (e : Event) :
    (graph (l ++ (pre ++ e::post))).input (l.length+pre.length+1,e.loc) =
      replay e.loc (current l e.loc) pre := by
  rw [← List.append_assoc,← List.length_append,observed,append_current]

def SafeStep (sys : SystemAssumptions) (s u : World) : Action → Prop
  | .install h cb restored => Installed sys s u h cb restored
  | .rejected written restored => written = false ∧ u.mem = s.mem ∧ u.live = s.live ∧
      lifecycle.published written restored = ok .None
  | .toggle h cb => (sys.shadow h.id.val → cb = 0) ∧ current u.log .leave = cb ∧
      u.pins = s.pins
  | .enable => current u.log .enabled = 1 ∧ u.live = s.live ∧ u.pins = s.pins
  | .disable => current u.log .enabled = 2 ∧ u.live = s.live ∧ u.pins = s.pins
  | .enter t v g => v = 1#usize ∧ g = 0#usize ∧ current u.log (.guard t) = 1 ∧
      current u.log .active = current s.log .active + 1
  | .callback t _ => u.mem = s.mem ∧ current s.log (.guard t) = 1 ∧
      ∀ v : Usize, return_stack.enter v 1#usize ≠ ok true
  | .reserve pc q => SavedLink pc q ∧ u.pins.length = s.pins.length
  | .overflow n => return_stack.reserve_step n = ok .None ∧ u.pins = s.pins
  | .leave p q =>
      u.mem = s.mem ∧ SavedLink p.link q ∧ p ∈ s.pins ∧ s.live ≠ none ∧
      (graph u.log).input (s.log.length+3,.site) = p.ptr.val ∧
      (graph u.log).input (s.log.length+4,.metadata) = current s.log .metadata ∧
      (graph u.log).input (s.log.length+5,.leave) = current s.log .leave ∧
      current u.log .active + 1 = current s.log .active
  | .finish => current u.log .active + 1 = current s.log .active
  | .reclaim h n =>
      (∃ w, sw (graph u.log) w (s.log.length+2,.active) ∧ (graph u.log).val w = 0) ∧
      n.val = 0 ∧ s.pins = [] ∧ sys.outsideCount h.id.val = 0 ∧ u.live = none ∧
      Exact s.mem u.mem h.window h.window.saved ∧ Permissions h true ∧ WindowSafe sys h ∧
      (h.got = 0#usize → Maintenance u.log h .text h.window.start.toNat h.window.len h.window.saved.toNat)
  | .signal a b => Interleaving.protects a b ∧ u.pins = s.pins
  | .fork a => u.pins = s.pins ∧ ∀ ops : List Interleaving.Action,
      ops.foldl Interleaving.step (Interleaving.ForkClone a) =
        Interleaving.ForkClone (ops.foldl Interleaving.step a)
  | .intel x y n => x.mem = s.mem ∧ X86_64.steps x n = y ∧ IntelFrame (x.gpr 4) ∧
      StackArgs.Protection StackArgs.x86Machine StackArgs.intelBounds x y n
  | .arm x y n => x.mem = s.mem ∧ AArch64.steps x n = y ∧ ArmFrame x.sp ∧
      StackArgs.Protection StackArgs.armMachine StackArgs.armBounds x y n
  | .lookup m dynamic sought => u.mem = s.mem ∧ ∀ slot,
      (elf.loaded.Image.find m dynamic sought = ok (.Ok slot) → Found m dynamic sought slot) ∧
      (¬ Found m dynamic sought slot → elf.loaded.Image.find m dynamic sought ≠ ok (.Ok slot))

set_option maxHeartbeats 3000000 in
theorem safe_step {sys xs s a u} (run : Trace sys xs s) (op : Step sys s a u) :
    SafeStep sys s u a := by
  have inv := return_sites_pinned run
  have next := step_pinned inv op
  have visible := switch_visibility (Trace.next run op)
  have cache := (trace_to_graph (Trace.next run op)).2.2.2.2.2
  cases op with
  | attach h cb restored r free ptr plan build check quietCaller slot reserve backup gate =>
    obtain ⟨idx,id,unique⟩ := plan_sound _ _ _ _ _ slot
    obtain ⟨site,metadata,_⟩ := next.2.1 h rfl
    refine ⟨footprint _ _ _,backup,window_bound build,plan_allowed _ _ _ _ _ plan,?_,
      shadow_gate check,permissions _ _,?_,?_,idx,HookOps.site_index _ idx,id,unique,
      reserve_update _ _ _ _ _ _ reserve,site,metadata,live_safe build quietCaller,atomic_safe build,window_safe gate⟩
    · cases restored <;> simp [lifecycle.published]
    · apply maintenance cache _ _ _ _ _
        (s.log ++ [⟨0,.write,.metadata,h.target.val⟩,⟨0,.stlr,.leave,cb⟩,⟨0,.stlr,.active,0⟩])
        ([⟨0,.stlr,.site,h.ptr.val⟩] ++ (if h.got = 0#usize then [] else [⟨0,.stlr,.enabled,1⟩]) ++
          WeakMemory.change h false ++ [⟨0,.stlr,.enabled,if restored then 1 else 2⟩])
      simp [World.emit,publish,List.append_assoc]
    · intro got
      apply maintenance cache _ _ _ _ _
        (s.log ++ [⟨0,.write,.metadata,h.target.val⟩,⟨0,.stlr,.leave,cb⟩,⟨0,.stlr,.active,0⟩,
          ⟨0,.write,.code,h.code.val⟩] ++ flush 0 .code h.code.val (h.code.val+h.page) h.platform ++
          [⟨0,.stlr,.site,h.ptr.val⟩]) [⟨0,.stlr,.enabled,if restored then 1 else 2⟩]
      simp [World.emit,publish,WeakMemory.change,got,List.append_assoc]
  | reject w written restored result =>
    have noWrite : written = false := by
      cases written <;> cases restored <;> simp_all [lifecycle.published]
    exact ⟨noWrite,by simp [noWrite],rfl,result⟩
  | switch h cb _ check =>
    exact ⟨shadow_gate check,by simp [World.emit,commit,Writes],rfl⟩
  | toggle_disable | toggle_enable =>
    exact ⟨by simp [World.emit,append_current,replay,Writes],rfl,rfl⟩
  | dispatch_enter p h v g live owner fresh en guard restart accept =>
    obtain ⟨state,free⟩ := (no_reentry _ _).mp accept
    refine ⟨state,free,?_,?_⟩ <;> simp [World.emit,append_current,replay,Writes]
  | invoke_callback p cb _ _ guard contract =>
    refine ⟨sys.abi _ _ _ contract,guard,?_⟩
    intro v yes
    have bad := ((no_reentry _ _).mp yes).2
    simp at bad
  | save p xs ys q pending pins =>
    exact ⟨saved_link _ _,by simp [pins]⟩
  | overflow p n held depth full => exact ⟨stack_full n full,rfl⟩
  | finish p xs ys pins =>
    unfold SafeStep
    rw [next.1,inv.1,pins]
    simp [Nat.add_assoc]
  | dispatch_leave p xs ys q pins _ _ _ contract =>
    have hold : p ∈ s.pins := by simp [pins]
    obtain ⟨site,live⟩ := inv.2.2 p hold
    let pre : Log := [⟨p.tid,.rmw,.guard p.tid,1⟩,⟨p.tid,.ldar,.depth p.tid,0⟩]
    let acq : Event := ⟨p.tid,.ldar,.site,0⟩
    let rd : Event := ⟨p.tid,.read,.metadata,0⟩
    let cb : Event := ⟨p.tid,.ldar,.leave,0⟩
    let tail : Log := [⟨p.tid,.invoke,.leave,current s.log .leave⟩,⟨p.tid,.rmw,.depth p.tid,q.n.val⟩,
      ⟨p.tid,.rmw,.active,current s.log .active-1⟩,⟨p.tid,.stlr,.guard p.tid,0⟩]
    refine ⟨?_,saved_link _ _,hold,live,?_,?_,?_,?_⟩
    · by_cases off : current s.log .leave = 0
      · exact ite_eq_left off
      · exact (ite_eq_right off).trans (sys.abi _ _ _ (contract off))
    · exact (sample s.log pre (rd::cb::tail) acq).trans site.symm
    · exact sample s.log (pre++[acq]) (cb::tail) rd
    · exact sample s.log (pre++[acq,rd]) tail cb
    · rw [next.1,inv.1,pins]
      simp [Nat.add_assoc]
  | reclaim_quiescent h n r live quiet disabled count check _ gate =>
    have zero := Retention.reclaim_zero n check
    refine ⟨?_,zero,inv.drained count check,sys.caller _ quiet,rfl,
      footprint _ _ _,permissions _ _,window_safe gate,?_⟩
    · obtain ⟨w,sync,val,_⟩ := visible (s.log.length+2,.active) (.inr (.inr (.inr rfl)))
        (by simp [graph,World.emit,event])
      refine ⟨w,sync,val.symm.trans ?_⟩
      exact (sample s.log [⟨0,.ldar,.enabled,0⟩] (WeakMemory.change h true ++ [⟨0,.stlr,.enabled,3⟩])
        ⟨0,.ldar,.active,0⟩).trans (count.symm.trans zero)
    · intro got
      apply maintenance cache _ _ _ _ _
        (s.log ++ [⟨0,.ldar,.enabled,0⟩,⟨0,.ldar,.active,0⟩]) [⟨0,.stlr,.enabled,3⟩]
      simp [World.emit,WeakMemory.change,got,List.append_assoc]
  | async_signal _ a b _ _ signal => exact ⟨Interleaving.signal_safe signal,rfl⟩
  | fork_clone t a => exact ⟨rfl,Interleaving.clone_commutes a⟩
  | intel h t n x u _ _ sync mem exec =>
    have steps := PublicIsa.Intel.stream n x u exec
    exact ⟨mem.trans (sys.cpu _ _ _ sync),steps,intel_frame _,steps ▸ StackArgs.intel_protection x n⟩
  | arm h t n x u _ _ sync mem exec =>
    have steps := PublicIsa.Arm.stream n x u exec
    exact ⟨mem.trans (sys.cpu _ _ _ sync),steps,arm_frame _,steps ▸ StackArgs.arm_protection x n⟩
  | lookup m dynamic sought =>
    exact ⟨rfl,fun _ => ⟨loaded_find _ _ _ _,fun no yes => no (loaded_find _ _ _ _ yes)⟩⟩

-- Supply the actual public run to the same Step.arm consumed by safe_step.
theorem arm_frame_trace {sys xs w} (past : Trace sys xs w) (h : Hook) (t : ThreadId)
    (x : AArch64.State) (live : w.live = some h) (arch : h.arm = true)
    (sync : sys.synchronized t h.id.val) (mem : x.mem = sys.cpuFetch t h.id.val w.mem)
    (e : StackArgs.Entry) (a b c d : Slice U8)
    (old : StackArgs.RefinesArm e (StackArgs.init 0#usize) x) (ready : x.fault = false)
    (aligned : PublicArm.CheckSPAlignment x) (code : StackArgs.ArmFrameCode x a b c d) :
    let y := AArch64.steps x 4
    let u := w.emit [⟨t,.fetch,.text,0⟩]
    Trace sys ((w,.arm x y 4,u)::xs) u ∧ SafeStep sys w u (.arm x y 4) := by
  have run := StackArgs.arm_frame_run e x a b c d old ready aligned code
  have op := Step.arm h t 4 x (AArch64.steps x 4) live arch sync mem run.1
  exact ⟨.next past op,safe_step past op⟩

theorem Installation.endbr64_window (src pad : Slice U8) (target : Usize) (live overwrite : Bool)
    (p : patch.Patch) (empty : pad.length = 0) (present : patch.has_endbr64 src = ok true)
    (plan : IntelBackup src pad target live overwrite p) :
    let off := if overwrite = true ∧ live = false then 0 else 4
    p.at.val = target.val + off ∧ p.saved.val.take p.len.val = (src.val.drop off).take p.len.val := by
  obtain ⟨skip,input,pc,dst,b,hs,addr,hw,valid,_,len,saved,_⟩ := plan
  have whereAt := ThreadStatus.endbr64_skip src pad live overwrite skip present hs
  have off : skip.val = if overwrite = true ∧ live = false then 0 else 4 := by
    simp only [empty, and_true] at whereAt
    split at whereAt <;> simp_all
  dsimp only
  rw [← off,addr empty,saved]
  have bytes := window_contents _ _ _ _ hw
  have fits : b.consumed.val ≤ (if skip = 0#usize then 32#usize else 28#usize).val := by
    have := (validator_bounds _ _ _ _ valid).2.1
    scalar_tac
  have nil : pad.val = [] := List.length_eq_zero_iff.mp empty
  simp [nil,bytes.2.2,len,List.take_take,Nat.min_eq_left fits]

def ShortTargetGuarantees : Prop :=
  (type_of% hotpatch_shape) ∧
  (type_of% hotpatch_rejects_popf) ∧
  (type_of% hotpatch_rejects_prefixed_popf) ∧
  (type_of% hotpatch_plan) ∧
  (type_of% Live.hotpatch_publication) ∧
  (type_of% Relocation.hotpatch_routes) ∧
  (type_of% installed_hotpatch) ∧
  (type_of% intel_guard_failure) ∧
  (type_of% inbound_rejected) ∧
  (type_of% validation_rejected) ∧
  (type_of% Flow.Runtime.scan_before_emit) ∧
  (type_of% Flow.Runtime.hotpatch_store) ∧
  (∀ machine live quiet hot got tried,
    lifecycle.can_overwrite_landing machine live quiet hot got tried = ok true ↔
      machine = 62#u16 ∧ got = false ∧ hot = false ∧ tried = false ∧
        (live = false ∨ quiet = true)) ∧
  (∀ s, patch.has_endbr64 s = ok true → s.val.take 4 = [243#u8,15#u8,30#u8,250#u8]) ∧
  (∀ s pad live overwrite skip, patch.has_endbr64 s = ok true →
    patch.intel_skip s pad live overwrite = ok (.Ok skip) →
    if overwrite = true ∧ live = false ∧ pad.length = 0 then skip = 0#usize else skip = 4#usize) ∧
  (∀ src pad body out target base live overwrite p,
    patch.intel_with src pad target live overwrite base body = ok (.Ok p,out) →
    IntelBackup src pad target live overwrite p) ∧
  (∀ (src pad : Slice U8) target live overwrite p, pad.length = 0 → patch.has_endbr64 src = ok true →
    IntelBackup src pad target live overwrite p →
    let off := if overwrite = true ∧ live = false then 0 else 4
    p.at.val = target.val + off ∧ p.saved.val.take p.len.val = (src.val.drop off).take p.len.val) ∧
  (∀ s, maps.ibt_active s = ok true → s.val.take 20 = ThreadStatus.features.val ∧ ThreadStatus.Token s) ∧
  Flow.Runtime.LandingRetry Flow.Runtime.ops_synthesize_ops ∧
  Flow.Runtime.IbtScan

theorem Installation.short_target_guarantees : ShortTargetGuarantees :=
  ⟨hotpatch_shape, hotpatch_rejects_popf, hotpatch_rejects_prefixed_popf, hotpatch_plan,
   Live.hotpatch_publication, Relocation.hotpatch_routes, installed_hotpatch,
   intel_guard_failure, inbound_rejected, validation_rejected,
   Flow.Runtime.scan_before_emit, Flow.Runtime.hotpatch_store,
   can_overwrite_landing_spec, ThreadStatus.has_endbr64_bytes, ThreadStatus.endbr64_skip,
   fun _ _ _ _ _ _ _ _ _ h => (intel_with_summary _ _ _ _ _ _ _ _ _ h).2.1,
   Installation.endbr64_window, ThreadStatus.ibt_active_spec,
   Flow.Runtime.ibt_before_overwrite, Flow.Runtime.ibt_read_error⟩

namespace Flow.Runtime

def PathGuarantees : Prop :=
  ExactEvents supportEvents ∧ Restricted supportEvents [] hostCalls ∧
  ExactEvents pureEvents ∧ Restricted pureEvents [] ("InlineAsm" :: "Indirect" :: hostCalls) ∧
  ExactEvents parkEvents ∧
  ExactEvents dispatchEvents ∧
  Restricted dispatchEvents [] hostCalls ∧
  ExactEvents parkHelpers ∧
  ExactEvents parkWrapperEvents ∧
  ExactEvents rawEvents ∧
  ParkClosure ∧
  ExactEvents lockEvents ∧
  (Restricted lockEvents lockCalls [] ∧
    Selects lockCalls ["Sys::Pid", "Sys::Tid", "Sys::Clock", "Sys::Futex", "Sys::Yield"]) ∧
  ExactEvents leaveEvents ∧
  (Restricted leaveEvents ["verihook::sys::os::check_leave"] ["verihook::sys::change"] ∧
    Selects ["verihook::sys::os::check_leave"] ["Sys::Shadow"]) ∧
  ExactEvents toggleEvents ∧
  ExactEvents pointerEvents ∧
  Restricted pointerEvents pointerCalls [] ∧
  ExactEvents gotEvents ∧
  Restricted gotEvents [] [] ∧
  ExactEvents heavyEvents ∧
  ExactEvents linuxEvents ∧
  ExactEvents quiesceEvents ∧
  ExactEvents darwinEvents ∧
  DarwinSymbolsChecked ∧
  (LinuxNumbers ∧ RawDispatch os_syscall ∧ RawDispatch os_syscall_2) ∧
  AssemblyChecked ∧
  LinuxSitesChecked ∧
  (type_of% hook_toggle_arguments) ∧
  (type_of% restore_arguments) ∧
  (type_of% publication_sites) ∧
  (type_of% validate_before_protect) ∧
  (type_of% protect_before_atomic) ∧
  (type_of% protect_before_atomic32) ∧
  (type_of% protect_before_atomic16) ∧
  (type_of% protect_before_copy) ∧
  (type_of% flush_before_rx) ∧
  (type_of% validate_before_protect_2) ∧
  (type_of% protect_before_atomic_2) ∧
  (type_of% protect_before_atomic32_2) ∧
  (type_of% protect_before_atomic16_2) ∧
  (type_of% protect_before_copy_2) ∧
  (type_of% flush_before_rx_2) ∧
  (type_of% mutex_step_before_claim_cas) ∧
  (type_of% mutex_step_before_poison_cas) ∧
  (type_of% mutex_step_before_waiters_cas) ∧
  (type_of% mutex_step_before_yield) ∧
  (type_of% mutex_step_before_futex) ∧
  (type_of% mutex_step_before_futex_err_yield) ∧
  (type_of% gate_acquire_before_cas) ∧
  (type_of% gate_release_before_store) ∧
  (type_of% needs_wake_before_futex_wake) ∧
  (type_of% poll_bound_before_yield) ∧
  (type_of% read_before_feed) ∧
  (type_of% push_before_visit) ∧
  (type_of% validate_before_return) ∧
  (type_of% validate_before_linux_apply) ∧
  (type_of% validate_before_darwin_apply) ∧
  (type_of% validate_before_darwin_retry) ∧
  (type_of% validate_before_darwin_rollback) ∧
  (type_of% mach_query_before_rollback) ∧
  ToggleGate ∧
  NoReclaim

theorem path_guarantees : PathGuarantees :=
  ⟨support_only_events, support_excludes_os, pure_only_events, pure_excludes_os,
    park_exact_events, hot_only_events, hot_excludes_os, park_helper_events, park_wrapper_events,
    raw_only_events, park_syscall_closure, lock_only_events, lock_excludes_os, leave_only_events,
    leave_excludes_os, toggle_only_events, pointer_only_events, pointer_excludes_os, got_only_events,
    got_excludes_os, heavy_only_events, linux_only_events, quiesce_only_events, darwin_only_events,
    darwin_symbols, linux_dispatch, assembly_operations, linux_syscall_sites,
    hook_toggle_arguments, restore_arguments, publication_sites,
    validate_before_protect, protect_before_atomic, protect_before_atomic32,
    protect_before_atomic16, protect_before_copy, flush_before_rx,
    validate_before_protect_2, protect_before_atomic_2, protect_before_atomic32_2,
    protect_before_atomic16_2, protect_before_copy_2, flush_before_rx_2,
    mutex_step_before_claim_cas, mutex_step_before_poison_cas, mutex_step_before_waiters_cas,
    mutex_step_before_yield, mutex_step_before_futex, mutex_step_before_futex_err_yield,
    gate_acquire_before_cas, gate_release_before_store, needs_wake_before_futex_wake,
    poll_bound_before_yield, read_before_feed, push_before_visit,
    validate_before_return, validate_before_linux_apply, validate_before_darwin_apply,
    validate_before_darwin_retry, validate_before_darwin_rollback, mach_query_before_rollback,
    toggle_gate, toggle_no_reclaim⟩

end Flow.Runtime

-- Total value decisions are separate from call-order facts about their callers.
def DispatchGuarantees : Prop :=
  (type_of% @intel_rust_dispatch) ∧
  (type_of% @arm_rust_dispatch) ∧
  (type_of% @X86Dispatcher.vector_steps) ∧
  (type_of% @X86Dispatcher.save_encodings) ∧
  (type_of% @X86Dispatcher.fx_roundtrip) ∧
  (type_of% @X86Dispatcher.xsave_frame) ∧
  (type_of% @X86Dispatcher.entry_landing) ∧
  (type_of% @AArch64Dispatcher.entry_landing) ∧
  (type_of% @X86_64.ibt_fault) ∧
  (type_of% @AArch64.bti_words) ∧
  (type_of% @AArch64.bti_fault) ∧
  (type_of% @AArch64.pac_roundtrip) ∧
  (∀ (p : lifecycle.Plan) (machine : U16) (got linux : Bool),
    lifecycle.retry p machine got linux =
      ok (if linux ∧ p.live ∧ !p.quiescent_live ∧ !p.hotpatch ∧ !got then .Quiesce
          else if machine = 62#u16 ∧ !got ∧ !p.hotpatch ∧ !p.overwrite_landing ∧
              (p.live = false ∨ p.quiescent_live = true) then .CheckLanding
          else .Stop)) ∧
  (∀ (p : patch.Patch) (plan : lifecycle.Plan) (restore arm : Bool),
    patch.publication p plan restore arm =
      ok (if !restore && plan.hotpatch then 5#usize else p.len,
          decide (arm = false ∧ (restore = true ∨ plan.hotpatch = false) ∧
            (p.at &&& 7#usize).val + p.len.val ≤ 8),
          !restore && plan.quiescent_live)) ∧
  (∀ (s ns : Usize),
    abi.clock_ns s ns = ok ((s.wrapping_mul 1000000000#usize).wrapping_add ns)) ∧
  (∀ (pid : Isize),
    abi.owner_pid pid = ok (if 0 < pid.val ∧ pid.val ≤ 1073741822
      then .Ok (IScalar.hcast .U32 pid) else .Err (-95)#i32)) ∧
  (∀ (stack : Bool) (sp : Usize),
    abi.sign_sp stack sp = ok (if stack then sp.wrapping_sub 16#usize else sp)) ∧
  (∀ (site : Usize),
    abi.return_mode site =
      ok (if site.val ≤ 1 then .Some (decide (site = 1#usize)) else .None)) ∧
  (∀ (flag : U64) (pc : Usize),
    abi.original flag pc = ok (if flag = 0#u64 then .Some pc else .None)) ∧
  (∀ (guard : Usize),
    return_stack.saved_pc guard =
      ok (if guard.val = 1 ∨ guard.val = 18446744073709551615 then 0#usize else guard)) ∧
  (∀ (base index : Usize),
    return_stack.carrier_address base index = ok (base.wrapping_add (index.wrapping_mul 8#usize))) ∧
  (∀ (stack : Bool) (tls frame offset : Usize),
    return_stack.stub stack tls frame offset =
      ok (if stack then (frame.wrapping_add 4#usize, 0#usize)
          else (tls.wrapping_add offset, if offset = 0#usize then 0#usize else 1#usize))) ∧
  (∀ (pc saved raw bias signed : Usize),
    return_stack.resolve pc saved (raw, bias) signed =
      ok (if pc = raw ∨ pc = signed then .Some (saved.wrapping_add bias) else .None)) ∧
  (type_of% Flow.Runtime.publication_order)

-- Include the full quantified statements without restating their masks or field equations.
def OperandGuarantees : Prop :=
  (type_of% plain_spec) ∧
  (type_of% extended_spec) ∧
  (type_of% branch_class_spec) ∧
  (type_of% smaller_spec) ∧
  (type_of% larger_spec) ∧
  (type_of% prefixes_limit) ∧
  (type_of% prefixes_lock) ∧
  (type_of% operands_map) ∧
  (type_of% emit_resume) ∧
  (type_of% arm_literal_overlap)

def AdapterGuarantees : Prop :=
  (type_of% select_modes) ∧
  (type_of% cache_stride) ∧
  (type_of% mapping_exact) ∧
  (type_of% map_private) ∧
  (type_of% mach_copy) ∧
  (type_of% slot_action_spec) ∧
  (type_of% exchange_result_spec) ∧
  (type_of% published_spec) ∧
  (type_of% reclaim_disabled) ∧
  (type_of% permitted_spec) ∧
  (type_of% fast_gpr_indices) ∧
  (type_of% signal_architecture) ∧
  (type_of% OS.protect_fields) ∧
  (type_of% Live.finish_spec) ∧
  (type_of% Retention.release_spec)

def EmissionGuarantees : Prop :=
  (type_of% readByte) ∧
  (type_of% layout_bounds) ∧
  (type_of% emit_window) ∧
  (type_of% relocation_output) ∧
  (type_of% emitted_block) ∧
  (type_of% validated_entry) ∧
  (type_of% intel_tail_offset) ∧
  (type_of% arm_tail_branch)

def StackGuarantees : Prop :=
  (type_of% @StackArgs.register_only_execution) ∧
  (type_of% @StackArgs.access_region) ∧
  (type_of% @StackArgs.push_rbp_step) ∧
  (type_of% @StackArgs.frame_pops) ∧
  (type_of% @arm_frame_trace) ∧
  (type_of% @StackArgs.intel_arith) ∧
  (type_of% @StackArgs.lea_sp) ∧
  (type_of% @StackArgs.pop_data) ∧
  (type_of% @StackArgs.leave_frame) ∧
  (type_of% @StackArgs.intel_slot) ∧
  (type_of% @StackArgs.intel_reload) ∧
  (type_of% @StackArgs.arm_adjust) ∧
  (type_of% @StackArgs.arm_slot) ∧
  (type_of% @StackArgs.arm_single_reload) ∧
  (type_of% @StackArgs.arm_zero) ∧
  (type_of% @StackArgs.arm_frame_run) ∧
  (type_of% StackArgs.intel_bytes) ∧
  (type_of% StackArgs.arm_word) ∧
  (type_of% @StackArgs.range_region) ∧
  (type_of% @StackArgs.push_reg) ∧
  (type_of% @StackArgs.adjust_sp) ∧
  (type_of% @StackArgs.mov_frame) ∧
  (type_of% @StackArgs.pop_frame) ∧
  (type_of% @StackArgs.intel_return) ∧
  (type_of% @StackArgs.arm_frame) ∧
  (type_of% @StackArgs.arm_spill) ∧
  (type_of% @StackArgs.arm_reload) ∧
  (type_of% @StackArgs.arm_sign) ∧
  (type_of% @StackArgs.arm_auth) ∧
  (type_of% @StackArgs.arm_hints) ∧
  (type_of% @StackArgs.frame_decodes) ∧
  (type_of% @StackArgs.intel_branch) ∧
  (type_of% @StackArgs.arm_branch) ∧
  (type_of% StackArgs.read_u32_spec) ∧
  (type_of% StackArgs.x86_access_width_spec) ∧
  (type_of% StackArgs.x86_sib_spec) ∧
  (type_of% StackArgs.x86_is_trap_spec) ∧
  (type_of% StackArgs.x86_min_off_spec) ∧
  (type_of% StackArgs.arm_single_info_spec) ∧
  (type_of% StackArgs.reject_stack_interval) ∧
  (type_of% StackArgs.reject_sp_in_sib_index) ∧
  (type_of% StackArgs.reject_saved_fp_leak) ∧
  (type_of% StackArgs.reject_sp_escape_mov) ∧
  (type_of% StackArgs.reject_x86_stack_imul_fp) ∧
  (type_of% StackArgs.reject_arm_prfm) ∧
  (type_of% StackArgs.reject_arm_str_reg_x29) ∧
  (type_of% StackArgs.arm_prfm_lit_preserves) ∧
  (type_of% StackArgs.reject_arm_multi) ∧
  (type_of% StackArgs.step_x86_rejects_evex_disp8) ∧
  (type_of% StackArgs.step_x86_rejects_c7_non_cmpxchg) ∧
  (type_of% StackArgs.arm_wb_sound) ∧
  (type_of% StackArgs.arm_pair_op_sound) ∧
  (type_of% StackArgs.arm_single_op_sound) ∧
  (type_of% StackArgs.step_one_sound) ∧
  (type_of% StackArgs.register_only_loop_sound)

theorem inline_hook_core.operand_guarantees : OperandGuarantees :=
  ⟨plain_spec, extended_spec, branch_class_spec, smaller_spec, larger_spec, prefixes_limit,
      prefixes_lock, operands_map, emit_resume, arm_literal_overlap⟩

theorem inline_hook_core.adapter_guarantees : AdapterGuarantees :=
  ⟨select_modes, cache_stride, mapping_exact, map_private, mach_copy, slot_action_spec,
      exchange_result_spec, published_spec, reclaim_disabled, permitted_spec, fast_gpr_indices,
      signal_architecture,
      OS.protect_fields,
      Live.finish_spec,
      Retention.release_spec⟩

theorem inline_hook_core.emission_guarantees : EmissionGuarantees :=
  ⟨readByte, layout_bounds, emit_window, relocation_output,
      emitted_block, validated_entry, intel_tail_offset, arm_tail_branch⟩

theorem inline_hook_core.stack_guarantees : StackGuarantees :=
  ⟨@StackArgs.register_only_execution,
      @StackArgs.access_region,
      @StackArgs.push_rbp_step,
      @StackArgs.frame_pops,
      @arm_frame_trace,
      @StackArgs.intel_arith,
      @StackArgs.lea_sp,
      @StackArgs.pop_data,
      @StackArgs.leave_frame,
      @StackArgs.intel_slot,
      @StackArgs.intel_reload,
      @StackArgs.arm_adjust,
      @StackArgs.arm_slot,
      @StackArgs.arm_single_reload,
      @StackArgs.arm_zero,
      @StackArgs.arm_frame_run,
      StackArgs.intel_bytes, StackArgs.arm_word,
      @StackArgs.range_region,
      @StackArgs.push_reg,
      @StackArgs.adjust_sp,
      @StackArgs.mov_frame,
      @StackArgs.pop_frame,
      @StackArgs.intel_return,
      @StackArgs.arm_frame,
      @StackArgs.arm_spill,
      @StackArgs.arm_reload,
      @StackArgs.arm_sign,
      @StackArgs.arm_auth,
      @StackArgs.arm_hints,
      @StackArgs.frame_decodes,
      @StackArgs.intel_branch,
      @StackArgs.arm_branch,
      StackArgs.read_u32_spec, StackArgs.x86_access_width_spec, StackArgs.x86_sib_spec,
      StackArgs.x86_is_trap_spec, StackArgs.x86_min_off_spec, StackArgs.arm_single_info_spec,
      StackArgs.reject_stack_interval, StackArgs.reject_sp_in_sib_index,
      StackArgs.reject_saved_fp_leak, StackArgs.reject_sp_escape_mov,
      StackArgs.reject_x86_stack_imul_fp, StackArgs.reject_arm_prfm,
      StackArgs.reject_arm_str_reg_x29, StackArgs.arm_prfm_lit_preserves,
      StackArgs.reject_arm_multi, StackArgs.step_x86_rejects_evex_disp8,
      StackArgs.step_x86_rejects_c7_non_cmpxchg,
      StackArgs.arm_wb_sound,
      StackArgs.arm_pair_op_sound,
      StackArgs.arm_single_op_sound,
      StackArgs.step_one_sound,
      StackArgs.register_only_loop_sound⟩

def RuntimeGuarantees : Prop :=
  (type_of% @inline_hook_core.intel_snapshot) ∧
  (type_of% @inline_hook_core.xsave_policy) ∧
  (type_of% @inline_hook_core.slot_bounds) ∧
  (type_of% @inline_hook_core.slots_disjoint) ∧
  (type_of% @inline_hook_core.indirect_extent) ∧
  (type_of% @inline_hook_core.metadata_policy) ∧
  (type_of% @inline_hook_core.small_page_rejected) ∧
  (type_of% @inline_hook_core.readable_pointer) ∧
  (type_of% @inline_hook_core.Live.write_flags) ∧
  (type_of% @inline_hook_core.Live.rx_flags) ∧
  (type_of% @inline_hook_core.loader_first) ∧
  (type_of% @inline_hook_core.header_extent) ∧
  (type_of% @inline_hook_core.exact_module) ∧
  (type_of% @inline_hook_core.exact_restore) ∧
  (type_of% @inline_hook_core.load_extent) ∧
  (type_of% @inline_hook_core.slot_in_segment) ∧
  (type_of% @inline_hook_core.header_limit) ∧
  (type_of% @inline_hook_core.fast_validated) ∧
  (type_of% @Retention.pending_depth_spec) ∧
  (type_of% @inline_hook_core.HookOps.callbacks_data) ∧
  (type_of% @inline_hook_core.HookOps.emission_data) ∧
  (type_of% @inline_hook_core.HookOps.frame_window_data) ∧
  (type_of% @inline_hook_core.HookOps.error_codes) ∧
  (type_of% @inline_hook_core.HookOps.slot_admission) ∧
  (type_of% @inline_hook_core.HookOps.invalid_slot) ∧
  (type_of% @inline_hook_core.HookOps.target_selection) ∧
  (type_of% @inline_hook_core.HookOps.preflight_data) ∧
  (type_of% @inline_hook_core.HookOps.authentication) ∧
  (type_of% @inline_hook_core.HookOps.routing) ∧
  (type_of% @inline_hook_core.HookOps.synthesis_bound) ∧
  (type_of% @inline_hook_core.HookOps.synthesis_suffix) ∧
  (type_of% @inline_hook_core.HookOps.synthesis_exhausted) ∧
  (type_of% @inline_hook_core.HookOps.synthesis_error) ∧
  (type_of% @inline_hook_core.HookOps.synthesis_step) ∧
  (type_of% @inline_hook_core.HookOps.drain_bound) ∧
  (type_of% @inline_hook_core.HookOps.drain_empty) ∧
  (type_of% @inline_hook_core.HookOps.drain_step) ∧
  (type_of% @inline_hook_core.HookOps.prepare_data) ∧
  (type_of% @inline_hook_core.HookOps.attach_inline) ∧
  (type_of% @inline_hook_core.HookOps.attach_reserve_fail) ∧
  (type_of% @inline_hook_core.HookOps.attach_rollback) ∧
  (type_of% @inline_hook_core.HookOps.toggle_data) ∧
  (type_of% @inline_hook_core.HookOps.reclaim_data) ∧
  (type_of% @inline_hook_core.HookOps.leave_data) ∧
  (type_of% @inline_hook_core.HookOps.set_leave_data) ∧
  (type_of% @inline_hook_core.HookOps.protection_data) ∧
  (type_of% @inline_hook_core.HookOps.replace_data) ∧
  (type_of% @inline_hook_core.HookOps.patch_data) ∧
  (type_of% @inline_hook_core.HookOps.patch_non_atomic_data) ∧
  (type_of% @inline_hook_core.HookOps.reserve_data) ∧
  (type_of% @inline_hook_core.HookOps.pop_data) ∧
  (type_of% @inline_hook_core.HookOps.resolve_start) ∧
  (type_of% @inline_hook_core.HookOps.resolve_hit) ∧
  (type_of% @inline_hook_core.HookOps.override_data) ∧
  (type_of% @inline_hook_core.HookOps.slot_no_exchange) ∧
  (type_of% @inline_hook_core.HookOps.frame_round_trip) ∧
  (type_of% @inline_hook_core.QuiesceOps.save_pending_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.pending_data) ∧
  (type_of% @inline_hook_core.QuiesceOps.release_slot) ∧
  (type_of% @inline_hook_core.QuiesceOps.preserve_handler) ∧
  (type_of% @inline_hook_core.QuiesceOps.pc_check) ∧
  (type_of% @inline_hook_core.QuiesceOps.exit_dead) ∧
  (type_of% @inline_hook_core.QuiesceOps.exit_mask) ∧
  (type_of% @inline_hook_core.QuiesceOps.drain_slots_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.recover_pending_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.on_park_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.install_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.invite_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.scan_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.await_slots_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.outside_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.park_all_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.all_still_parked_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.lower_free_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.settle_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.with_quiesced_threads_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.entries_bound) ∧
  (type_of% @inline_hook_core.QuiesceOps.invite_result) ∧
  (type_of% @inline_hook_core.QuiesceOps.commit_gate) ∧
  (type_of% @inline_hook_core.QuiesceOps.park_all_snapshot) ∧
  (type_of% @inline_hook_core.QuiesceOps.settle_commit) ∧
  (type_of% @inline_hook_core.QuiesceOps.futex_refusal) ∧
  (type_of% @inline_hook_core.QuiesceOps.release_data) ∧
  (type_of% @inline_hook_core.QuiesceOps.finish_data) ∧
  (type_of% @inline_hook_core.QuiesceOps.reset_step) ∧
  (type_of% @inline_hook_core.QuiesceOps.recover_data) ∧
  (type_of% @inline_hook_core.QuiesceOps.reclaim_pending) ∧
  (type_of% @inline_hook_core.QuiesceOps.recovery_unlock) ∧
  (type_of% @inline_hook_core.QuiesceOps.bad_dirent) ∧
  (type_of% @inline_hook_core.QuiesceOps.field_data) ∧
  (type_of% @inline_hook_core.QuiesceOps.blocked_data) ∧
  (type_of% @Flow.Runtime.probe_before_signal) ∧
  (type_of% @Flow.Runtime.quiesce_operands) ∧
  (type_of% @Flow.Runtime.publish_slot_before_send) ∧
  (type_of% @Flow.Runtime.starttime_before_send) ∧
  (type_of% @Flow.Runtime.send_before_starttime_resample) ∧
  (type_of% @Flow.Runtime.resample_before_starttime_bind) ∧
  (type_of% @Flow.Runtime.acquire_before_recovery) ∧
  (type_of% @Flow.Runtime.busy_check_before_claim) ∧
  (type_of% @Flow.Runtime.claim_before_cleanup_unlock) ∧
  (type_of% @Flow.Runtime.save_pc_before_sleep) ∧
  (type_of% @Flow.Runtime.scan_before_snapshot) ∧
  (type_of% @Flow.Runtime.snapshot_before_pc_check) ∧
  (type_of% @Flow.Runtime.drain_before_retry_pause) ∧
  (type_of% @Flow.Runtime.check_before_recycle) ∧
  (type_of% @Flow.Runtime.release_before_restore) ∧
  (type_of% @Flow.Runtime.unique_before_parse) ∧
  (type_of% @Flow.Runtime.range_before_flags) ∧
  (type_of% @Flow.Runtime.header_before_visit) ∧
  (type_of% @Flow.Runtime.guard_before_callback) ∧
  (type_of% @Flow.Runtime.reserve_before_change) ∧
  (type_of% @Flow.Runtime.preflight_before_guard) ∧
  (type_of% @Flow.Runtime.linux_flags_before_address) ∧
  (type_of% @Flow.Runtime.linux_flags_before_address_2) ∧
  (type_of% @Flow.Runtime.header_before_visit_arm) ∧
  (type_of% @Flow.Runtime.recovery_before_restore) ∧
  (type_of% @Flow.Runtime.pending_before_install_rollback) ∧
  (type_of% @Flow.Runtime.install_action_after_probe) ∧
  (type_of% @Flow.Runtime.install_query_before_reinstall) ∧
  (type_of% @Flow.Runtime.pending_before_install) ∧
  (type_of% @Flow.Runtime.open_before_close) ∧
  (type_of% @Flow.Runtime.open_before_read) ∧
  (type_of% @Flow.Runtime.prefix_before_single_threaded) ∧
  (type_of% @Flow.Runtime.take_before_release) ∧
  (type_of% @Flow.Runtime.lifecycle_toggle_before_change) ∧
  (type_of% @Flow.Runtime.tid_before_quiesce_acquire) ∧
  (type_of% @Flow.Runtime.futex_probe_before_recovery) ∧
  (type_of% @Flow.Runtime.lock_before_install) ∧
  (type_of% @Flow.Runtime.finish_before_fallback) ∧
  (type_of% @Flow.Runtime.admission_order) ∧
  (type_of% @Flow.Runtime.drain_order) ∧
  (type_of% @Flow.Runtime.route_order) ∧
  (type_of% @Flow.Runtime.lock_before_reserve) ∧
  (type_of% @Flow.Runtime.lock_before_find) ∧
  (type_of% @Flow.Runtime.lock_before_set_leave) ∧
  (type_of% @Flow.Runtime.lock_before_pointer_replace) ∧
  (type_of% @Flow.Runtime.clear_return_before_release) ∧
  (type_of% @Flow.Runtime.clear_return_before_release_attach) ∧
  (type_of% @Flow.Runtime.alloc_before_auto_frame) ∧
  (type_of% @Flow.Runtime.alloc_before_auto_frame_2) ∧
  (type_of% @Flow.Runtime.pid_before_lock_inner) ∧
  (type_of% @Flow.Runtime.tid_before_lock_inner) ∧
  (type_of% @Flow.Runtime.dirty_before_mutate) ∧
  (type_of% @Flow.Runtime.darwin_wait_micros_before_ulock) ∧
  (type_of% @Flow.Runtime.scan_dirent_before_parse_uint) ∧
  (type_of% @Flow.Runtime.blocked_formats_path_before_signal_check) ∧
  (type_of% @Flow.Runtime.invite_load_before_slot_action) ∧
  (type_of% @Flow.Runtime.signal_guard_body_guarded) ∧
  (type_of% @Flow.Runtime.with_proc_body_guarded) ∧
  (type_of% @Flow.Runtime.mark_dirty_before_change) ∧
  (type_of% @Flow.Runtime.toggle_mark_dirty_before_change) ∧
  (type_of% @Flow.Runtime.slot_action_order) ∧
  (type_of% @Flow.Runtime.reserve_before_publish) ∧
  (type_of% @Flow.Runtime.quiescence_order) ∧
  (type_of% @inline_hook_core.Sync.lock_bound) ∧
  (type_of% @inline_hook_core.Sync.lock_poisoned) ∧
  (type_of% @inline_hook_core.Sync.lock_reentry) ∧
  (type_of% @inline_hook_core.Sync.lock_data) ∧
  (type_of% @inline_hook_core.Sync.unlock_data) ∧
  (type_of% @inline_hook_core.Sync.finish_data) ∧
  (type_of% @inline_hook_core.Sync.gate_data) ∧
  (type_of% @inline_hook_core.Sync.gate_bound) ∧
  (type_of% @inline_hook_core.Sync.event_signal) ∧
  (type_of% @inline_hook_core.Sync.event_data) ∧
  (type_of% @inline_hook_core.Sync.event_bound) ∧
  (type_of% @inline_hook_core.Sync.poll_data) ∧
  (type_of% @inline_hook_core.Sync.poll_bound) ∧
  (type_of% @inline_hook_core.Sync.decrement_data) ∧
  (type_of% @inline_hook_core.Sync.decrement_bound) ∧
  (type_of% @inline_hook_core.Sync.depth_zero) ∧
  (type_of% @inline_hook_core.Sync.gate_busy) ∧
  (type_of% @inline_hook_core.Sync.first_wait) ∧
  (type_of% @inline_hook_core.Sync.poll_clock) ∧
  (type_of% @inline_hook_core.OsOps.stat_bound) ∧
  (type_of% @inline_hook_core.OsOps.aux_bound) ∧
  (type_of% @inline_hook_core.OsOps.line_bound) ∧
  (type_of% @inline_hook_core.OsOps.feed_bound) ∧
  (type_of% @inline_hook_core.OsOps.walk_bound) ∧
  (type_of% @inline_hook_core.OsOps.candidate_bound) ∧
  (type_of% @inline_hook_core.OsOps.bti_bound) ∧
  (type_of% @inline_hook_core.OsOps.last_token) ∧
  (type_of% @inline_hook_core.OsOps.newline_data) ∧
  (type_of% @inline_hook_core.OsOps.read_data) ∧
  (type_of% @inline_hook_core.OsOps.aux_data) ∧
  (type_of% @inline_hook_core.OsOps.page_admission) ∧
  (type_of% @inline_hook_core.OsOps.id_admission) ∧
  (type_of% @inline_hook_core.OsOps.monotonic_read) ∧
  (type_of% @inline_hook_core.OsOps.wait_status) ∧
  (type_of% @inline_hook_core.OsOps.read_admission) ∧
  (type_of% @inline_hook_core.OsOps.action_bound) ∧
  (type_of% @inline_hook_core.OsOps.action_step) ∧
  (type_of% @inline_hook_core.OsOps.allocation_bound) ∧
  (type_of% @inline_hook_core.OsOps.allocation_step) ∧
  (type_of% @inline_hook_core.OsOps.stat_error) ∧
  (type_of% @inline_hook_core.OsOps.stat_empty) ∧
  (type_of% @inline_hook_core.OsOps.stat_prefix) ∧
  (type_of% @inline_hook_core.OsOps.stat_success) ∧
  (type_of% @inline_hook_core.OsOps.aux_match) ∧
  (type_of% @inline_hook_core.OsOps.validate_data) ∧
  (type_of% @inline_hook_core.OsOps.protect_total) ∧
  (type_of% @inline_hook_core.OsOps.walk_step) ∧
  (type_of% @inline_hook_core.OsOps.self_overlap) ∧
  (type_of% @inline_hook_core.OsOps.linux_data) ∧
  (type_of% @inline_hook_core.plan_segments_sound) ∧
  (type_of% @inline_hook_core.OsOps.spares_callee_sound) ∧
  (type_of% @inline_hook_core.OsOps.spares_callees_sound) ∧
  (type_of% @inline_hook_core.OsOps.darwin_data) ∧
  (type_of% @inline_hook_core.OsOps.darwin_drops_exec_guards_callees) ∧
  (type_of% @Flow.Runtime.callees_before_disjoint) ∧
  (type_of% @Flow.Runtime.validate_before_spares_callees) ∧
  (type_of% @inline_hook_core.OsOps.restore_plan) ∧
  (type_of% @inline_hook_core.OsOps.darwin_rollback) ∧
  (type_of% @inline_hook_core.OsOps.darwin_perms) ∧
  (type_of% @inline_hook_core.OsOps.perms_data) ∧
  (type_of% @inline_hook_core.OsOps.candidates_data) ∧
  (type_of% @inline_hook_core.OsOps.darwin_candidates_denied) ∧
  (type_of% @inline_hook_core.OsOps.candidate_step) ∧
  (type_of% @inline_hook_core.OsOps.threads_data) ∧
  (type_of% @inline_hook_core.OsOps.guarded_data) ∧
  (type_of% @inline_hook_core.OsOps.darwin_search) ∧
  (type_of% @inline_hook_core.OsOps.token_match) ∧
  (type_of% @inline_hook_core.OsOps.permission_miss)

theorem runtime_guarantees : RuntimeGuarantees :=
  ⟨@inline_hook_core.intel_snapshot,
   @inline_hook_core.xsave_policy,
   @inline_hook_core.slot_bounds,
   @inline_hook_core.slots_disjoint,
   @inline_hook_core.indirect_extent,
   @inline_hook_core.metadata_policy,
   @inline_hook_core.small_page_rejected,
   @inline_hook_core.readable_pointer,
   @inline_hook_core.Live.write_flags,
   @inline_hook_core.Live.rx_flags,
   @inline_hook_core.loader_first,
   @inline_hook_core.header_extent,
   @inline_hook_core.exact_module,
   @inline_hook_core.exact_restore,
   @inline_hook_core.load_extent,
   @inline_hook_core.slot_in_segment,
   @inline_hook_core.header_limit,
   @inline_hook_core.fast_validated,
   @Retention.pending_depth_spec,
   @inline_hook_core.HookOps.callbacks_data,
   @inline_hook_core.HookOps.emission_data,
   @inline_hook_core.HookOps.frame_window_data,
   @inline_hook_core.HookOps.error_codes,
   @inline_hook_core.HookOps.slot_admission,
   @inline_hook_core.HookOps.invalid_slot,
   @inline_hook_core.HookOps.target_selection,
   @inline_hook_core.HookOps.preflight_data,
   @inline_hook_core.HookOps.authentication,
   @inline_hook_core.HookOps.routing,
   @inline_hook_core.HookOps.synthesis_bound,
   @inline_hook_core.HookOps.synthesis_suffix,
   @inline_hook_core.HookOps.synthesis_exhausted,
   @inline_hook_core.HookOps.synthesis_error,
   @inline_hook_core.HookOps.synthesis_step,
   @inline_hook_core.HookOps.drain_bound,
   @inline_hook_core.HookOps.drain_empty,
   @inline_hook_core.HookOps.drain_step,
   @inline_hook_core.HookOps.prepare_data,
   @inline_hook_core.HookOps.attach_inline,
   @inline_hook_core.HookOps.attach_reserve_fail,
   @inline_hook_core.HookOps.attach_rollback,
   @inline_hook_core.HookOps.toggle_data,
   @inline_hook_core.HookOps.reclaim_data,
   @inline_hook_core.HookOps.leave_data,
   @inline_hook_core.HookOps.set_leave_data,
   @inline_hook_core.HookOps.protection_data,
   @inline_hook_core.HookOps.replace_data,
   @inline_hook_core.HookOps.patch_data,
   @inline_hook_core.HookOps.patch_non_atomic_data,
   @inline_hook_core.HookOps.reserve_data,
   @inline_hook_core.HookOps.pop_data,
   @inline_hook_core.HookOps.resolve_start,
   @inline_hook_core.HookOps.resolve_hit,
   @inline_hook_core.HookOps.override_data,
   @inline_hook_core.HookOps.slot_no_exchange,
   @inline_hook_core.HookOps.frame_round_trip,
   @inline_hook_core.QuiesceOps.save_pending_bound,
   @inline_hook_core.QuiesceOps.pending_data,
   @inline_hook_core.QuiesceOps.release_slot,
   @inline_hook_core.QuiesceOps.preserve_handler,
   @inline_hook_core.QuiesceOps.pc_check,
   @inline_hook_core.QuiesceOps.exit_dead,
   @inline_hook_core.QuiesceOps.exit_mask,
   @inline_hook_core.QuiesceOps.drain_slots_bound,
   @inline_hook_core.QuiesceOps.recover_pending_bound,
   @inline_hook_core.QuiesceOps.on_park_bound,
   @inline_hook_core.QuiesceOps.install_bound,
   @inline_hook_core.QuiesceOps.invite_bound,
   @inline_hook_core.QuiesceOps.scan_bound,
   @inline_hook_core.QuiesceOps.await_slots_bound,
   @inline_hook_core.QuiesceOps.outside_bound,
   @inline_hook_core.QuiesceOps.park_all_bound,
   @inline_hook_core.QuiesceOps.all_still_parked_bound,
   @inline_hook_core.QuiesceOps.lower_free_bound,
   @inline_hook_core.QuiesceOps.settle_bound,
   @inline_hook_core.QuiesceOps.with_quiesced_threads_bound,
   @inline_hook_core.QuiesceOps.entries_bound,
   @inline_hook_core.QuiesceOps.invite_result,
   @inline_hook_core.QuiesceOps.commit_gate,
   @inline_hook_core.QuiesceOps.park_all_snapshot,
   @inline_hook_core.QuiesceOps.settle_commit,
   @inline_hook_core.QuiesceOps.futex_refusal,
   @inline_hook_core.QuiesceOps.release_data,
   @inline_hook_core.QuiesceOps.finish_data,
   @inline_hook_core.QuiesceOps.reset_step,
   @inline_hook_core.QuiesceOps.recover_data,
   @inline_hook_core.QuiesceOps.reclaim_pending,
   @inline_hook_core.QuiesceOps.recovery_unlock,
   @inline_hook_core.QuiesceOps.bad_dirent,
   @inline_hook_core.QuiesceOps.field_data,
   @inline_hook_core.QuiesceOps.blocked_data,
   @Flow.Runtime.probe_before_signal,
   @Flow.Runtime.quiesce_operands,
   @Flow.Runtime.publish_slot_before_send,
   @Flow.Runtime.starttime_before_send,
   @Flow.Runtime.send_before_starttime_resample,
   @Flow.Runtime.resample_before_starttime_bind,
   @Flow.Runtime.acquire_before_recovery,
   @Flow.Runtime.busy_check_before_claim,
   @Flow.Runtime.claim_before_cleanup_unlock,
   @Flow.Runtime.save_pc_before_sleep,
   @Flow.Runtime.scan_before_snapshot,
   @Flow.Runtime.snapshot_before_pc_check,
   @Flow.Runtime.drain_before_retry_pause,
   @Flow.Runtime.check_before_recycle,
   @Flow.Runtime.release_before_restore,
   @Flow.Runtime.unique_before_parse,
   @Flow.Runtime.range_before_flags,
   @Flow.Runtime.header_before_visit,
   @Flow.Runtime.guard_before_callback,
   @Flow.Runtime.reserve_before_change,
   @Flow.Runtime.preflight_before_guard,
   @Flow.Runtime.linux_flags_before_address,
   @Flow.Runtime.linux_flags_before_address_2,
   @Flow.Runtime.header_before_visit_arm,
   @Flow.Runtime.recovery_before_restore,
   @Flow.Runtime.pending_before_install_rollback,
   @Flow.Runtime.install_action_after_probe,
   @Flow.Runtime.install_query_before_reinstall,
   @Flow.Runtime.pending_before_install,
   @Flow.Runtime.open_before_close,
   @Flow.Runtime.open_before_read,
   @Flow.Runtime.prefix_before_single_threaded,
   @Flow.Runtime.take_before_release,
   @Flow.Runtime.lifecycle_toggle_before_change,
   @Flow.Runtime.tid_before_quiesce_acquire,
   @Flow.Runtime.futex_probe_before_recovery,
   @Flow.Runtime.lock_before_install,
   @Flow.Runtime.finish_before_fallback,
   @Flow.Runtime.admission_order,
   @Flow.Runtime.drain_order,
   @Flow.Runtime.route_order,
   @Flow.Runtime.lock_before_reserve,
   @Flow.Runtime.lock_before_find,
   @Flow.Runtime.lock_before_set_leave,
   @Flow.Runtime.lock_before_pointer_replace,
   @Flow.Runtime.clear_return_before_release,
   @Flow.Runtime.clear_return_before_release_attach,
   @Flow.Runtime.alloc_before_auto_frame,
   @Flow.Runtime.alloc_before_auto_frame_2,
   @Flow.Runtime.pid_before_lock_inner,
   @Flow.Runtime.tid_before_lock_inner,
   @Flow.Runtime.dirty_before_mutate,
   @Flow.Runtime.darwin_wait_micros_before_ulock,
   @Flow.Runtime.scan_dirent_before_parse_uint,
   @Flow.Runtime.blocked_formats_path_before_signal_check,
   @Flow.Runtime.invite_load_before_slot_action,
   @Flow.Runtime.signal_guard_body_guarded,
   @Flow.Runtime.with_proc_body_guarded,
   @Flow.Runtime.mark_dirty_before_change,
   @Flow.Runtime.toggle_mark_dirty_before_change,
   @Flow.Runtime.slot_action_order,
   @Flow.Runtime.reserve_before_publish,
   @Flow.Runtime.quiescence_order,
   @inline_hook_core.Sync.lock_bound,
   @inline_hook_core.Sync.lock_poisoned,
   @inline_hook_core.Sync.lock_reentry,
   @inline_hook_core.Sync.lock_data,
   @inline_hook_core.Sync.unlock_data,
   @inline_hook_core.Sync.finish_data,
   @inline_hook_core.Sync.gate_data,
   @inline_hook_core.Sync.gate_bound,
   @inline_hook_core.Sync.event_signal,
   @inline_hook_core.Sync.event_data,
   @inline_hook_core.Sync.event_bound,
   @inline_hook_core.Sync.poll_data,
   @inline_hook_core.Sync.poll_bound,
   @inline_hook_core.Sync.decrement_data,
   @inline_hook_core.Sync.decrement_bound,
   @inline_hook_core.Sync.depth_zero,
   @inline_hook_core.Sync.gate_busy,
   @inline_hook_core.Sync.first_wait,
   @inline_hook_core.Sync.poll_clock,
   @inline_hook_core.OsOps.stat_bound,
   @inline_hook_core.OsOps.aux_bound,
   @inline_hook_core.OsOps.line_bound,
   @inline_hook_core.OsOps.feed_bound,
   @inline_hook_core.OsOps.walk_bound,
   @inline_hook_core.OsOps.candidate_bound,
   @inline_hook_core.OsOps.bti_bound,
   @inline_hook_core.OsOps.last_token,
   @inline_hook_core.OsOps.newline_data,
   @inline_hook_core.OsOps.read_data,
   @inline_hook_core.OsOps.aux_data,
   @inline_hook_core.OsOps.page_admission,
   @inline_hook_core.OsOps.id_admission,
   @inline_hook_core.OsOps.monotonic_read,
   @inline_hook_core.OsOps.wait_status,
   @inline_hook_core.OsOps.read_admission,
   @inline_hook_core.OsOps.action_bound,
   @inline_hook_core.OsOps.action_step,
   @inline_hook_core.OsOps.allocation_bound,
   @inline_hook_core.OsOps.allocation_step,
   @inline_hook_core.OsOps.stat_error,
   @inline_hook_core.OsOps.stat_empty,
   @inline_hook_core.OsOps.stat_prefix,
   @inline_hook_core.OsOps.stat_success,
   @inline_hook_core.OsOps.aux_match,
   @inline_hook_core.OsOps.validate_data,
   @inline_hook_core.OsOps.protect_total,
   @inline_hook_core.OsOps.walk_step,
   @inline_hook_core.OsOps.self_overlap,
   @inline_hook_core.OsOps.linux_data,
   @inline_hook_core.plan_segments_sound,
   @inline_hook_core.OsOps.spares_callee_sound,
   @inline_hook_core.OsOps.spares_callees_sound,
   @inline_hook_core.OsOps.darwin_data,
   @inline_hook_core.OsOps.darwin_drops_exec_guards_callees,
   @Flow.Runtime.callees_before_disjoint,
   @Flow.Runtime.validate_before_spares_callees,
   @inline_hook_core.OsOps.restore_plan,
   @inline_hook_core.OsOps.darwin_rollback,
   @inline_hook_core.OsOps.darwin_perms,
   @inline_hook_core.OsOps.perms_data,
   @inline_hook_core.OsOps.candidates_data,
   @inline_hook_core.OsOps.darwin_candidates_denied,
   @inline_hook_core.OsOps.candidate_step,
   @inline_hook_core.OsOps.threads_data,
   @inline_hook_core.OsOps.guarded_data,
   @inline_hook_core.OsOps.darwin_search,
   @inline_hook_core.OsOps.token_match,
   @inline_hook_core.OsOps.permission_miss⟩

def BoundaryGuarantees : Prop :=
  RuntimeGuarantees ∧
  DispatchGuarantees ∧
  OperandGuarantees ∧
  AdapterGuarantees ∧
  EmissionGuarantees ∧
  StackGuarantees ∧
  Flow.Runtime.PathGuarantees ∧
  ShortTargetGuarantees ∧
  OS.ResourceABI ∧
  (∀ {h : OS.Host} {s : OS.State}, OS.Live h s → ∀ a : Usize,
    abi.slot_write (s.perm a.val) = ok (.Ok false) → ¬ OS.Active h.lo h.hi a.val) ∧
  (∀ {host s u}, OS.Live host s → Relation.ReflTransGen (OS.Step host) s u →
    OS.Live host u ∧ (u.saved = none → u.mask = host.mask) ∧
    (u.temporary = none → u.files = host.files)) ∧
  (∀ {x n f lo hi page p}, abi.VerifiedProtect.new x n f lo hi page = ok (.Some p) →
    OS.SafePlan x n f lo hi page p) ∧
  (∀ {h : OS.Host} {s : OS.State} {a p},
    abi.VerifiedProtect.new a 8#usize abi.READ h.lo h.hi h.page = ok (.Some p) →
    (OS.applyPlan s p).perm a.val = abi.READ) ∧
  (∀ {fd : Nat}, abi.STDIO_FD_END.val.toNat ≤ fd → 3 ≤ fd) ∧
  (X86Dispatcher.darwinUnwindRow = [7, 0, 16, 15, 0, 224, 4] ∧
   X86Dispatcher.darwinCompactUnwindMode = 0x04000000 ∧
   AArch64Dispatcher.darwinUnwindRow = [31, 0, 30, 28, 0, 224, 4] ∧
   AArch64Dispatcher.darwinCompactUnwindMode = 0x03000000) ∧
  (type_of% darwin_protect_rollback) ∧
  (X86Dispatcher.return_offsetCode.length = 29 ∧ AArch64Dispatcher.bridgeCode.length = 11) ∧
  (AArch64Dispatcher.darwinEntryCode.take 75 = AArch64Dispatcher.entryCode.take 75 ∧
   AArch64Dispatcher.darwinEntryCode[75]! = 0xf9404ff3) ∧
  (X86Dispatcher.darwinEntryCode.take 32 = X86Dispatcher.entryCode.take 32 ∧
   X86Dispatcher.darwinEntryCode.drop 47 = X86Dispatcher.entryCode.drop 48) ∧
  (X86Dispatcher.stackUnwindRow = [7, 16, 16, 6, 16, 8, 4] ∧
   X86Dispatcher.darwinStackUnwindRow = [7, 16, 16, 6, 16, 8, 4] ∧
   AArch64Dispatcher.stackUnwindRow = [31, 16, 30, 29, 16, 8, 4] ∧
   AArch64Dispatcher.darwinStackUnwindRow = [31, 16, 30, 29, 16, 8, 4]) ∧
  (X86Dispatcher.stack_enterCode.length = 17 ∧ AArch64Dispatcher.stack_enterCode.length = 11) ∧
  (∀ s : Usize, abi.is_return s = ok true ↔ s.val ≤ 1) ∧
  (∀ arm entry vec, abi.fast_sp_offset arm entry vec true = ok (if arm then 80#usize else 24#usize)) ∧
  (∀ flags m, thunk.mode flags = ok (.Ok m) →
    flags ≤ 63#u64 ∧ m = flags &&& 24#u64 ∧ m ≠ 24#u64) ∧
  (∀ pc flags got arm p, lifecycle.plan pc flags got arm = ok (.Ok p) →
    p.stack_frame = (flags &&& lifecycle.IH_STACK_FRAME != 0#u64) ∧ p.overwrite_landing = false) ∧
  (∀ (p : Isa.Addr) (intOnly : Bool),
    (p - 16) + 16 = p ∧
    (p - 16) + 16 - 32 - 768 + 800 = p ∧
    (p - 16) + 16 - (if intOnly then 80 else 144) + (if intOnly then 80 else 144) = p) ∧
  (∀ sp tls_owns, return_stack.owns_frame true true sp sp tls_owns = ok true) ∧
  (∀ (f g : return_stack.Frames) i d site sp pc carrier bias,
    return_stack.reserve_step i = ok (.Some d) →
    f.save i site sp pc carrier bias = ok (true, g) →
    g.peek_top d = ok (.Some (site, sp))) ∧
  (∀ b lo hi perms, maps.parse_line b = ok (.Some (lo, hi, perms)) ↔
    ∃ next, maps.region b 0#usize = ok (.Some (lo, hi, perms), next)) ∧
  (∀ line line1 used used1 trunc trunc1 nl part, used.val ≤ 512 →
    maps.push_line line used trunc part = ok (nl, line1, used1, trunc1) →
    used1.val = Nat.min 512 (used.val + (part.length - if nl then 1 else 0)) ∧
      used1.val ≤ 512 ∧ used.val ≤ used1.val ∧ (trunc = true → trunc1 = true) ∧
      (used.val + (part.length - if nl then 1 else 0) > 512 → trunc1 = true) ∧
      (nl = true ↔ ∃ k : Usize, k.val + 1 = part.length ∧ Slice.index_usize part k = ok 10#u8)) ∧
  (∀ cov stop a z perms want r,
    maps.cover cov stop a z perms want = ok r →
    cov.val ≤ r.val ∧
      (cov.val ≤ stop.val → r.val ≤ stop.val) ∧
      (cov.val < r.val ↔ cov.val < stop.val ∧ perms = want ∧ a.val ≤ cov.val ∧ cov.val < z.val) ∧
      (cov.val < r.val → r.val = Nat.min z.val stop.val)) ∧
  (∀ b off len d, x86.read_disp b off len = ok (.Ok d) →
    (len = 0#usize → d = 0#i32) ∧
    (len = 1#usize → off.val < b.length) ∧
    (len ≠ 0#usize → len ≠ 1#usize → off.val + 4 ≤ b.length)) ∧
  (∀ b allow_lock m, x86.decode_meta b allow_lock = ok (.Ok m) →
    0 < m.ins.len.val ∧ m.ins.len.val ≤ 15 ∧ m.ins.len.val ≤ b.length) ∧
  (∀ op, stack_args.is_x86_grp op = ok (StackArgs.x86Group op)) ∧
  (∀ op, stack_args.is_x86_vec op = ok (StackArgs.x86Vector op)) ∧
  (∀ op, stack_args.is_x86_noop op = ok (StackArgs.x86Noop op)) ∧
  (∀ op, stack_args.is_x86_byte_op op = ok (StackArgs.x86Byte op)) ∧
  (∀ w, stack_args.is_arm_reg_alu w = ok (StackArgs.armRegAlu w)) ∧
  (∀ base disp width min_off lo hi, stack_args.range_ok base disp width min_off = ok (some (lo, hi)) →
    0 < width.val ∧ lo.val = base.val + disp.val ∧ hi.val = lo.val + width.val ∧
    min_off.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0) ∧
  (∀ st base index disp width sp_reg fp_reg min_off seg lo hi,
    stack_args.mem_access st base index disp width sp_reg fp_reg min_off seg = ok (some (lo, hi)) →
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
    ((lo = 0#i32 ∧ hi = 0#i32) ∨ (min_off.val ≤ lo.val ∧ lo.val < hi.val ∧ hi.val ≤ 0))) ∧
  (∀ tail st st' cont tgt, StackArgs.StWf st →
    stack_args.step_x86 tail st = ok (some (st', cont, tgt)) →
    StackArgs.StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val < st'.pos.val) ∧
    (cont = true → tgt = none → StackArgs.X86Memory tail st)) ∧
  (∀ tail st st' cont tgt, StackArgs.StWf st →
    stack_args.step_arm tail st = ok (some (st', cont, tgt)) →
    StackArgs.StWf st' ∧ (st.called = true → st'.called = true) ∧
    (cont = true → st.pos.val + 4 = st'.pos.val) ∧
    (cont = true → tgt = none → StackArgs.ArmMemory tail st)) ∧
  (∀ pos st code_len work work' seen seen' wl wl' sl sl',
    StackArgs.StWf st → StackArgs.WorkWf code_len.val work wl → StackArgs.SeenWf code_len.val seen sl →
    stack_args.push_target pos st code_len work seen wl sl = ok (true, work', seen', wl', sl') →
    pos.val < code_len.val ∧
    StackArgs.WorkWf code_len.val work' wl' ∧ StackArgs.SeenWf code_len.val seen' sl' ∧ sl.val ≤ sl'.val) ∧
  (∀ code entry arm, stack_args.register_only code entry arm = ok true →
    entry.val < code.length ∧
    ∃ start, stack_args.entry_start code entry arm = ok (some start) ∧
      (start = entry ∨ (arm = false ∧ start.val = entry.val + 4)) ∧
      start.val < code.length ∧
      let z : stack_args.St :=
        { pos := start, sp := 0#i32, fp := 1#i32, saved := 0#i32, called := false }
      ∃ steps, 1 ≤ steps ∧ steps ≤ 256 ∧
        StackArgs.AcceptedRun code arm z false (Array.repeat 32#usize z) (Array.repeat 64#usize z)
          1#usize 1#usize steps) ∧
  (∀ pid waiters dirty,
    ((pid = 0#u32 ∨ sync.MAX_PID.val < pid.val) → sync.encode_owner pid waiters dirty = ok .None) ∧
    (0 < pid.val → pid.val ≤ sync.MAX_PID.val →
      ∃ word, sync.encode_owner pid waiters dirty = ok (.Some word) ∧
        word ≠ 0#u32 ∧ word ≠ sync.POISONED ∧ word >>> 2#i32 = ok pid ∧
        ((word &&& sync.WAITERS) != 0#u32) = waiters ∧ ((word &&& sync.DIRTY) != 0#u32) = dirty)) ∧
  (∀ pid tid waiters dirty,
    ((pid = 0#u32 ∨ sync.MAX_PID.val < pid.val ∨ tid = 0#u32) →
      sync.encode_mutex pid tid waiters dirty = ok .None) ∧
    (0 < pid.val → pid.val ≤ sync.MAX_PID.val → tid ≠ 0#u32 →
      ∃ word, sync.encode_mutex pid tid waiters dirty = ok (.Some word) ∧
        word ≠ 0#u64 ∧ word ≠ sync.POISONED_U64 ∧
        UScalar.cast .U32 word ≠ 0#u32 ∧ UScalar.cast .U32 word ≠ sync.POISONED ∧
        (UScalar.cast .U32 word) >>> 2#i32 = ok pid ∧
        (do let hi ← word >>> 32#i32; ok (UScalar.cast .U32 hi)) = ok tid ∧
        (((UScalar.cast .U32 word) &&& sync.WAITERS) != 0#u32) = waiters ∧
        (((UScalar.cast .U32 word) &&& sync.DIRTY) != 0#u32) = dirty)) ∧
  (∀ prev, sync.needs_wake prev =
    ok (decide (prev ≠ sync.POISONED ∧ (prev &&& sync.WAITERS) ≠ 0#u32))) ∧
  (∀ timeout_ns, ∃ us, sync.darwin_wait_micros timeout_ns = ok us ∧ 1 ≤ us.val ∧ us.val ≤ 100000) ∧
  (∀ word my_pid my_tid attempt elapsed_ns timeout_ns,
    (∃ step, sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok step ∧
      Sync.StepResult word my_pid my_tid attempt step) ∧
    ((my_pid = 0#u32 ∨ sync.MAX_PID.val < my_pid.val) →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Fail abi.EOPNOTSUPP)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      (my_tid = 0#u32 ∨ word = sync.POISONED_U64 ∨ UScalar.cast .U32 word = sync.POISONED) →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Fail abi.EBUSY)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 → word = 0#u64 →
      ∃ fresh, sync.encode_mutex my_pid my_tid false false = ok (.Some fresh) ∧
        sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.TryClaim 0#u64 fresh)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 →
      word ≠ 0#u64 → word ≠ sync.POISONED_U64 → UScalar.cast .U32 word ≠ sync.POISONED →
      ∀ hp, (UScalar.cast .U32 word) >>> 2#i32 = ok hp → hp ≠ my_pid →
      ((UScalar.cast .U32 word) &&& sync.DIRTY) = 0#u32 →
      ∃ fresh, sync.encode_mutex my_pid my_tid false false = ok (.Some fresh) ∧
        sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.TryClaim word fresh)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 →
      word ≠ 0#u64 → word ≠ sync.POISONED_U64 → UScalar.cast .U32 word ≠ sync.POISONED →
      ∀ hp, (UScalar.cast .U32 word) >>> 2#i32 = ok hp → hp ≠ my_pid →
      ((UScalar.cast .U32 word) &&& sync.DIRTY) ≠ 0#u32 →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.TryPoison word)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val → my_tid ≠ 0#u32 →
      word ≠ 0#u64 → word ≠ sync.POISONED_U64 → UScalar.cast .U32 word ≠ sync.POISONED →
      (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
      (do let hi ← word >>> 32#i32; ok (UScalar.cast .U32 hi)) = ok my_tid →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Fail abi.EBUSY)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u64 → (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
      sync.MAX_CONTROL_ATTEMPTS.val ≤ attempt.val →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Fail abi.EBUSY)) ∧
    (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
      word ≠ 0#u64 → (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
      sync.YIELD_LIMIT.val ≤ attempt.val →
      ∀ e, elapsed_ns = .Some e → timeout_ns.val ≤ e.val →
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Fail abi.EBUSY)) ∧
    ((sync.FALLBACK_ITERS.val - sync.YIELD_LIMIT.val) * sync.CONTROL_SLICE_NS.val = 3200000000 ∧
      (0 < my_pid.val → my_pid.val ≤ sync.MAX_PID.val →
        word ≠ 0#u64 → (UScalar.cast .U32 word) >>> 2#i32 = ok my_pid →
        elapsed_ns = .None → sync.FALLBACK_ITERS.val ≤ attempt.val →
        sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Fail abi.EBUSY))) ∧
    (∀ exp_lo slice,
      sync.mutex_step word my_pid my_tid attempt elapsed_ns timeout_ns = ok (.Sleep exp_lo slice) →
      exp_lo = UScalar.cast .U32 word ∧ (exp_lo &&& sync.WAITERS) ≠ 0#u32 ∧
      0 < slice.val ∧ slice.val ≤ sync.CONTROL_SLICE_NS.val ∧
      attempt.val < sync.MAX_CONTROL_ATTEMPTS.val ∧
      (∀ e, elapsed_ns = .Some e → e.val + slice.val ≤ timeout_ns.val))) ∧
  (∀ p w, Sync.GateTrace p w → Sync.GateSafe w) ∧
  (∀ p w, Sync.GateTrace p w → Sync.GateRecoverable w) ∧
  (∀ f p w owners, Sync.MutexTrace f p w owners → owners.length ≤ 1) ∧
  (∀ p w owners, Sync.MutexTrace false p w owners → w ≠ sync.POISONED_U64) ∧
  (∀ f p w owners t, Sync.MutexTrace f p w owners → (p,t) ∈ owners →
    ∀ e limit, sync.mutex_step w p t 0#usize e limit = ok (.Fail abi.EBUSY)) ∧
  (∀ f p w owners t, Sync.MutexTrace f p w ((p,t) :: owners) →
    (UScalar.cast .U32 w &&& sync.WAITERS) ≠ 0#u32 →
    sync.needs_wake (UScalar.cast .U32 w) = ok true ∧ Sync.MutexTrace f p 0#u64 owners) ∧
  (∀ signaled writer_alive waits max_waits,
    sync.event_should_wait signaled writer_alive waits max_waits =
      ok (decide (signaled = 0#u32 ∧ writer_alive = true ∧ waits.val < max_waits.val))) ∧
  (∀ iter max_iters now_ns deadline_ns,
    sync.poll_should_continue iter max_iters now_ns deadline_ns =
      ok (decide (iter.val < max_iters.val ∧ now_ns.val < deadline_ns.val))) ∧
  (∀ site_sf ret_mode tls_owns,
    (∀ m, site_sf = .Some m → return_stack.pop_mode site_sf ret_mode tls_owns = ok m) ∧
    (∀ m, site_sf = .None → ret_mode = .Some m → return_stack.pop_mode site_sf ret_mode tls_owns = ok m) ∧
    (site_sf = .None → ret_mode = .None → return_stack.pop_mode site_sf ret_mode tls_owns = ok (!tls_owns))) ∧
  (∀ saved_pc fallback_bias pc bias, core.num.Usize.wrapping_sub pc bias = ok saved_pc →
    return_stack.pop_destination saved_pc (.Some bias) fallback_bias = ok pc ∧
    return_stack.pop_destination saved_pc .None bias = ok pc) ∧
  (∀ pre post done t dead leaving clear, Live.Round (pre ++ t :: post) done →
    lifecycle.drained dead leaving clear = ok true →
    Live.Round (pre ++ post) (t :: done) ∧
    ∀ u ∈ pre ++ t :: post, u ≠ t → u ∈ pre ++ post ∧ u ∉ t :: done) ∧
  (∀ state pc start finish,
    lifecycle.slot_parked_outside state pc start finish =
      ok (decide (state ≠ 0#usize ∧ (state &&& 2147483648#usize) = 0#usize ∧
          pc ≠ 0#usize ∧ (pc < start ∨ finish ≤ pc)))) ∧
  (∀ state tid,
    lifecycle.slot_invite_action state tid =
      ok (if (state &&& ~~~2147483648#usize) ≠ tid then 0#i32
          else if (state &&& 2147483648#usize) ≠ 0#usize then abi.EBUSY
          else 1#i32)) ∧
  (System.Platform.numBits = 64 → ∀ mask sig, ∃ b, maps.signal_is_blocked mask sig = ok b ∧
    ((sig = 0#usize ∨ sig > 64#usize) → b = true) ∧
    (1 ≤ sig.val → sig.val ≤ 64 →
      b = ((mask &&& UScalar.mk (1#usize.bv <<< (sig.val - 1))) != 0#usize))) ∧
  (∀ line : Slice Std.U8, line.val.getLast? ≠ some 10#u8 →
    (∀ skip, maps.stat_field line skip = ok .None) ∧
    maps.parse_stat_starttime line = ok .None) ∧
  (∀ line skip token, maps.stat_field line skip = ok (.Some token) →
    Live.StatToken line skip.val token) ∧
  (∀ line time, maps.parse_stat_starttime line = ok (.Some time) →
    ∃ token, Live.StatToken line 19 token ∧ maps.parse_uint token 10#u32 = ok (.Ok time)) ∧
  (∀ data, Live.DirentResult data (Live.reclen data) (maps.parse_dirent64 data)) ∧
  (System.Platform.numBits = 64 → ∀ (bytes : Slice U8) (r : U32),
    if bytes.val ≠ [] ∧ (r = 10#u32 ∨ r = 16#u32) then
      Live.UIntResult r.val bytes.val 0 (maps.parse_uint bytes r)
    else maps.parse_uint bytes r = ok (.Err abi.EBUSY)) ∧
  (System.Platform.numBits = 64 → ∀ tid, ∃ buf start,
    maps.format_proc_status tid = ok (buf,start) ∧ Live.StatusPath tid buf start) ∧
  (∀ p ∈ Flow.Runtime.parkEvents, Flow.OnlyEvents p.1 p.2) ∧
  (∀ p ∈ Flow.Runtime.parkEvents, ∀ e ∈ Flow.Runtime.procEvents, Flow.Excludes p.1 e) ∧
  (∀ p : Isa.Addr,
    (((X86Dispatcher.scan X86Dispatcher.stack_returnCode 8).take 5).map fun x => X86Dispatcher.deltaSP x.2).sum = (-128 : Isa.Addr) ∧
    p + 8 + (-128 : Isa.Addr) + (-8 : Isa.Addr) = p - 128) ∧
  (∀ p : Isa.Addr, p &&& 15 = 8 →
    ((X86Dispatcher.scan (X86Dispatcher.stack_enterCode.take 9) 4).map fun x => X86Dispatcher.deltaSP x.2).sum = (-16 : Isa.Addr) ∧
    ((X86Dispatcher.scan (X86Dispatcher.stack_fast_enterCode.drop 31) 4).map fun x => X86Dispatcher.deltaSP x.2).sum = (-16 : Isa.Addr) ∧
    (p - 16 : Isa.Addr) &&& 15 = 8) ∧
  (∀ p : Isa.Addr, p &&& 15 = 0 →
    (X86Dispatcher.scan X86Dispatcher.stack_fast_returnCode 24)[12]? = some (5, .jump true false 0) ∧
    (X86Dispatcher.scan X86Dispatcher.stack_fast_returnCode 24)[19]? = some (1, .ret 0) ∧
    (((X86Dispatcher.scan X86Dispatcher.stack_fast_returnCode 24).take 12).map fun x => X86Dispatcher.deltaSP x.2).sum = (-48 : Isa.Addr) ∧
    ((((X86Dispatcher.scan X86Dispatcher.stack_fast_returnCode 24).drop 13).take 6).map fun x => X86Dispatcher.deltaSP x.2).sum = (56 : Isa.Addr) ∧
    (p + (-48 : Isa.Addr)) &&& 15 = 0 ∧
    (p + (-48 : Isa.Addr) + (56 : Isa.Addr)) &&& 15 = 8 ∧
    p + (-48 : Isa.Addr) + (56 : Isa.Addr) = p + 8) ∧
  (∀ busy fx resume,
    X86Dispatcher.darwinEntryCode.take 32 = X86Dispatcher.entryCode.take 32 ∧
    X86Dispatcher.darwinEntryCode.drop 47 = X86Dispatcher.entryCode.drop 48 ∧
    X86Dispatcher.restored busy fx ((X86Dispatcher.route busy fx resume).foldl X86Dispatcher.trace {}) = true) ∧
  (∀ s t, s.fault = false → s.halted = false → t.fault = false → t.halted = false →
    X86Dispatcher.fetched s (((X86Dispatcher.scan X86Dispatcher.stack_int_returnCode 16).drop 3).take 6) →
    X86Dispatcher.fetched t (((X86Dispatcher.scan X86Dispatcher.stack_int_returnCode 16).drop 10).take 3) →
    (X86_64.steps s 6).xsave_state = s.xsave_state ∧ (X86_64.steps t 3).xsave_state = t.xsave_state) ∧
  (∀ s t, s.fault = false → t.fault = false → s.sp &&& 15 = 0 →
    AArch64Dispatcher.fetched s ((AArch64Dispatcher.stack_fast_returnCode.drop 3).take 10) →
    AArch64Dispatcher.fetched t ((AArch64Dispatcher.stack_fast_returnCode.drop 14).take 8) →
    (AArch64.steps s 10).sp = s.sp - 144 ∧ (AArch64.steps t 8).sp = t.sp + 144) ∧
  (∀ s t, s.fault = false → t.fault = false → s.sp &&& 15 = 0 →
    AArch64Dispatcher.fetched s ((AArch64Dispatcher.stack_int_returnCode.drop 3).take 8) →
    AArch64Dispatcher.fetched t ((AArch64Dispatcher.stack_int_returnCode.drop 12).take 6) →
    (AArch64.steps s 8).q = s.q ∧ (AArch64.steps t 6).q = t.q) ∧
  (∀ s, s.fault = false → s.sp &&& 15 = 0 →
    AArch64Dispatcher.fetched s (AArch64Dispatcher.stack_enterCode.take 10) →
    (AArch64.steps s 10).sp = s.sp - 16) ∧
  (∀ s t, s.fault = false → t.fault = false → s.sp &&& 15 = 0 →
    AArch64Dispatcher.fetched s (AArch64Dispatcher.bridgeCode.take 5) →
    AArch64Dispatcher.fetched t ((AArch64Dispatcher.bridgeCode.drop 6).take 4) →
    (AArch64.steps s 5).sp = s.sp - 32 ∧ (AArch64.steps t 4).sp = t.sp + 32) ∧
  (type_of% Flow.Runtime.attach_2_slots_before_guard_bind) ∧
  (type_of% Flow.Runtime.toggle_slots_before_guard_bind) ∧
  (type_of% Flow.Runtime.recover_before_single_thread_commit) ∧
  (type_of% Flow.Runtime.event_bound_before_wait) ∧
  (type_of% Flow.Runtime.event_wait_before_yield) ∧
  (type_of% Flow.Runtime.stat_read_before_slice) ∧
  (type_of% Flow.Runtime.writer_store_before_park) ∧
  (type_of% Flow.Runtime.park_before_commit) ∧
  (type_of% Flow.Runtime.parked_check_before_commit) ∧
  (type_of% Flow.Runtime.clock_before_commit) ∧
  (type_of% Flow.Runtime.parked_recheck_before_return) ∧
  (type_of% Flow.Runtime.release_before_writer_clear) ∧
  (type_of% Flow.Runtime.writer_clear_before_unlock) ∧
  (type_of% Flow.Runtime.cleanup_before_unlock) ∧
  (type_of% Flow.Runtime.attach_2_change_guarded) ∧
  (type_of% Flow.Runtime.toggle_change_guarded) ∧
  (type_of% Flow.Runtime.linux_quiesced_change) ∧
  Flow.Guarded Flow.Runtime.atomic_mutate 2 "core::ops::function::FnOnce::call_once" 0 "core::sync::atomic::fetch_or" "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" ∧
  Flow.Guarded Flow.Runtime.route 11 "verihook::sys::pop" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" ∧
  Flow.Guarded Flow.Runtime.route 18 "verihook::sys::reserve_leave" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" ∧
  (Flow.Guarded Flow.Runtime.route 14 "verihook::sys::invoke" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" ∧
    Flow.Guarded Flow.Runtime.route 15 "verihook::sys::invoke" 2 "verihook::sys::atomic::enter" "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)") ∧
  Flow.MustReachBefore Flow.Runtime.attach_2 21 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" ∧
  Flow.MustReachBefore Flow.Runtime.attach_2 21 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" ∧
  Flow.MustReachBefore Flow.Runtime.toggle 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "Return" ∧
  Flow.MustReachBefore Flow.Runtime.toggle 4 "Drop(verihook::sys::atomic::MutexGuard::DropGlue)" "UnwindResume" ∧
  Flow.MustReachBefore Flow.Runtime.atomic_mutate 1 "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" "Return" ∧
  Flow.MustReachBefore Flow.Runtime.atomic_mutate 1 "Drop(verihook::sys::atomic::DirtyGuard::DropGlue)" "UnwindResume" ∧
  Flow.MustReachBefore Flow.Runtime.route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "Return" ∧
  Flow.MustReachBefore Flow.Runtime.route 3 "Drop(verihook::sys::atomic::ReentrantLease::DropGlue)" "UnwindResume" ∧
  Flow.MustReachBefore Flow.Runtime.ops_patch_text_ops 24 "verihook::ops::TextOs::restore_mask" "Return" ∧
  Flow.MustReachBefore Flow.Runtime.os_with_proc 4 "verihook::sys::os::sys" "Return"

theorem boundary_guarantees : BoundaryGuarantees := by
  refine ⟨runtime_guarantees, ⟨
      @intel_rust_dispatch,
      @arm_rust_dispatch,
      @X86Dispatcher.vector_steps,
      @X86Dispatcher.save_encodings,
      @X86Dispatcher.fx_roundtrip,
      @X86Dispatcher.xsave_frame,
      @X86Dispatcher.entry_landing,
      @AArch64Dispatcher.entry_landing,
      @X86_64.ibt_fault,
      @AArch64.bti_words,
      @AArch64.bti_fault,
      @AArch64.pac_roundtrip,
      Live.retry_spec, Live.publication_spec, clock_ns_spec, owner_pid_spec, sign_sp_spec,
      return_mode_spec, original_spec, saved_pc_spec, carrier_address_spec, stub_spec, resolve_spec,
      Flow.Runtime.publication_order⟩,
    operand_guarantees, adapter_guarantees, emission_guarantees, stack_guarantees,
    Flow.Runtime.path_guarantees, short_target_guarantees, OS.resource_abi, @OS.exchange_disjoint, @OS.boundary_trace, @OS.verified_protect, @OS.relro_restored, @OS.read_safe,
    darwin_unwind_contract, darwin_protect_rollback,
    ⟨X86Dispatcher.edge_stubs_decoded.2.2.2.2.2.1, AArch64Dispatcher.bridge_bytes.1⟩,
    ⟨AArch64Dispatcher.darwin_structure.2.2.2.2.1, AArch64Dispatcher.darwin_structure.2.2.2.2.2.1⟩,
    ⟨X86Dispatcher.darwin_structure.2.2.1, X86Dispatcher.darwin_structure.2.2.2.2.1⟩,
    stack_frame_unwind_contract,
    ⟨X86Dispatcher.stack_frame_stubs_decoded.2.2.2.2.2.2.1,
     AArch64Dispatcher.stack_frame_stubs_decoded.2.2.2.2.1⟩,
    fun s => (stack_return_sentinels s).2.2.2.2.1,
    fun arm entry vec => (fast_sp_offset_spec arm entry vec).1,
    fun flags m h => mode_valid flags m h,
    fun pc flags got arm p h => plan_stack_frame pc flags got arm p h,
    fun p intOnly => AArch64Dispatcher.stack_return_modifier p intOnly,
    fun sp tls_owns => (Retention.owns_frame_spec sp sp tls_owns).2.2.1,
    fun f g i d site sp pc carrier bias push save =>
      (Retention.peek_top_saved f g i d site sp pc carrier bias false push save).2.1,
    parse_line_spec,
    push_line_spec, cover_spec,
    read_disp_spec, decode_meta_length,
    StackArgs.is_x86_grp_spec, StackArgs.is_x86_vec_spec, StackArgs.is_x86_noop_spec,
    StackArgs.is_x86_byte_op_spec, StackArgs.is_arm_reg_alu_spec,
    StackArgs.range_ok_sound, StackArgs.mem_access_sound,
    StackArgs.step_x86_sound, StackArgs.step_arm_sound,
    StackArgs.push_target_sound, StackArgs.register_only_sound,
    Sync.encode_owner_spec,
    Sync.encode_mutex_spec,
    fun prev => (Sync.needs_wake_spec prev).1,
    Sync.darwin_wait_micros_bounds,
    fun word pid tid att el tmo =>
      let hs := Sync.mutex_step_safety word pid tid att el tmo
      let hb := Sync.mutex_step_bounded word pid tid att el tmo
      ⟨Sync.mutex_step_result word pid tid att el tmo,
       hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2,
       hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩,
    @Sync.gate_trace_never_poisons, @Sync.gate_trace_always_recoverable,
    @Sync.mutex_trace_mutual_exclusion, @Sync.mutex_trace_same_pid_never_poisons,
    @Sync.mutex_trace_reentry_fails_immediately, @Sync.mutex_trace_unlock_wakes_waiters,
    Sync.event_should_wait_spec,
    Sync.poll_should_continue_spec,
    Retention.pop_mode_spec,
    fun sp fb pc bias h => (Retention.pop_destination_spec sp fb .None).2.2 pc bias h,
    @Live.partial_drain_preserves_pending,
    Live.slot_parked_outside_spec,
    Live.slot_invite_action_spec,
    Live.signal_is_blocked_spec,
    Live.stat_unterminated,
    Live.stat_field_spec,
    Live.parse_stat_starttime_spec,
    Live.parse_dirent64_spec,
    Live.parse_uint_spec,
    Live.format_proc_status_spec,
    Flow.Runtime.park_only_events,
    Flow.Runtime.park_excludes_proc,
    X86Dispatcher.stack_return_sp_balance,
    X86Dispatcher.stack_enter_frame_balance,
    X86Dispatcher.stack_fast_return_balance,
    X86Dispatcher.darwin_frame_round_trip,
    fun s t sr srun tr trun pre post =>
      let h := X86Dispatcher.stack_int_return_steps s t sr srun tr trun pre post
      ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
    fun s t sr tr al pre post =>
      let h := AArch64Dispatcher.stack_fast_return_steps s t sr tr al pre post
      ⟨h.2.2.1, h.2.2.2.2.2.1⟩,
    fun s t sr tr al pre post =>
      let h := AArch64Dispatcher.stack_int_return_steps s t sr tr al pre post
      ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun s sr al load => (AArch64Dispatcher.stack_enter_frame_balance s sr al load).2.1,
    fun s t sr tr al pre post =>
      let h := AArch64Dispatcher.bridge_frame_balance s t sr tr al pre post
      ⟨h.2.2.1, h.2.2.2.2.2.1⟩,
    Flow.Runtime.attach_2_slots_before_guard_bind,
    Flow.Runtime.toggle_slots_before_guard_bind,
    Flow.Runtime.recover_before_single_thread_commit,
    Flow.Runtime.event_bound_before_wait,
    Flow.Runtime.event_wait_before_yield,
    Flow.Runtime.stat_read_before_slice,
    Flow.Runtime.writer_store_before_park,
    Flow.Runtime.park_before_commit,
    Flow.Runtime.parked_check_before_commit,
    Flow.Runtime.clock_before_commit,
    Flow.Runtime.parked_recheck_before_return,
    Flow.Runtime.release_before_writer_clear,
    Flow.Runtime.writer_clear_before_unlock,
    Flow.Runtime.cleanup_before_unlock,
    Flow.Runtime.attach_2_change_guarded,
    Flow.Runtime.toggle_change_guarded,
    Flow.Runtime.linux_quiesced_change,
    Flow.Runtime.sync_mutate_body_guarded,
    Flow.Runtime.route_pop_guarded, Flow.Runtime.route_reserve_leave_guarded,
    Flow.Runtime.route_callback_guarded,
    Flow.Runtime.attach_2_drops_guard_on_return,
    Flow.Runtime.attach_2_drops_guard_on_unwind,
    Flow.Runtime.toggle_drops_guard_on_return,
    Flow.Runtime.toggle_drops_guard_on_unwind,
    Flow.Runtime.sync_mutate_drops_dirty_on_return,
    Flow.Runtime.sync_mutate_drops_dirty_on_unwind,
    Flow.Runtime.route_drops_lease_on_return,
    Flow.Runtime.route_drops_lease_on_unwind,
    Flow.Runtime.signal_guard_restores_on_return,
    Flow.Runtime.with_proc_closes_fd_on_return⟩

namespace Flow.Runtime

-- Project just the release write and the acquire read of a successful
-- handoff. The CFG certificates also check their argument positions.
def orderSites : Cell → Option ((Body × Nat × Nat) × (Body × Nat × Nat))
  | .control => some ((atomic_swap,0,134),(atomic_cas_u64,1,28))
  | .quiesceLock => some ((atomic_store,0,131),(atomic_cas_u32,0,199))
  | .wake => some ((atomic_signal_all,0,115),(atomic_signaled,0,100))
  | .slotPc _ | .slotTid _ | .slotStart _ | .writerPid | .writerTid | .pendingSig =>
      some ((atomic_store_release,0,150),(atomic_load_acquire,0,97))
  | _ => none

def halves (c : Cell) : Option (Kind × Kind) := do
  let ((w,i,x),(r,j,y)) ← orderSites c
  return (if operationAt w i x "Ordering::Release {" then .stlr else .write,
          if operationAt r j y "Ordering::Acquire {" then .ldar else .read)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem orders_checked (c : Cell) (present : (orderSites c).isSome) :
    halves c = some (.stlr,.ldar) := by
  have word : halves .pendingSig = some (.stlr,.ldar) := by decide +kernel
  cases c with
  | control | quiesceLock | wake => decide +kernel
  | slotTid | slotStart | slotPc | writerPid | writerTid | pendingSig => exact word
  | _ => exact (Bool.false_ne_true present).elim

theorem mir_handoff {E : Type} (g : Graph E) (w r : E)
    (projection : halves (g.loc w) = some (g.kind w,g.kind r))
    (reads : g.rf w r) (remote : g.thread w ≠ g.thread r) :
    sw g w r ∧ hb g w r ∧ ob g w r := by
  have present : (orderSites (g.loc w)).isSome := by
    cases eq : orderSites (g.loc w) with
    | none => simp [halves,eq] at projection
    | some => rfl
  rw [orders_checked _ present] at projection
  obtain ⟨release,acquire⟩ := Prod.mk.inj (Option.some.inj projection)
  have sync : sw g w r := ⟨.inl release.symm,reads,acquire.symm⟩
  exact ⟨sync,.one (.inr sync),.one (.inr (.inl ⟨reads,remote⟩))⟩

theorem mir_publication {E : Type} (g : Graph E) (w unlock claim r : E)
    (cell : Protected (g.loc unlock) (g.loc w))
    (projection : halves (g.loc unlock) = some (g.kind unlock,g.kind claim))
    (prior : g.po w unlock) (reads : g.rf unlock claim)
    (remote : g.thread unlock ≠ g.thread claim) (later : g.po claim r)
    (wr : store g w) (rd : WeakMemory.load g r) (same : g.loc w = g.loc r) :
    (RC11 g → hb g w r ∧ ¬fr g r w) ∧ (ArmOrder g → ¬fr g r w) ∧
    ((∀ v, ¬g.co w v) → (RC11 g ∨ ArmOrder g) → g.input r = g.val w) := by
  have edge := (mir_handoff g unlock claim projection reads remote).1
  exact lock_visibility g w unlock claim r cell prior edge.1 reads edge.2.2 remote later wr rd same

open Multi in
theorem mir_park_poll {E : Type} (g : Graph E) (k : Kernel) (interrupted s : OsState) (t : U32)
    (i : Lane) (idx : Usize) (index : idx.val = i.val) (clear save poll : E)
    (projection : halves (.slotPc i) = some (g.kind save,g.kind poll))
    (slot : g.loc poll = .slotPc i) (reset : g.loc clear = .slotPc i)
    (before : g.po clear poll) (wr : store g clear) (zero : g.val clear = 0)
    (write : g.val save = ((interrupted.park t idx).shared.slots i).saved_pc.val)
    (read : g.input poll = (s.shared.slots i).saved_pc.val)
    (nonzero : g.input poll ≠ 0) (single : ∀ v, g.co clear v → ¬hb g poll v → v = save)
    (writers : ∀ v, store g v → g.loc v = g.loc poll → Releases (g.kind v))
    (rc : RC11 g) :
    sw g save poll ∧ (s.shared.slots i).saved_pc = (interrupted.threads t).pc ∧
    quiesce.Wait.check (adapter k) (.Pc idx (UScalar.cast .Usize s.pid)) s.shared =
      ok (.Ok true,s.shared) := by
  rw [orders_checked (.slotPc i) rfl] at projection
  obtain ⟨rel,acq⟩ := Prod.mk.inj (Option.some.inj projection)
  obtain ⟨edge,_,value,_⟩ := pc_visibility g i clear save poll slot acq.symm nonzero zero
    before wr (reset.trans slot.symm) rel.symm single writers rc
  have saved : ((interrupted.park t idx).shared.slots i).saved_pc = (interrupted.threads t).pc := by
    simp [OsState.park,Shared.put,index]
  have access : s.shared.read idx = s.shared.slots i := by
    rw [Shared.read,dite_eq_left (show idx.val < 1024 by omega)]
    exact congrArg s.shared.slots (Fin.ext index)
  have nz : (s.shared.slots i).saved_pc ≠ 0#usize := by
    intro h
    apply nonzero
    rw [read,h]
    rfl
  refine ⟨edge,UScalar.eq_of_val_eq (read.symm.trans (value.trans (write.trans
    (congrArg UScalar.val saved)))),?_⟩
  rw [QuiesceOps.pc_check (adapter k) s.shared s.shared idx _ (s.shared.slots i).saved_pc
    (by simp [adapter,access]),ite_eq_left (bne_iff_ne.mpr nz)]

open Multi in
theorem mir_resume {E : Type} (g : Graph E) {k sys s} (trace : MtTrace k sys s)
    (t : U32) (i n mask : Usize) (parked : (s.threads t).parked_state = some i)
    (count : (s.threads t).waits = n.val) (bit : quiesce.LEAVING = ok mask)
    (old patch completed wake read ret fetch : E)
    (text : g.loc patch = .text) (cell : g.loc wake = .wake) (signal : g.val wake = 1)
    (projection : halves .wake = some (g.kind wake,g.kind read))
    (receiver : g.thread read = t.val) (observed : g.input read = s.shared.wake.val)
    (maintenance : g.icache patch completed) (before : g.po completed wake)
    (rf : g.rf wake read) (remote : g.thread wake ≠ g.thread read)
    (after : g.po read ret) (resume : g.po ret fetch) (win : Window g old patch fetch)
    (context : ∀ x, g.icache x wake → sw g wake read → g.icache x ret)
    (order : FetchOrder g) (coh : Coherence g) :
    g.thread fetch = t.val ∧ MtTrace k sys (s.resume t i mask) ∧ hb g completed ret ∧ ob g completed ret ∧
      g.input fetch = g.val patch := by
  rw [orders_checked .wake rfl] at projection
  obtain ⟨rel,acq⟩ := Prod.mk.inj (Option.some.inj projection)
  have value := (coh.value rf).2.2.2
  have nz : s.shared.wake ≠ 0#u32 := by
    intro h
    rw [observed,h,signal] at value
    exact Nat.zero_ne_one value
  have check : WaitTest s t i n (fun _ _ => 0#isize) false :=
    ⟨parked,count,by rw [Sync.event_should_wait_spec]; simp [nz]⟩
  exact ⟨(coh.localOrder (coh.poTrans after resume)).symm.trans receiver,
    .next trace (.peer t _ (.leave i n mask _ check bit)),
    wake_visibility g old patch completed wake read ret fetch text cell signal maintenance before
      rel.symm rf acq.symm remote after resume win context order⟩

end Flow.Runtime

def ConcurrencyGuarantees : Prop :=
  (type_of% @Flow.Runtime.control_orders) ∧
  (type_of% @Flow.Runtime.gate_orders) ∧
  (type_of% @Flow.Runtime.wake_orders) ∧
  (type_of% @Flow.Runtime.slot_orders) ∧
  (type_of% @Flow.Runtime.mir_park_poll) ∧
  (type_of% @Flow.Runtime.mir_resume) ∧
  (type_of% @Flow.Runtime.mir_handoff) ∧
  (type_of% @Flow.Runtime.mir_publication) ∧
  (type_of% @WeakMemory.lock_visibility) ∧
  (type_of% @WeakMemory.pc_visibility) ∧
  (type_of% @WeakMemory.arm_pc_visibility) ∧
  (type_of% @WeakMemory.wake_visibility) ∧
  (type_of% @inline_hook_core.Multi.exclusion) ∧
  (type_of% @inline_hook_core.Multi.fork_snapshot) ∧
  (type_of% @inline_hook_core.Multi.child_lock) ∧
  (type_of% @inline_hook_core.Multi.retryable) ∧
  (type_of% @inline_hook_core.Multi.recovery_trace) ∧
  (type_of% @inline_hook_core.Multi.round_recovery) ∧
  (type_of% @inline_hook_core.Multi.crash_prefix) ∧
  (type_of% @inline_hook_core.Multi.fork_recovery) ∧
  (type_of% @inline_hook_core.Multi.abandoned) ∧
  (type_of% @inline_hook_core.Multi.peer_preserves) ∧
  (type_of% @inline_hook_core.Multi.park_bound) ∧
  (type_of% @inline_hook_core.Multi.wait_progress) ∧
  (type_of% @inline_hook_core.Multi.writer_dead) ∧
  (type_of% @inline_hook_core.Multi.park_iteration) ∧
  (type_of% @inline_hook_core.Multi.commit_exclusion) ∧
  (type_of% @inline_hook_core.Multi.commit_result) ∧
  (type_of% @inline_hook_core.Multi.settle_result) ∧
  (type_of% @inline_hook_core.Multi.drain_recycled) ∧
  (type_of% @inline_hook_core.Multi.active_slots) ∧
  (type_of% @inline_hook_core.Multi.finish_active) ∧
  (type_of% @inline_hook_core.Multi.retry_progress) ∧
  (type_of% @inline_hook_core.Multi.install_failed_gate) ∧
  (type_of% @inline_hook_core.Multi.retry_held) ∧
  (type_of% @inline_hook_core.Multi.writer_responds) ∧
  (type_of% @inline_hook_core.Multi.pinned)

theorem inline_hook_core.concurrency_guarantees : ConcurrencyGuarantees :=
  ⟨@Flow.Runtime.control_orders,
   @Flow.Runtime.gate_orders,
   @Flow.Runtime.wake_orders,
   @Flow.Runtime.slot_orders,
   @Flow.Runtime.mir_park_poll,
   @Flow.Runtime.mir_resume,
   @Flow.Runtime.mir_handoff,
   @Flow.Runtime.mir_publication,
   @WeakMemory.lock_visibility,
   @WeakMemory.pc_visibility,
   @WeakMemory.arm_pc_visibility,
   @WeakMemory.wake_visibility,
   @inline_hook_core.Multi.exclusion,
   @inline_hook_core.Multi.fork_snapshot,
   @inline_hook_core.Multi.child_lock,
   @inline_hook_core.Multi.retryable,
   @inline_hook_core.Multi.recovery_trace,
   @inline_hook_core.Multi.round_recovery,
   @inline_hook_core.Multi.crash_prefix,
   @inline_hook_core.Multi.fork_recovery,
   @inline_hook_core.Multi.abandoned,
   @inline_hook_core.Multi.peer_preserves,
   @inline_hook_core.Multi.park_bound,
   @inline_hook_core.Multi.wait_progress,
   @inline_hook_core.Multi.writer_dead,
   @inline_hook_core.Multi.park_iteration,
   @inline_hook_core.Multi.commit_exclusion,
   @inline_hook_core.Multi.commit_result,
   @inline_hook_core.Multi.settle_result,
   @inline_hook_core.Multi.drain_recycled,
   @inline_hook_core.Multi.active_slots,
   @inline_hook_core.Multi.finish_active,
   @inline_hook_core.Multi.retry_progress,
   @inline_hook_core.Multi.install_failed_gate,
   @inline_hook_core.Multi.retry_held,
   @inline_hook_core.Multi.writer_responds,
   @inline_hook_core.Multi.pinned⟩

namespace inline_hook_core.Multi

-- Apply the installation and dispatcher postconditions at every OS
-- prefix, including ones reached via fork, signal delivery or cleanup.
def SafeExecution (sys : SystemAssumptions) : Prop :=
  ∀ {k s}, MtTrace k sys s →
    Pinned s.site ∧ Visible s.site.log ∧ RC11 (graph s.site.log) ∧ ArmOrder (graph s.site.log) ∧
    s.guards.length ≤ 1 ∧ s.gates.length ≤ 1 ∧
    (∀ t, s.holding_quiesce t → s.holding_control t) ∧
    (∀ u, MtStep k sys s u → ∀ h, s.site.live = none → u.site.live = some h →
      InstalledSafely s u h) ∧
    (∀ a v, Step sys s.site a v → SafeStep sys s.site v a) ∧
    (∀ h n v, Step sys s.site (.reclaim h n) v →
      current s.site.log .active = 0 ∧ s.site.pins = [] ∧ v.live = none ∧ v.pins = []) ∧
    (∀ p q v, Step sys s.site (.leave p q) v → s.site.live ≠ none ∧ p ∈ s.site.pins)

theorem safe_execution (sys : SystemAssumptions) : SafeExecution sys := by
  intro k s run
  obtain ⟨_,history⟩ := (invariant run).2.2.2.2.2
  obtain ⟨pins,vis,_,rc,arm,_⟩ := trace_to_graph history
  obtain ⟨control,gate,order,_⟩ := exclusion run
  refine ⟨pins,vis,rc,arm,control,gate,order,fun _ step => commit_exclusion run step,
    fun _ _ step => safe_step history step,?_,?_⟩
  · intro h n v step
    obtain ⟨_,_,empty,_,gone,_⟩ := safe_step history step
    exact ⟨by rw [pins.1,empty]; rfl,empty,gone,(step_pinned pins step).empty gone⟩
  · intro p q v step
    obtain ⟨_,_,held,live,_⟩ := safe_step history step
    exact ⟨live,held⟩

end inline_hook_core.Multi

def NonDestruction (sys : SystemAssumptions) (xs : WeakMemory.History) (s : World) :=
  Pinned s ∧ Visible s.log ∧ RC11 (graph s.log) ∧ ArmOrder (graph s.log) ∧
  FetchOrder (graph s.log) ∧ (BoundaryGuarantees ∧ ConcurrencyGuarantees ∧ Multi.SafeExecution sys) ∧
  ∀ b a u, (b,a,u) ∈ xs → Pinned b ∧ SafeStep sys b u a ∧ Pinned u ∧ Visible u.log

theorem universal_non_destruction (sys : SystemAssumptions) {xs s} (run : Trace sys xs s) :
    NonDestruction sys xs s := by
  obtain ⟨pins,vis,coh,rc,arm,fetch⟩ := trace_to_graph run
  refine ⟨pins,vis,rc,arm,fetch,⟨boundary_guarantees,concurrency_guarantees,Multi.safe_execution sys⟩,?_⟩
  clear pins vis coh rc arm fetch
  induction run with
  | start => simp
  | next past op ih =>
    intro b a u mem
    rcases List.mem_cons.mp mem with eq|prior
    · cases eq
      exact ⟨return_sites_pinned past,safe_step past op,return_sites_pinned (.next past op),
        switch_visibility (.next past op)⟩
    exact ih b a u prior
