import InlineHookCore.Verification.StackArgs
import InlineHookCore.Isa.X86Relocation
import InlineHookCore.Isa.PublicIsaRefinement

namespace inline_hook_core.StackArgs
open CoreModels Aeneas Isa
open Aeneas.Std hiding namespace core alloc
open RustM
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

def init (pos : Usize) : stack_args.St := ⟨pos,0#i32,1#i32,0#i32,false⟩

-- Bounds use integer arithmetic. The frame and the caller window must fit
-- in the same linear address space, even though ISA additions wrap.
structure Entry where
  sp : Addr
  fp : Addr
  mem : Memory
  window : Nat
  room : 2^31 ≤ sp.toNat
  fits : sp.toNat + window ≤ 2^64
  fpOutside : ¬ (sp.toNat ≤ fp.toNat ∧ fp.toNat < sp.toNat + window)

def Entry.atOff (e : Entry) (i : Int) := e.sp + BitVec.ofInt 64 i
def Entry.caller (e : Entry) (p : Addr) :=
  e.sp.toNat ≤ p.toNat ∧ p.toNat < e.sp.toNat + e.window
def Entry.data (e : Entry) (v : Addr) := v ≠ e.fp ∧ ¬ e.caller v
def Entry.intact (e : Entry) (m : Memory) := ∀ a, e.caller a → m a = e.mem a
-- Tag 1 admits an unknown full-width stack load, including ordinary data.
def Entry.maybeFP (e : Entry) (v : Addr) := v = e.fp ∨ e.data v

theorem Entry.maybeFP.outside {e : Entry} {v} (h : e.maybeFP v) : ¬ e.caller v := by
  rcases h with rfl|data
  · exact e.fpOutside
  · exact data.2

def Entry.slot (e : Entry) (m : Memory) (i : Int) :=
  i < 0 → e.maybeFP (read m (e.atOff i) 8)

theorem offset_nat (e : Entry) (i : Int) (lo : -(2^31) ≤ i) (hi : i ≤ 0) :
    (e.atOff i).toNat = (↑e.sp.toNat + i : Int).toNat := by
  have room := e.room
  have top := e.sp.isLt
  unfold Entry.atOff
  rw [← show BitVec.ofNat 64 e.sp.toNat = e.sp by simp, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add,
    BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

-- The stack case has only a signed operand bound. Separation of an
-- external (including RIP-relative) address is an environment obligation.
inductive Region (e : Entry) (p : Addr) (n : Nat) : Prop where
  | stack (i : Int) (address : p = e.atOff i) (lo : -(2^31) ≤ i) (hi : i + n ≤ 0)
  | external (away : ∀ a, e.caller a → n ≤ (a-p).toNat)

theorem range_region (e : Entry) (base disp width floor lo hi : I32)
    (okRange : stack_args.range_ok base disp width floor = ok (some (lo,hi))) :
    Region e (e.atOff base.val + BitVec.ofInt 64 disp.val) width.val.toNat := by
  obtain ⟨pos,left,right,_,_,bound⟩ := range_ok_sound _ _ _ _ _ _ okRange
  apply Region.stack lo.val
  · simp only [Entry.atOff,left,BitVec.ofInt_add,BitVec.add_assoc]
  · scalar_tac
  · omega

theorem Region.away {e p n} (r : Region e p n) (a : Addr) (ha : e.caller a) :
    n ≤ (a-p).toNat := by
  cases r with
  | external apart => exact apart a ha
  | stack i address lo hi =>
    subst p
    have eq := offset_nat e i lo (by omega)
    have room := e.room
    have ge := ha.1
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega

-- Extensional memory-transition certificate. Even a same-value write can
-- satisfy nil. IntelWrites and ArmWrites separately bound instruction footprints.
inductive Stores (e : Entry) : Memory → Int → Memory → Int → Prop where
  | nil (m i) : Stores e m i m i
  | put {m i p} {n : Nat} (v : BitVec (n*8)) (bounds : Region e p n)
      (apart : i < 0 → ∀ j : Nat, j < 8 → n ≤ (e.atOff i + BitVec.ofNat 64 j - p).toNat) :
      Stores e m i (Isa.write m p n v) i
  | clear {m i p} {n : Nat} (v : BitVec (n*8)) (bounds : Region e p n) :
      Stores e m i (Isa.write m p n v) 0
  | spill {m i j v} (value : e.maybeFP v) (lo : -(2^31) ≤ j) (hi : j + 8 ≤ 0) :
      Stores e m i (Isa.write m (e.atOff j) 8 v) j
  | seq {m i t j u k} : Stores e m i t j → Stores e t j u k → Stores e m i u k

theorem Stores.preserves {e m i t j} (writes : Stores e m i t j)
    (orig : e.intact m) (slot : e.slot m i) : e.intact t ∧ e.slot t j := by
  induction writes with
  | nil => exact ⟨orig,slot⟩
  | put v bounds apart =>
    exact ⟨fun a h => (unchanged _ _ _ _ _ (bounds.away a h)).trans (orig a h),
      fun neg => by
        rw [read_preserved _ _ _ _ fun l hl => unchanged _ _ _ _ _ (apart neg l hl)]
        exact slot neg⟩
  | clear v bounds =>
    exact ⟨fun a h => (unchanged _ _ _ _ _ (bounds.away a h)).trans (orig a h),
      fun neg => absurd neg (by decide)⟩
  | @spill m i j v value lo hi =>
    have r : Region e (e.atOff j) 8 := .stack j rfl lo hi
    exact ⟨fun a h => (unchanged _ _ _ _ _ (r.away a h)).trans (orig a h),
      fun _ => by rw [roundtrip]; exact value⟩
  | seq _ _ first second =>
    obtain ⟨mid,h⟩ := first orig slot
    exact second mid h

-- Projection drops flags, PC and vector registers. The other bank excludes
-- SP and FP. Keep the actual values, including Arm's link register.
structure View where
  sp : Addr
  fp : Addr
  mem : Memory
  other : Addr → Prop

def intel (s : X86_64.State) : View :=
  ⟨s.gpr 4,s.gpr 5,s.mem,fun v => ∃ i, i ≠ 4 ∧ i ≠ 5 ∧ s.gpr i = v⟩
def arm64 (s : AArch64.State) : View :=
  ⟨s.sp,s.x 29,s.mem,fun v => ∃ i, i ≠ 29 ∧ s.x i = v⟩

structure Refines (e : Entry) (st : stack_args.St) (s : View) : Prop where
  wf : StWf st
  sp : s.sp = e.atOff st.sp.val
  localFP : st.fp.val ≤ 0 → s.fp = e.atOff st.fp.val
  opaqueFP : st.fp = 1#i32 → e.maybeFP s.fp
  dataFP : st.fp = 2#i32 → e.data s.fp
  saved : e.slot s.mem st.saved.val
  args : e.intact s.mem
  regs : ∀ v, s.other v → e.data v

def RefinesX86 (e : Entry) (st : stack_args.St) (s : X86_64.State) := Refines e st (intel s)
def RefinesArm (e : Entry) (st : stack_args.St) (s : AArch64.State) := Refines e st (arm64 s)

theorem entry_refines (e : Entry) (pos : Usize) (s : View)
    (sp : s.sp = e.sp) (fp : s.fp = e.fp) (mem : s.mem = e.mem)
    (args : ∀ v, s.other v → e.data v) : Refines e (init pos) s := by
  refine ⟨by simp [StWf,init],by simpa [init,Entry.atOff],?_,fun _ => .inl fp,?_,?_,?_,args⟩
  · simp [init]
  · simp [init]
  · simp [Entry.slot,init]
  · exact fun a _ => congrFun mem a

-- Relative address equations only. With Refines, unrestricted SP displacement
-- makes Derived equivalent to v = e.atOff i. It does not check decoded operands.
inductive Derived (st : stack_args.St) (s : View) : Int → Addr → Prop where
  | sp (d : Int) : Derived st s (st.sp.val + d) (s.sp + BitVec.ofInt 64 d)
  | fp (d : Int) (localBase : st.fp.val ≤ 0) :
      Derived st s (st.fp.val + d) (s.fp + BitVec.ofInt 64 d)

theorem Derived.address {e st s i v} (h : Derived st s i v) (old : Refines e st s) :
    v = e.atOff i := by
  cases h with
  | sp d => simp only [old.sp,Entry.atOff,BitVec.ofInt_add,BitVec.add_assoc]
  | fp d localBase => simp only [old.localFP localBase,Entry.atOff,BitVec.ofInt_add,BitVec.add_assoc]

inductive FrameValue (e : Entry) (st : stack_args.St) (s : View) : I32 → Addr → Prop where
  | keep : FrameValue e st s st.fp s.fp
  | set {i : I32} {v} (localFP : i.val ≤ (0 : Int)) (base : Derived st s i.val v) :
      FrameValue e st s i v
  | reload (neg : st.saved.val < 0) :
      FrameValue e st s 1#i32 (read s.mem (e.atOff st.saved.val) 8)
  | stackData {v} (fresh : e.data v) : FrameValue e st s 1#i32 v
  | data {v} (fresh : e.data v) : FrameValue e st s 2#i32 v

-- Conditional post-state obligations. Under Refines the values field is
-- equivalent to requiring e.data for every other output GPR.
structure Transfer (e : Entry) (st u : stack_args.St) (s t : View) : Prop where
  stack : Derived st s u.sp.val t.sp
  frame : FrameValue e st s u.fp t.fp
  writes : Stores e s.mem st.saved.val t.mem u.saved.val
  values : ∀ v, t.other v → s.other v ∨ e.data v

theorem Transfer.sound {e st u s t} (h : Transfer e st u s t) (old : Refines e st s)
    (wf : StWf u) : Refines e u t := by
  obtain ⟨args,slot⟩ := h.writes.preserves old.args old.saved
  have fp {i v} (f : FrameValue e st s i v) :
      (i.val ≤ 0 → v = e.atOff i.val) ∧ (i = 1#i32 → e.maybeFP v) ∧
      (i = 2#i32 → e.data v) := by
    cases f with
    | keep => exact ⟨old.localFP,old.opaqueFP,old.dataFP⟩
    | set localFP base =>
      refine ⟨fun _ => base.address old,?_,?_⟩ <;> intro eq <;> simp [eq] at localFP
    | reload neg => simp [old.saved neg]
    | stackData fresh => simp [Entry.maybeFP,fresh]
    | data fresh => simp [fresh]
  obtain ⟨a,b,c⟩ := fp h.frame
  exact ⟨wf,h.stack.address old,a,b,c,slot,args,fun v hv => (h.values v hv).elim (old.regs v) id⟩

theorem Derived.same (st s) : Derived st s st.sp.val s.sp := by
  simpa using Derived.sp (st := st) (s := s) 0

theorem Transfer.same {e st s} (pos : Usize) :
    Transfer e st {st with pos} s s :=
  ⟨.same _ _,.keep,.nil _ _,fun _ h => .inl h⟩

-- Connect a real checked store to the byte semantics. Partial overwrites
-- of an active spill cannot discharge the extracted store premise.
theorem checked_store {e st s} (old : Refines e st s) (u : stack_args.St) (lo hi : I32)
    (n : Nat) (v : BitVec (n*8)) (fp : Bool)
    (len : hi.val = lo.val + n) (positive : 0 < n) (bound : hi.val ≤ 0)
    (value : fp → st.fp ≠ 2#i32 → n = 8 → v.setWidth 64 = s.fp)
    (store : stack_args.mem_store st lo hi fp (decide (n = 8)) = ok (some u)) :
    Stores e s.mem st.saved.val (Isa.write s.mem (e.atOff lo.val) n v) u.saved.val := by
  obtain ⟨_,_,_,_,_,spill,other⟩ := mem_store_sound _ _ _ _ _ _ old.wf (fun _ => bound) store
  have low : -(2^31) ≤ lo.val := by scalar_tac
  by_cases frame : fp = true ∧ st.fp ≠ 2#i32
  · obtain ⟨tag,wide,_,_,_,saved⟩ := spill frame.1 frame.2
    obtain rfl := of_decide_eq_true wide
    have val := value frame.1 frame.2 rfl
    change v = s.fp at val
    rw [saved,val]
    exact .spill (old.opaqueFP tag) low (by omega)
  have r : Region e (e.atOff lo.val) n := .stack _ rfl low (by omega)
  obtain ⟨hit,miss⟩ := other (by cases fp; exact .inl rfl; exact .inr (Classical.byContradiction fun h => frame ⟨rfl,h⟩))
  by_cases overlap : lo.val < hi.val ∧ st.saved.val < 0 ∧ lo.val < st.saved.val + 8 ∧ st.saved.val < hi.val
  · rw [(hit overlap).2.2]
    exact .clear v r
  rw [miss overlap]
  apply Stores.put v r
  intro neg j hj
  have small : -(2^31) ≤ st.saved.val := by scalar_tac
  have slot := old.wf.2.2
  have top : st.saved.val ≤ -8 := by rcases slot with h|h <;> simp_all
  have a := offset_nat e lo.val low (by omega)
  have b := offset_nat e st.saved.val small (by omega)
  have room := e.room
  have fits := e.sp.isLt
  rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
    Nat.mod_eq_of_lt (by omega : (e.atOff st.saved.val).toNat + j < 2^64)]
  omega

section Intel
open X86_64

theorem push_reg (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (r : Reg) (pos : Usize) (lo : I32) (u : stack_args.St) (old : RefinesX86 e st s)
    (delta : lo.val = st.sp.val - 8)
    (store : stack_args.mem_store st lo st.sp (decide (r = 5)) true = ok (some u)) :
    Transfer e st {u with sp := lo, pos} (intel s) (intel (execute s (.push r) next)) := by
  have w := checked_store old u lo st.sp 8 (s.gpr r) (decide (r = 5)) (by omega)
    (by decide) old.wf.1 (by intro eq _ _; rw [of_decide_eq_true eq]; rfl) store
  have fp := (mem_store_sound _ _ _ _ _ _ old.wf (fun _ => old.wf.1) store).2.2.1
  have addr : e.atOff lo.val = s.gpr 4 - 8 := by
    rw [delta,sub_eq_add_neg,Entry.atOff,BitVec.ofInt_add,← BitVec.add_assoc]
    change e.atOff st.sp.val + _ = _
    rw [← old.sp,BitVec.sub_eq_add_neg]
    rfl
  rw [addr] at w
  refine ⟨?_,?_,w,?_⟩
  · change Derived st (intel s) lo.val (s.gpr 4 - 8)
    rw [delta,sub_eq_add_neg,BitVec.sub_eq_add_neg]
    exact .sp (-8)
  · change FrameValue e st (intel s) u.fp (s.gpr 5)
    rw [fp]
    exact .keep
  · rintro _ ⟨i,a,b,rfl⟩
    exact .inl ⟨i,a,b,by simp [execute,push,put,a]⟩

theorem adjust_sp (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (pos : Usize) (i : I32) (d : Int) (delta : i.val = st.sp.val + d) :
    Transfer e st {st with sp := i, pos} (intel s)
      (intel (execute s (.adjust (BitVec.ofInt 64 d)) next)) := by
  refine ⟨?_,.keep,.nil _ _,?_⟩
  · change Derived st (intel s) i.val _
    rw [delta]
    exact .sp d
  · rintro _ ⟨r,a,b,rfl⟩
    exact .inl ⟨r,a,b,by simp [execute,put,a]⟩

theorem mov_frame (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (pos : Usize) (wf : StWf st) :
    Transfer e st {st with fp := st.sp, pos} (intel s) (intel (execute s (.mov 5 4) next)) := by
  refine ⟨.same _ _,.set wf.1 (.same _ _),.nil _ _,?_⟩
  rintro _ ⟨r,a,b,rfl⟩
  exact .inl ⟨r,a,b,by simp [execute,put,b]⟩

theorem pop_frame (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (pos : Usize) (i : I32) (delta : i.val = st.sp.val + 8)
    (old : RefinesX86 e st s) (src : st.sp = st.saved) (neg : st.saved.val < 0) :
    Transfer e st {st with sp := i, fp := 1#i32, pos} (intel s)
      (intel (execute s (.pop 5) next)) := by
  refine ⟨?_,?_,.nil _ _,?_⟩
  · change Derived st (intel s) i.val _
    rw [delta]
    exact .sp 8
  · change FrameValue e st (intel s) 1#i32 (read s.mem (intel s).sp 8)
    rw [old.sp,src]
    exact .reload neg
  · rintro _ ⟨r,a,b,rfl⟩
    exact .inl ⟨r,a,b,by simp [execute,put,a,b]⟩

-- A tag alone cannot recover identity. A matching load from an intact
-- caller spill does recover the original bits.
theorem pop_frame_exact (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (old : RefinesX86 e st s) (src : st.sp = st.saved) (neg : st.saved.val < 0)
    (spill : read s.mem (e.atOff st.saved.val) 8 = e.fp)
    (pos : Usize) (i : I32) (delta : i.val = st.sp.val + 8) :
    RefinesX86 e {st with pos, sp := i, fp := 1#i32} (execute s (.pop 5) next) ∧
    (execute s (.pop 5) next).gpr 5 = e.fp := by
  have hi : st.saved.val ≤ -8 := old.wf.2.2.resolve_left (by intro h; simp [h] at neg)
  refine ⟨(pop_frame e st s next pos i delta old src neg).sound old
    ⟨by rw [delta,src]; omega,.inr (.inl rfl),old.wf.2.2⟩,?_⟩
  change read s.mem (intel s).sp 8 = e.fp
  rw [old.sp,src,spill]

-- PUSH RBP; PUSH RAX; POP RBP; POP RBP. Check both extracted loads and
-- derive the two different values from the actual little-endian stores.
theorem frame_pops (e : Entry) (s : State) (old : RefinesX86 e (init 0#usize) s)
    (caller : s.gpr 5 = e.fp) :
    let a : stack_args.St := ⟨1#usize,(-8)#i32,1#i32,(-8)#i32,false⟩
    let b := {a with pos := 2#usize, sp := (-16)#i32}
    let c := {a with pos := 3#usize}
    let p := execute s (.push 5) (s.rip+1)
    let q := execute p (.push 0) (s.rip+2)
    let r := execute q (.pop 5) (s.rip+3)
    let t := execute r (.pop 5) (s.rip+4)
    stack_args.mem_load b b.sp a.sp true true = ok (some b) ∧
    RefinesX86 e c r ∧ r.gpr 5 = s.gpr 0 ∧ r.gpr 5 ≠ e.fp ∧
    stack_args.mem_load c c.saved 0#i32 true true = ok (some c) ∧
    RefinesX86 e {a with pos := 4#usize, sp := 0#i32} t ∧ t.gpr 5 = e.fp := by
  intro a b c p q r t
  have ops :
      stack_args.mem_store (init 0#usize) (-8)#i32 0#i32 true true =
        ok (some {init 0#usize with saved := (-8)#i32}) ∧
      stack_args.mem_store a (-16)#i32 a.sp false true = ok (some a) ∧
      stack_args.mem_load b b.sp a.sp true true = ok (some b) ∧
      stack_args.mem_load c c.saved 0#i32 true true = ok (some c) := by
    have add (x y : I32) : (x + y) = IScalar.add x y := rfl
    simp! +decide [a,b,c,init,stack_args.mem_store,stack_args.mem_load,stack_args.hits_saved,
      stack_args.overlap,stack_args.St.with_fp,core.num.I32.checked_add,core.num.I32.overflowing_add,
      rust_primitives.arithmetic.overflowing_add_i32,IScalar.overflowing_add,
      core.cmp.PartialEq.ne.default,core.I32.Insts.CoreCmpPartialEqI32,
      add,IScalar.add,IScalar.tryMk,IScalar.tryMkOpt,RustM.ofOption]
  have pa : RefinesX86 e a p :=
    (push_reg e _ s _ 5 1#usize (-8)#i32 {init 0#usize with saved := (-8)#i32}
      old (by decide) ops.1).sound old (by simp [StWf,init])
  have qb : RefinesX86 e b q :=
    (push_reg e a p _ 0 2#usize (-16)#i32 a pa (by decide) ops.2.1).sound pa
      (by simp [StWf,a])
  have data : e.data (s.gpr 0) := old.regs _ ⟨0,by decide,by decide,rfl⟩
  have top : r.gpr 5 = s.gpr 0 := roundtrip p.mem (p.gpr 4 - 8) (p.gpr 0)
  have ra : RefinesX86 e {a with pos := 3#usize} r := by
    apply Transfer.sound _ qb (by simp [StWf,a])
    refine ⟨.sp 8,.stackData (show e.data (r.gpr 5) by rw [top]; exact data),.nil _ _,?_⟩
    rintro _ ⟨i,h,k,rfl⟩
    exact .inl ⟨i,h,k,by simp [r,execute,put,h,k]⟩
  have spill : read r.mem (e.atOff a.saved.val) 8 = e.fp := by
    have addr : e.atOff a.saved.val = p.gpr 4 := pa.sp.symm
    rw [addr]
    change read (Isa.write p.mem (p.gpr 4 - 8) 8 (p.gpr 0)) (p.gpr 4) 8 = _
    rw [read_preserved p.mem _ _ _ ?_]
    · exact (roundtrip s.mem (s.gpr 4 - 8) (s.gpr 5)).trans caller
    intro j small
    apply unchanged
    rw [BitVec.toNat_sub,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    have h := (p.gpr 4).isLt
    have eight : (8 : Addr).toNat = 8 := rfl
    omega
  exact ⟨ops.2.2.1,ra,top,top ▸ data.1,ops.2.2.2,
    pop_frame_exact e c r _ ra rfl (by decide) spill 4#usize 0#i32 (by decide)⟩

theorem pop_data (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (pos : Usize) (i : I32) (delta : i.val = st.sp.val + 8) (r : Reg)
    (sp : r ≠ 4) (fp : r ≠ 5) (value : e.data (read s.mem (s.gpr 4) 8)) :
    Transfer e st {st with sp := i, pos} (intel s) (intel (execute s (.pop r) next)) := by
  have a := Ne.symm sp
  have b := Ne.symm fp
  simp only [execute,put,intel,beq_iff_eq,a,b,ite_false,ite_true]
  refine ⟨?_,.keep,.nil _ _,?_⟩
  · rw [delta]
    exact .sp 8
  · rintro _ ⟨j,h,k,rfl⟩
    by_cases same : j = r
    · subst j
      exact .inr (by simpa using value)
    exact .inl ⟨j,h,k,by simp [same,h]⟩

theorem leave_frame (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (pos : Usize) (i : I32) (delta : i.val = st.fp.val + 8)
    (old : RefinesX86 e st s) (src : st.fp = st.saved) (neg : st.saved.val < 0) :
    Transfer e st {st with sp := i, fp := 1#i32, pos} (intel s)
      (intel (execute s .leave next)) := by
  have base : st.fp.val ≤ 0 := by rw [src]; omega
  refine ⟨?_,?_,.nil _ _,?_⟩
  · change Derived st (intel s) i.val _
    rw [delta]
    exact .fp 8 base
  · change FrameValue e st (intel s) 1#i32 (read s.mem (intel s).fp 8)
    rw [old.localFP base,src]
    exact .reload neg
  · rintro _ ⟨r,a,b,rfl⟩
    exact .inl ⟨r,a,b,by simp [execute,put,a,b]⟩

theorem lea_sp (e : Entry) (st : stack_args.St) (s : State) (next : Addr)
    (pos : Usize) (i : I32) (d : Int) (base : st.fp.val ≤ 0) (delta : i.val = st.fp.val + d) :
    Transfer e st {st with sp := i, pos} (intel s)
      (intel (execute s (.frame 141 4 5 (BitVec.ofInt 64 d)) next)) := by
  refine ⟨?_,.keep,.nil _ _,?_⟩
  · change Derived st (intel s) i.val _
    rw [delta]
    exact .fp d base
  · rintro _ ⟨r,a,b,rfl⟩
    exact .inl ⟨r,a,b,by simp [execute,put,a]⟩

-- RET consumes the return address. Its output SP is outside the callee invariant.
theorem intel_return (e : Entry) (st : stack_args.St) (s : State) (old : RefinesX86 e st s)
    (balanced : st.sp = 0#i32) (op : decode (fun j => s.mem (s.rip + BitVec.ofNat 64 j)) = (1,.ret 0))
    (ready : s.fault = false) (live : s.halted = false) :
    let t := steps s 1
    t.mem = s.mem ∧ t.gpr 4 = e.sp + 8 ∧ (∀ r, r ≠ 4 → t.gpr r = s.gpr r) ∧
    (8 ≤ e.window → t.rip = read e.mem e.sp 8) := by
  have sp : s.gpr 4 = e.sp := by simpa [intel,balanced,Entry.atOff] using old.sp
  simp only [steps,step,op,ready,live,Bool.or_self,Bool.false_eq_true,ite_false,execute,put,sp]
  refine ⟨True.intro,by simp,fun r h => by simp [h],?_⟩
  intro size
  apply read_preserved
  intro i hi
  apply old.args
  have fits := e.fits
  unfold Entry.caller
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : e.sp.toNat + i < 2^64)]
  omega

end Intel

section Arm
open AArch64

theorem arm_frame (e : Entry) (st : stack_args.St) (s : State)
    (pos : Usize) (wf : StWf st) (ok : s.fault = false) :
    Transfer e st {st with fp := st.sp, pos} (arm64 s) (arm64 (step s 0x910003fd)) := by
  have d : decode 0x910003fd = .fromSP 29 0 := rfl
  simp only [step,ok,Bool.false_eq_true,ite_false,d,execute]
  erw [BitVec.add_zero s.sp]
  refine ⟨.same _ _,.set wf.1 (.same _ _),.nil _ _,?_⟩
  rintro _ ⟨i,a,rfl⟩
  have ne : i.val ≠ 29 := fun h => a (Fin.ext h)
  exact .inl ⟨i,a,by simp [put,ne]⟩

theorem arm_spill (e : Entry) (st : stack_args.St) (s : State) (pos : Usize)
    (old : RefinesArm e st s) (tag : st.fp = 1#i32) (empty : st.saved = 0#i32)
    (i : I32) (delta : i.val = st.sp.val - 16) (ready : s.fault = false) :
    Transfer e st {st with sp := i, saved := i, pos} (arm64 s) (arm64 (step s 0xa9bf7bfd)) := by
  have d : decode 0xa9bf7bfd = .indexed false 29 (some 30) 31 3 (-16) := rfl
  have bound := old.wf.1
  have low : -(2^31) ≤ i.val := by scalar_tac
  have addr : s.sp + (-16) = e.atOff i.val := by
    change (arm64 s).sp + _ = _
    rw [old.sp,delta,sub_eq_add_neg,Entry.atOff,Entry.atOff,BitVec.ofInt_add,BitVec.add_assoc]
    rfl
  simp only [step,ready,Bool.false_eq_true,ite_false,d]
  refine ⟨?_,.keep,?_,fun _ h => .inl h⟩
  · change Derived st (arm64 s) i.val (s.sp + (-16))
    rw [delta,sub_eq_add_neg]
    exact .sp (-16)
  · change Stores e s.mem st.saved.val
      (Isa.write (Isa.write s.mem (s.sp + (-16)) 8 (s.x 29)) (s.sp + (-16) + 8) 8 (s.x 30)) i.val
    rw [addr,empty]
    have r : Region e (e.atOff i.val + 8) 8 := by
      apply Region.stack (i.val + 8) _ (by omega) (by omega)
      rw [Entry.atOff,Entry.atOff,BitVec.ofInt_add,BitVec.add_assoc]
      rfl
    refine .seq (.spill (old.opaqueFP tag) low (by omega)) (.put _ r ?_)
    intro _ j hj
    have base := offset_nat e i.val low (by omega)
    have room := e.room
    have fits := e.sp.isLt
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
    have : (8 : Addr).toNat = 8 := rfl
    omega

theorem arm_reload (e : Entry) (st : stack_args.St) (s : State) (pos : Usize)
    (old : RefinesArm e st s) (src : st.sp = st.saved) (neg : st.saved.val < 0)
    (lr : e.data (read s.mem (s.sp + 8) 8)) (i : I32) (delta : i.val = st.sp.val + 16)
    (ready : s.fault = false) :
    Transfer e st {st with sp := i, fp := 1#i32, pos} (arm64 s) (arm64 (step s 0xa8c17bfd)) := by
  have d : decode 0xa8c17bfd = .indexed true 29 (some 30) 31 1 16 := rfl
  simp only [step,ready,Bool.false_eq_true,ite_false,d]
  refine ⟨?_,?_,.nil _ _,?_⟩
  · change Derived st (arm64 s) i.val (s.sp + 16)
    rw [delta]
    exact .sp 16
  · change FrameValue e st (arm64 s) 1#i32 (read s.mem (arm64 s).sp 8)
    rw [old.sp,src]
    exact .reload neg
  · rintro _ ⟨j,a,rfl⟩
    by_cases h : j.val = 30
    · have eq : j = 30 := Fin.ext h
      subst j
      exact .inr lr
    have ne : j.val ≠ 29 := fun h => a (Fin.ext h)
    exact .inl ⟨j,a,by simp [execute,put,setBase,h,ne]⟩

theorem arm_sign (e : Entry) (st : stack_args.St) (s : State) (pos : Usize)
    (ready : s.fault = false) (fresh : e.data (s.signIA (s.x 30) s.sp)) :
    Transfer e st {st with pos} (arm64 s) (arm64 (step s 0xd503233f)) := by
  have d : decode 0xd503233f = .pac := rfl
  simp only [step,ready,Bool.false_eq_true,ite_false,d]
  refine ⟨.same _ _,.keep,.nil _ _,?_⟩
  rintro _ ⟨i,a,rfl⟩
  by_cases h : i.val = 30
  · have eq : i = 30 := Fin.ext h
    subst i
    exact .inr fresh
  exact .inl ⟨i,a,by simp [execute,put,h]⟩

theorem arm_auth (e : Entry) (st : stack_args.St) (s : State) (pos : Usize)
    (ready : s.fault = false) (lr : Addr) (key : s.authIA (s.x 30) s.sp = some lr)
    (fresh : e.data lr) :
    Transfer e st {st with pos} (arm64 s) (arm64 (step s 0xd50323bf)) := by
  have d : decode 0xd50323bf = .aut := rfl
  simp only [step,ready,Bool.false_eq_true,ite_false,d,execute,key]
  refine ⟨.same _ _,.keep,.nil _ _,?_⟩
  rintro _ ⟨i,a,rfl⟩
  by_cases h : i.val = 30
  · have eq : i = 30 := Fin.ext h
    subst i
    exact .inr fresh
  exact .inl ⟨i,a,by simp [put,h]⟩

end Arm

set_option maxHeartbeats 1200000

-- The extracted hint path is the same for all these words. The ISA
-- still distinguishes authentication, signing and each landing type.
theorem arm_hints (tail : Slice U8) (st : stack_args.St) (pos : Usize) (w : U32)
    (word : stack_args.read_u32 tail 0#usize = ok (some w))
    (advance : core.num.Usize.checked_add st.pos 4#usize = ok (some pos))
    (kind : w.bv ∈ [0xd503201f,0xd503241f,0xd503245f,0xd503249f,0xd50324df,0xd503233f,0xd50323bf]) :
    stack_args.step_arm tail st = ok (some ({st with pos},true,none)) := by
  have shift (n : I32) (a : 0 ≤ n.val) (b : n.val < 32) :
      w >>> n = ok (UScalar.mk (ty := .U32) (w.bv >>> n.val.toNat)) := by
    change UScalar.shiftRight_IScalar _ _ = _
    simp [UScalar.shiftRight_IScalar,UScalar.shiftRight,a,b]
  have bits : (w ≠ 3596551104#u32 ∧ w ≠ 3596553215#u32 ∧ w ≠ 3596554239#u32) ∧
      w &&& 4292870175#u32 ≠ 3558866944#u32 ∧ w &&& 4294901760#u32 ≠ 0#u32 ∧
      w &&& 4227858432#u32 ≠ 335544320#u32 ∧ w &&& 4227858432#u32 ≠ 2483027968#u32 ∧
      w &&& 4278190096#u32 ≠ 1409286144#u32 ∧ w &&& 2080374784#u32 ≠ 872415232#u32 ∧
      w &&& 4294963231#u32 = 3573751839#u32 := by
    rcases w with ⟨w⟩
    change w ∈ _ at kind
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨⟨a,b,c⟩,d,f,g,h,i,j,k⟩ := bits
  have some_branch {α : Type} (v : α) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl
  simp! only [stack_args.step_arm,word,advance,lift,bind_ok,
    some_branch,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    shift 5#i32 (by decide) (by decide),shift 16#i32 (by decide) (by decide),
    shift 10#i32 (by decide) (by decide),a,b,c,d,f,g,h,i,j,k,decide_true,decide_false,
    Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true]

-- Concrete opcodes for the frame instructions. The execution lemmas above
-- quantify over the incoming state and (where present) the displacement.
private def bytes (xs : List Isa.Byte) : X86_64.Bytes := fun j => xs[j]?.getD 0

theorem frame_decodes :
    X86_64.decode (bytes [0x55]) = (1,.push 5) ∧
    X86_64.decode (bytes [0x5d]) = (1,.pop 5) ∧
    X86_64.decode (bytes [0x48,0x89,0xe5]) = (3,.mov 5 4) ∧
    X86_64.decode (bytes [0x48,0x8d,0x65,0xf8]) = (4,.frame 141 4 5 (-8)) ∧
    X86_64.decode (bytes [0x48,0x89,0x6c,0x24,8]) = (5,.frame 137 5 4 8) ∧
    X86_64.decode (bytes [0x48,0x8b,0x6c,0x24,8]) = (5,.frame 139 5 4 8) ∧
    X86_64.decode (bytes [0xc9]) = (1,.leave) ∧
    X86_64.decode (bytes [0x48,0x83,0xc4,16]) = (4,.arith false 4 16) ∧
    X86_64.decode (bytes [0x48,0x83,0xec,16]) = (4,.arith true 4 16) ∧
    X86_64.decode (bytes [0x90]) = (1,.nop) ∧
    X86_64.decode (bytes [0xc3]) = (1,.ret 0) ∧
    AArch64.decode 0xd10043ff = .adjust (-16) ∧
    AArch64.decode 0x910043ff = .adjust 16 ∧
    AArch64.decode 0xf90007fd = .single false true 29 8 ∧
    AArch64.decode 0xf94007fd = .single true true 29 8 ∧
    AArch64.decode 0xd65f03c0 = .indirect 30 := by decide +kernel

-- Both branch outcomes have the same projection, including when taken
-- back to an earlier instruction. Target selection is checked by Edge.
theorem intel_branch (s : X86_64.State) (next d : Addr) (c : Nat) :
    intel (X86_64.execute s (.jcc c d) next) = intel s ∧
    intel (X86_64.execute s (.jump false false d) next) = intel s := by
  refine ⟨?_,rfl⟩
  simp only [X86_64.execute]
  split <;> rfl

theorem arm_branch (s : AArch64.State) (next d : Addr) (c r : Nat) (wide nz : Bool) :
    arm64 (AArch64.execute s (.cc c) d next) = arm64 s ∧
    arm64 (AArch64.execute s (.cb wide nz r) d next) = arm64 s ∧
    arm64 (AArch64.execute s (.tb c nz r) d next) = arm64 s ∧
    arm64 (AArch64.execute s (.branch false) d next) = arm64 s ∧
    arm64 (AArch64.execute s (.indirect 30) d next) = arm64 s := by
  refine ⟨?_,?_,?_,rfl,rfl⟩ <;> simp only [AArch64.execute] <;> split_ifs <;> rfl

-- An edge consumes one instruction from changing machine memory. Its
-- source PC and bytes must match the analyzed code. Length is supplied
-- by the ISA decoder, never by the worklist.
structure Machine (S : Type) where
  arm : Bool
  view : S → View
  pc : S → Addr
  tick : S → S
  length : S → Nat
  ready : S → Prop

def x86Machine : Machine X86_64.State where
  arm := false
  view := intel
  pc := X86_64.State.rip
  tick s := X86_64.steps s 1
  length s := (X86_64.decode fun i => s.mem (s.rip + BitVec.ofNat 64 i)).1
  ready s := s.fault = false ∧ s.halted = false

def armMachine : Machine AArch64.State where
  arm := true
  view := arm64
  pc := AArch64.State.pc
  tick s := AArch64.steps s 1
  length _ := 4
  ready s := s.fault = false ∧ AArch64.decode (read s.mem s.pc 4) ≠ .invalid

variable {S : Type}

structure Edge (cpu : Machine S) (code : Slice U8) (base : Addr)
    (st u : stack_args.St) (cont : Bool) (target : Option Usize) (s : S) (p : Usize) : Prop where
  running : cpu.ready s
  start : cpu.pc s = base + BitVec.ofNat 64 st.pos.val
  valid : 0 < cpu.length s
  fits : st.pos.val + cpu.length s ≤ code.length
  fetch : ∀ j, j < cpu.length s →
    (cpu.view s).mem (cpu.pc s + BitVec.ofNat 64 j) = (code.val[st.pos.val+j]?.getD 0#u8).bv
  length : u.pos.val = st.pos.val + cpu.length s
  choice : (cont = true ∧ p = u.pos) ∨ target = some p
  nextPC : cpu.pc (cpu.tick s) = base + BitVec.ofNat 64 p.val
  inside : p.val < code.length

-- Only continuing edges (including taken jumps). A terminal RET has no
-- in-slice successor and uses intel_return or the Arm frame result separately.
inductive Path (cpu : Machine S) (code : Slice U8) (base : Addr) (e : Entry) :
    stack_args.St → S → List (stack_args.St × S) → Prop where
  | stop (st s) : Path cpu code base e st s []
  | more {st u c dst p s tail rest}
      (suffix : core.slice.Slice.get
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
        code { start := st.pos } = ok (some tail))
      (accept : stack_args.step_one tail st cpu.arm = ok (some (u,c,dst)))
      (edge : Edge cpu code base st u c dst s p)
      (effect : Transfer e st u (cpu.view s) (cpu.view (cpu.tick s)))
      (later : Path cpu code base e {u with pos := p} (cpu.tick s) rest) :
      Path cpu code base e st s (({u with pos := p},cpu.tick s) :: rest)

theorem Refines.reposition {e st s} (h : Refines e st s) (p : Usize) :
    Refines e {st with pos := p} s :=
  ⟨h.wf,h.sp,h.localFP,h.opaqueFP,h.dataFP,h.saved,h.args,h.regs⟩

theorem path_safe {cpu : Machine S} {code base e st s rest}
    (run : Path cpu code base e st s rest) (old : Refines e st (cpu.view s)) :
    ∀ q ∈ rest, Refines e q.1 (cpu.view q.2) := by
  induction run with
  | stop => simp
  | more _ accept _ effect _ ih =>
    have next := effect.sound old (step_one_sound _ _ _ _ _ _ old.wf accept).1
    intro q mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact next.reposition _
    · exact ih (next.reposition _) q tail

-- Obtain the first instruction from worklist exhaustion. Every later
-- instruction in the chosen dynamic prefix must itself be accepted.
theorem register_only_execution (cpu : Machine S) (code : Slice U8) (entry : Usize)
    (accepted : stack_args.register_only code entry cpu.arm = ok true) :
    ∃ start u c dst, stack_args.entry_start code entry cpu.arm = ok (some start) ∧
      SafeStep code cpu.arm (init start) u c dst ∧
      ∀ (e : Entry) (base : Addr) (s : S) p rest,
      (cpu.view s).sp = e.sp → (cpu.view s).fp = e.fp → (cpu.view s).mem = e.mem →
      (∀ v, (cpu.view s).other v → e.data v) →
      Edge cpu code base (init start) u c dst s p →
      Transfer e (init start) u (cpu.view s) (cpu.view (cpu.tick s)) →
      Path cpu code base e {u with pos := p} (cpu.tick s) rest →
      ∀ q ∈ (({u with pos := p},cpu.tick s) :: rest),
        Refines e q.1 (cpu.view q.2) ∧
        (∀ a, e.caller a → (cpu.view q.2).mem a = e.mem a) ∧
        (∀ v, (cpu.view q.2).other v → v ≠ e.fp ∧ ¬ e.caller v) := by
  obtain ⟨start,u,c,dst,head,safe⟩ := register_only_first_step _ _ _ accepted
  refine ⟨start,u,c,dst,head,safe,?_⟩
  intro e base s p rest sp fp mem args edge effect later q member
  obtain ⟨_,_,_,suffix,_,step,_⟩ := safe
  have result := path_safe (.more suffix step edge effect later)
    (entry_refines e start _ sp fp mem args) q member
  exact ⟨result,result.args,result.regs⟩

-- Memory-only refinement is independent of data freshness, saved-FP
-- provenance and the register transfer relation. Enumerate the possible
-- writes before execution, including the implicit stack accesses.
theorem Region.store {e p n} (r : Region e p n) {m : Memory} (h : e.intact m)
    (v : BitVec (n*8)) : e.intact (Isa.write m p n v) :=
  fun a ha => (unchanged _ _ _ _ _ (r.away a ha)).trans (h a ha)

section Intel
open X86_64

def IntelWrites (e : Entry) (s : State) (next : Addr) : Op → Prop
  | .push _ | .pushf | .indirectReg true _ | .jump true .. => Region e (s.gpr 4 - 8) 8
  | .frame op _ b d => op = 137 → Region e (s.gpr b + d) 8
  | .rip op _ d wide => op = 137 → Region e (next + d) (if wide then 8 else 4)
  | .movaps false _ off => Region e (s.gpr 4 + off) 16
  | .save false => Region e (s.gpr 12) 2688
  | .fx false => Region e (s.gpr 12) 512
  | .guardSet b => Region e ((if b then s.gpr 12 else s.gpr 14) + 236) 1
  | .stosq => Region e (s.gpr 7) 64
  | .destination => Region e (s.gpr 5 - 8) 8
  | _ => True

theorem intel_memory (e : Entry) (s : State) (next : Addr) (op : Op)
    (before : e.intact s.mem) (bounds : IntelWrites e s next op) :
    e.intact (execute s op next).mem := by
  cases op <;> try exact before
  case jump call ind d =>
    cases call
    · exact before
    · exact Region.store bounds before _
  case indirectReg call r =>
    cases call
    · exact before
    · exact Region.store bounds before _
  case save restore | fx restore =>
    cases restore
    · exact Region.store bounds before _
    · exact before
  case jcc => simp only [execute]; split <;> exact before
  case frame op r b d =>
    simp only [execute]
    split
    · exact (bounds (by simpa using ‹(op == 137) = true›)).store before _
    · exact before
  case rip op r d wide =>
    simp only [execute]
    split
    · exact before
    · exact before
    · cases wide <;> exact (bounds rfl).store before _
    · split <;> exact before
  case movaps ld r d =>
    simp only [execute]
    split
    · exact before
    · cases ld
      · exact Region.store bounds before _
      · exact before
  case stosq =>
    simp only [execute]
    split
    · exact Region.store bounds before _
    · exact before
  all_goals exact Region.store bounds before _

theorem intel_bytes (e : Entry) (s : State) (before : e.intact s.mem)
    (bounds : let ins := decode (fun j => s.mem (s.rip + BitVec.ofNat 64 j))
              IntelWrites e s (s.rip + BitVec.ofNat 64 ins.1) ins.2) :
    e.intact (steps s 1).mem := by
  simp only [steps,step]
  split
  · exact before
  · exact intel_memory _ _ _ _ before bounds

end Intel

section Arm
open AArch64

def ArmWrites (e : Entry) (s : State) : Op → Prop
  | .single false wide _ off => Region e (s.sp + off) (if wide then 8 else 4)
  | .pair false vec _ _ off =>
    let n := if vec then 16 else 8
    Region e (s.sp + off) n ∧ Region e (s.sp + off + BitVec.ofNat 64 n) n
  | .indexed false _ second rn mode off =>
    let p := if mode == 1 then baseReg s rn else baseReg s rn + off
    Region e p 8 ∧ (second.isSome → Region e (p+8) 8)
  | _ => True

theorem arm_memory (e : Entry) (s : State) (dest next : Addr) (op : Op)
    (before : e.intact s.mem) (bounds : ArmWrites e s op) :
    e.intact (execute s op dest next).mem := by
  cases op <;> try exact before
  case single ld wide r off =>
    cases ld <;> cases wide <;> first | exact before | exact Region.store bounds before _
  case pair ld vec a b off =>
    cases ld <;> cases vec <;> first | exact before | exact bounds.2.store (bounds.1.store before _) _
  case indexed ld a b rn mode off =>
    have m : (if mode == 1 || mode == 3 then setBase {s with pc := next} rn (baseReg s rn + off)
      else {s with pc := next}).mem = s.mem := by unfold setBase; split_ifs <;> rfl
    cases ld
    · cases b
      · exact bounds.1.store before _
      · exact (bounds.2 rfl).store (bounds.1.store before _) _
    · cases b <;> simp only [execute,ite_true,put,m] <;> exact before
  case literal v k r => cases v <;> simp only [execute,Bool.false_eq_true,ite_false,ite_true] <;>
    split <;> exact before
  case sys ld code r =>
    cases ld
    · simp only [execute,Bool.false_eq_true,ite_false]; split <;> exact before
    · exact before
  case frameAdd => simp only [execute,setBase]; split <;> exact before
  case aut => simp only [execute]; split <;> exact before
  all_goals simp only [execute]; split_ifs <;> exact before

theorem arm_word (e : Entry) (s : State) (before : e.intact s.mem)
    (bounds : ArmWrites e s (decode (read s.mem s.pc 4))) : e.intact (steps s 1).mem := by
  simp only [steps,step]
  split
  · exact before
  · exact arm_memory _ _ _ _ _ before bounds

end Arm

-- Index the last-state guarantee by the very same n-step execution used
-- by the public-rule streams in the trace theorem.
def intelBounds (e : Entry) (s : X86_64.State) :=
  let ins := X86_64.decode (fun j => s.mem (s.rip + BitVec.ofNat 64 j))
  IntelWrites e s (s.rip + BitVec.ofNat 64 ins.1) ins.2

def armBounds (e : Entry) (s : AArch64.State) :=
  ArmWrites e s (AArch64.decode (read s.mem s.pc 4))

def Protection (cpu : Machine S) (bounds : Entry → S → Prop) (s t : S) (n : Nat) :=
  (∀ code base e st rest, Refines e st (cpu.view s) →
    Path cpu code base e st s rest → rest.length = n →
    ∃ u, Refines e u (cpu.view t)) ∧
  ∀ e : Entry, e.intact (cpu.view s).mem → (∀ i, i < n → bounds e (cpu.tick^[i] s)) →
    e.intact (cpu.view t).mem ∧ ∀ i, i ≤ n → e.intact (cpu.view (cpu.tick^[i] s)).mem

theorem window_prefix (cpu : Machine S) (bounds : Entry → S → Prop)
    (one : ∀ (e : Entry) s, e.intact (cpu.view s).mem → bounds e s → e.intact (cpu.view (cpu.tick s)).mem)
    (s : S) (n : Nat) (e : Entry) (start : e.intact (cpu.view s).mem)
    (safe : ∀ i, i < n → bounds e (cpu.tick^[i] s)) :
    e.intact (cpu.view (cpu.tick^[n] s)).mem ∧
      ∀ i, i ≤ n → e.intact (cpu.view (cpu.tick^[i] s)).mem := by
  suffices h : ∀ i, i ≤ n → e.intact (cpu.view (cpu.tick^[i] s)).mem from ⟨h n le_rfl,h⟩
  intro i le
  induction i with
  | zero => exact start
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact one e _ (ih (by omega)) (safe i le)

theorem path_end {cpu : Machine S} {code base e st s rest}
    (run : Path cpu code base e st s rest) (old : Refines e st (cpu.view s)) :
    ∃ u, Refines e u (cpu.view (cpu.tick^[rest.length] s)) := by
  induction run with
  | stop => exact ⟨_,old⟩
  | more _ accept _ effect _ ih =>
    have next := effect.sound old (step_one_sound _ _ _ _ _ _ old.wf accept).1
    rw [List.length_cons,Function.iterate_succ_apply]
    exact ih (next.reposition _)

theorem intel_protection (s : X86_64.State) (n : Nat) :
    Protection x86Machine intelBounds s (X86_64.steps s n) n := by
  have eq : X86_64.steps s n = x86Machine.tick^[n] s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [X86_64.steps,ih,Function.iterate_succ_apply]; rfl
  rw [eq]
  refine ⟨?_,window_prefix x86Machine intelBounds intel_bytes s n⟩
  intro code base e st rest old run size
  rw [← size]
  exact path_end run old

theorem arm_protection (s : AArch64.State) (n : Nat) :
    Protection armMachine armBounds s (AArch64.steps s n) n := by
  have eq : AArch64.steps s n = armMachine.tick^[n] s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [AArch64.steps,ih,Function.iterate_succ_apply]; rfl
  rw [eq]
  refine ⟨?_,window_prefix armMachine armBounds arm_word s n⟩
  intro code base e st rest old run size
  rw [← size]
  exact path_end run old

-- Effective addresses for either architecture, including negative FP
-- displacements. The non-stack sentinel is deliberately excluded.
theorem access_region {e st s} (old : Refines e st s) (sp fp b : U8)
    (base : b = sp ∨ (b = fp ∧ st.fp.val ≤ 0)) (d width floor lo hi : I32)
    (access : stack_args.mem_access st (some b) none d width sp fp floor false =
      ok (some (lo,hi))) :
    Region e ((if b = sp then s.sp else s.fp) + BitVec.ofInt 64 d.val) width.val.toNat := by
  obtain ⟨pos,_,stack,frame,_⟩ := mem_access_sound _ _ _ _ _ _ _ _ _ _ _ access
  have low : -(2^31) ≤ lo.val := by scalar_tac
  by_cases isSP : b = sp
  · subst b
    obtain ⟨_,_,left,right,_,_,top⟩ := stack rfl
    apply Region.stack lo.val _ low (by omega)
    simp [old.sp,Entry.atOff,left,BitVec.ofInt_add,BitVec.add_assoc]
  obtain ⟨rfl,localFP⟩ := base.resolve_left isSP
  rcases frame rfl (by simpa using isSP) with ⟨tag,_⟩|⟨_,_,_,left,right,_,_,top⟩
  · simp [tag] at localFP
  apply Region.stack lo.val _ low (by omega)
  simp [isSP,old.localFP localFP,Entry.atOff,left,BitVec.ofInt_add,BitVec.add_assoc]

theorem intel_arith (e : Entry) (st : stack_args.St) (s : X86_64.State) (next : Addr)
    (pos : Usize) (i : I32) (sub : Bool) (d : Int)
    (delta : i.val = st.sp.val + if sub then -d else d) :
    Transfer e st {st with sp := i, pos} (intel s)
      (intel (X86_64.execute s (.arith sub 4 (BitVec.ofInt 64 d)) next)) := by
  refine ⟨?_,.keep,.nil _ _,?_⟩
  · change Derived st (intel s) i.val
      (if sub then s.gpr 4 - BitVec.ofInt 64 d else s.gpr 4 + BitVec.ofInt 64 d)
    rw [delta]
    cases sub
    · exact .sp d
    · simp only [ite_true,BitVec.sub_eq_add_neg,← BitVec.ofInt_neg]
      exact .sp (-d)
  · rintro _ ⟨r,a,b,rfl⟩
    exact .inl ⟨r,a,b,by simp [X86_64.execute,X86_64.put,a]⟩

theorem arm_adjust (e : Entry) (st : stack_args.St) (s : AArch64.State) (next dest : Addr)
    (pos : Usize) (i : I32) (d : Int) (delta : i.val = st.sp.val + d) :
    Transfer e st {st with sp := i, pos} (arm64 s)
      (arm64 (AArch64.execute s (.adjust (BitVec.ofInt 64 d)) dest next)) := by
  refine ⟨?_,.keep,.nil _ _,fun _ h => .inl h⟩
  change Derived st (arm64 s) i.val _
  rw [delta]
  exact .sp d

-- A concrete reason for the freshness premise. MOVZ X0,#0 is an
-- ordinary immediate, even for callers whose frame pointer is zero.
theorem arm_zero (tail : Slice U8) (st : stack_args.St) (pos : Usize)
    (word : stack_args.read_u32 tail 0#usize = ok (some 3531603968#u32))
    (advance : core.num.Usize.checked_add st.pos 4#usize = ok (some pos))
    (s : AArch64.State) (ready : s.fault = false) (fp : s.x 29 = 0) :
    stack_args.step_arm tail st = ok (some ({st with pos},true,none)) ∧
    (AArch64.step s 0xd2800000).x 0 = s.x 29 := by
  constructor
  · have some_branch {α : Type} (v : α) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) =
        ok (core.ops.control_flow.ControlFlow.Continue v) := rfl
    have shift (n : I32) (a : 0 ≤ n.val) (b : n.val < 32) :
        3531603968#u32 >>> n = ok (UScalar.mk (ty := .U32) ((0xd2800000 : BitVec 32) >>> n.val.toNat)) := by
      change UScalar.shiftRight_IScalar _ _ = _
      simp [UScalar.shiftRight_IScalar,UScalar.shiftRight,a,b]
    simp! +decide [stack_args.step_arm,word,advance,some_branch,lift,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      shift 5#i32 (by decide) (by decide),shift 16#i32 (by decide) (by decide),
      shift 10#i32 (by decide) (by decide),shift 29#i32 (by decide) (by decide),
      stack_args.arm_alu_op]
  · rw [fp,AArch64.step,ite_eq_right (by simp [ready])]
    have op : AArch64.decode 0xd2800000 = .moveWide false 0 0 0 := rfl
    rw [op]
    change ((0 : Addr) &&& ~~~((0xffff : Addr) <<< 0)) ||| ((0 : Addr) <<< 0) = 0
    decide +kernel

-- Decode the same PUSH RBP byte through both decoders.
theorem push_rbp_step (e : Entry) (st : stack_args.St) (s : X86_64.State) (tail : Slice U8)
    (old : RefinesX86 e st s) (ready : s.fault = false) (live : s.halted = false)
    (first : s.mem s.rip = 0x55)
    (byte : tail.val[0]? = some 85#u8)
    (u : stack_args.St) (accepted : stack_args.step_x86 tail st = ok (some (u,true,none))) :
    RefinesX86 e u (X86_64.steps s 1) := by
  have wf := (step_x86_sound _ _ _ _ _ old.wf accepted).1
  have some_branch {α : Type} (v : α) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) =
        ok (core.ops.control_flow.ControlFlow.Continue v) := rfl
  have decode := decode_one_byte tail true _ (.inr rfl) byte
  unfold nopInst at decode
  have trap : stack_args.x86_is_trap tail = ok (some false) := by
    have get : tail[0#usize]? = some 85#u8 := byte
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp byte
    simp [stack_args.x86_is_trap,core.slice.Slice.first,core.slice.Slice.is_empty,
      core.slice.Slice.len,rust_primitives.slice.slice_length,rust_primitives.slice.slice_index,
      Slice.index_usize,get,show tail.val.length ≠ 0 by omega,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  have ext : 0#u8 <<< 3#i32 = ok 0#u8 := by
    change UScalar.shiftLeft_IScalar _ _ = _
    simp [UScalar.shiftLeft_IScalar,UScalar.shiftLeft]
    rfl
  simp! +decide [stack_args.step_x86,trap,decode,lift,some_branch,core.result.Result.ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,stack_args.x86_nomodrm,ext] at accepted
  obtain ⟨_,_,accepted⟩ := unbind accepted
  opt_step pos advance accepted
  opt_step lo delta accepted
  opt_step stored spill accepted
  opt_step next sp accepted
  ok_cases accepted
  split at sp <;> ok_cases sp
  have diff : lo.val = st.sp.val - 8 := by
    rw [i32_checked_add_some delta]
    rfl
  have store := push_reg e {st with pos} s (s.rip+1) 5 stored.pos lo stored
    (old.reposition _) diff spill
  have head : X86_64.decode (fun i => s.mem (s.rip + BitVec.ofNat 64 i)) = (1,.push 5) := by
    simp [X86_64.decode,first]
  simp only [X86_64.steps,X86_64.step,head,ready,live,Bool.or_self,Bool.false_eq_true,ite_false]
  exact store.sound (old.reposition _) wf

-- Both encodings use the same extracted full-width saved-slot checks.
theorem slot_store {e st s} (old : Refines e st s) (u : stack_args.St) (lo hi : I32)
    (p : Addr) (addr : Derived st s lo.val p) (len : hi.val = lo.val + 8)
    (bound : hi.val ≤ 0) (store : stack_args.mem_store st lo hi true true = ok (some u)) :
    Transfer e st u s {s with mem := Isa.write s.mem p 8 s.fp} := by
  obtain ⟨_,sp,fp,_⟩ := mem_store_sound _ _ _ _ _ _ old.wf (fun _ => bound) store
  rw [addr.address old]
  refine ⟨?_,?_,checked_store old u lo hi 8 s.fp true len (by decide) bound
    (by intros; rfl) store,fun _ h => .inl h⟩
  · rw [sp]; exact .same _ _
  · rw [fp]; exact .keep

theorem intel_slot (e : Entry) (st u : stack_args.St) (s : X86_64.State) (next d : Addr)
    (b : X86_64.Reg) (lo hi : I32) (old : RefinesX86 e st s)
    (addr : Derived st (intel s) lo.val (s.gpr b + d)) (len : hi.val = lo.val + 8)
    (bound : hi.val ≤ 0) (store : stack_args.mem_store st lo hi true true = ok (some u)) :
    Transfer e st u (intel s) (intel (X86_64.execute s (.frame 137 5 b d) next)) :=
  slot_store old u lo hi _ addr len bound store

theorem arm_slot (e : Entry) (st u : stack_args.St) (s : AArch64.State) (next d : Addr)
    (lo hi : I32) (old : RefinesArm e st s)
    (addr : Derived st (arm64 s) lo.val (s.sp + d)) (len : hi.val = lo.val + 8)
    (bound : hi.val ≤ 0) (store : stack_args.mem_store st lo hi true true = ok (some u)) :
    Transfer e st u (arm64 s) (arm64 (AArch64.execute s (.single false true 29 d) 0 next)) :=
  slot_store old u lo hi _ addr len bound store

theorem slot_load {e st s} (old : Refines e st s) (u : stack_args.St) (hi : I32)
    (p : Addr) (addr : Derived st s st.saved.val p) (neg : st.saved.val < 0)
    (len : hi.val = st.saved.val + 8)
    (load : stack_args.mem_load st st.saved hi true true = ok (some u)) :
    Transfer e st u s {s with fp := read s.mem p 8} := by
  obtain ⟨_,sp,saved,_,_,_,fp⟩ := mem_load_sound _ _ _ _ _ _ old.wf load
  have tag := ((fp rfl).2.1 (by omega)).1
  rw [addr.address old]
  refine ⟨?_,?_,?_,fun _ h => .inl h⟩
  · rw [sp]; exact .same _ _
  · rw [tag]; exact .reload neg
  · rw [saved]; exact .nil _ _

theorem intel_reload (e : Entry) (st u : stack_args.St) (s : X86_64.State) (next d : Addr)
    (b : X86_64.Reg) (hi : I32) (old : RefinesX86 e st s)
    (addr : Derived st (intel s) st.saved.val (s.gpr b + d)) (neg : st.saved.val < 0)
    (len : hi.val = st.saved.val + 8)
    (load : stack_args.mem_load st st.saved hi true true = ok (some u)) :
    Transfer e st u (intel s) (intel (X86_64.execute s (.frame 139 5 b d) next)) := by
  have h := slot_load old u hi _ addr neg len load
  refine ⟨h.stack,h.frame,h.writes,?_⟩
  rintro _ ⟨i,a,b,rfl⟩
  exact .inl ⟨i,a,b,by simp [X86_64.execute,X86_64.put,b]⟩

theorem arm_single_reload (e : Entry) (st u : stack_args.St) (s : AArch64.State) (next d : Addr)
    (hi : I32) (old : RefinesArm e st s)
    (addr : Derived st (arm64 s) st.saved.val (s.sp + d)) (neg : st.saved.val < 0)
    (len : hi.val = st.saved.val + 8)
    (load : stack_args.mem_load st st.saved hi true true = ok (some u)) :
    Transfer e st u (arm64 s) (arm64 (AArch64.execute s (.single true true 29 d) 0 next)) := by
  have h := slot_load old u hi _ addr neg len load
  refine ⟨h.stack,h.frame,h.writes,?_⟩
  rintro _ ⟨i,a,rfl⟩
  have ne : i.val ≠ 29 := fun eq => a (Fin.ext eq)
  exact .inl ⟨i,a,by simp [AArch64.execute,AArch64.put,ne]⟩

-- Canonical AAPCS64 frame. The analyzer and the machine read the same
-- four words. Positions below are offsets in the analyzed slice.
private def pushed : stack_args.St := ⟨4#usize,(-16)#i32,1#i32,(-16)#i32,false⟩
private def framed : stack_args.St := {pushed with pos := 8#usize, fp := (-16)#i32}
private def popped : stack_args.St := {pushed with pos := 12#usize, sp := 0#i32}

private theorem advance_pos (a n b : Usize) (h : a.val + n.val = b.val) :
    core.num.Usize.checked_add a n = ok (some b) := by
  simp only [core.num.Usize.checked_add, core.num.Usize.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_usize, UScalar.overflowing_add, bind_ok]
  change (if decide (2 ^ UScalarTy.Usize.numBits ≤ a.val + n.val)
    then (ok .None : RustM (core.option.Option Usize)) else ok (.Some ⟨a.bv + n.bv⟩)) = _
  have lt : a.val + n.val < 2 ^ UScalarTy.Usize.numBits := by rw [h]; exact b.bv.isLt
  rw [ite_eq_right (by simpa using lt)]
  congr 2
  apply UScalar.eq_of_val_eq
  exact (BitVec.toNat_add _ _).trans ((Nat.mod_eq_of_lt lt).trans h)

theorem arm_frame_words (a b c d : Slice U8)
    (wa : stack_args.read_u32 a 0#usize = ok (some 2847898621#u32))
    (wb : stack_args.read_u32 b 0#usize = ok (some 2432697341#u32))
    (wc : stack_args.read_u32 c 0#usize = ok (some 2831252477#u32))
    (wd : stack_args.read_u32 d 0#usize = ok (some 3596551104#u32)) :
    stack_args.step_arm a (init 0#usize) = ok (some (pushed,true,none)) ∧
    stack_args.step_arm b pushed = ok (some (framed,true,none)) ∧
    stack_args.step_arm c framed = ok (some (popped,true,none)) ∧
    stack_args.step_arm d popped = ok (some (popped,false,none)) := by
  have ab := advance_pos 0#usize 4#usize 4#usize (by simp)
  have bc := advance_pos 4#usize 4#usize 8#usize (by simp)
  have cd := advance_pos 8#usize 4#usize 12#usize (by simp)
  refine ⟨?_,?_,?_,?_⟩
  all_goals unfold stack_args.step_arm
  all_goals first | rw [wa] | rw [wb] | rw [wc] | rw [wd]
  all_goals simp! +decide [init,pushed,framed,popped,lift,ab,bc,cd,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  all_goals simp! +decide [-BitVec.ushiftRight_eq,-BitVec.shiftLeft_eq,stack_args.arm_pair_op,stack_args.arm_add_imm,stack_args.arm_pair_info,
    stack_args.arm_wb,stack_args.arm_pair_mem,stack_args.arm_apply_wb,stack_args.mem_access,
    stack_args.range_ok,stack_args.mem_store,stack_args.mem_load,stack_args.hits_saved,stack_args.overlap,
    stack_args.St.with_fp,stack_args.St.with_sp,lift,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.num.I32.checked_add,core.num.I32.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_i32,IScalar.overflowing_add,
    HShiftRight.hShiftRight,HShiftLeft.hShiftLeft,
    UScalar.shiftRight_IScalar,UScalar.shiftRight,UScalar.shiftLeft_IScalar,UScalar.shiftLeft,
    IScalar.shiftRight_IScalar,IScalar.shiftRight,IScalar.shiftLeft_IScalar,IScalar.shiftLeft,
    IScalar.shiftLeft_UScalar]
  all_goals simp! +decide [core.U8.Insts.CoreCmpPartialEqU8]
  all_goals simp! only [bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  all_goals
    simp! +decide [HDiv.hDiv,IScalar.div,IScalar.toNat,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.cmp.PartialEq.ne.default,core.I32.Insts.CoreCmpPartialEqI32]
    have add (x y : I32) : (x + y) = IScalar.add x y := rfl
    simp! +decide [add,IScalar.add,IScalar.tryMk,IScalar.tryMkOpt,RustM.ofOption,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]

open AArch64 in
structure ArmFrameCode (s : State) (a b c d : Slice U8) : Prop where
  wa : stack_args.read_u32 a 0#usize = ok (some 2847898621#u32)
  wb : stack_args.read_u32 b 0#usize = ok (some 2432697341#u32)
  wc : stack_args.read_u32 c 0#usize = ok (some 2831252477#u32)
  wd : stack_args.read_u32 d 0#usize = ok (some 3596551104#u32)
  fa : read s.mem s.pc 4 = 0xa9bf7bfd
  fb : read (steps s 1).mem (steps s 1).pc 4 = 0x910003fd
  fc : read (steps s 2).mem (steps s 2).pc 4 = 0xa8c17bfd
  fd : read (steps s 3).mem (steps s 3).pc 4 = 0xd65f03c0

open AArch64 in
theorem arm_frame_run (e : Entry) (s : State) (a b c d : Slice U8)
    (old : RefinesArm e (init 0#usize) s) (ready : s.fault = false)
    (aligned : PublicArm.CheckSPAlignment s)
    (code : ArmFrameCode s a b c d) :
    PublicIsa.Arm.run s 4 = some (steps s 4) ∧
    RefinesArm e pushed (steps s 1) ∧ RefinesArm e framed (steps s 2) ∧
    RefinesArm e popped (steps s 3) ∧ RefinesArm e popped (steps s 4) ∧
    stack_args.step_arm d popped = ok (some (popped,false,none)) ∧ (steps s 4).pc = s.x 30 := by
  obtain ⟨wa,wb,wc,wd,fa,fb,fc,fd⟩ := code
  obtain ⟨ha,hb,hc,hd⟩ := arm_frame_words a b c d wa wb wc wd
  have sa : steps s 1 = step s 0xa9bf7bfd := congrArg (step s) fa
  have sb : steps s 2 = step (steps s 1) 0x910003fd := congrArg (step _) fb
  have sc : steps s 3 = step (steps s 2) 0xa8c17bfd := congrArg (step _) fc
  have sd : steps s 4 = step (steps s 3) 0xd65f03c0 := congrArg (step _) fd
  have ra : (steps s 1).fault = false := by rw [sa,step,ite_eq_right (by simp [ready])]; exact ready
  have rb : (steps s 2).fault = false := by rw [sb,step,ite_eq_right (by simp [ra])]; exact ra
  have rc : (steps s 3).fault = false := by rw [sc,step,ite_eq_right (by simp [rb])]; exact rb
  have aa : PublicArm.CheckSPAlignment (steps s 1) := by
    rw [sa,step,ite_eq_right (by simp [ready])]
    change (s.sp + (-16)) &&& 15 = 0
    have mask (x : Addr) : (x &&& 15).toNat = x.toNat % 16 := by
      rw [BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat aligned
    rw [mask] at h ⊢
    change s.sp.toNat % 16 = 0 at h
    rw [BitVec.toNat_add]
    change (s.sp.toNat + 18446744073709551600) % 18446744073709551616 % 16 = 0
    omega
  have ab : PublicArm.CheckSPAlignment (steps s 2) := by
    rw [sb,step,ite_eq_right (by simp [ra])]
    exact aa
  have ac : PublicArm.CheckSPAlignment (steps s 3) := by
    rw [sc,step,ite_eq_right (by simp [rb]),sb,step,ite_eq_right (by simp [ra]),
      sa,step,ite_eq_right (by simp [ready])]
    change (s.sp + (-16) + 16) &&& 15 = 0
    rw [BitVec.add_assoc,show (-16 : Addr) + 16 = 0#64 by decide,BitVec.add_zero]
    exact aligned
  constructor
  · rw [PublicIsa.Arm.run_cons _ _ 3 fa (PublicIsa.Arm.frame_steps s ready aligned).1,← sa,
        PublicIsa.Arm.run_cons _ _ 2 fb (PublicIsa.Arm.frame_steps _ ra aa).2.1,← sb,
        PublicIsa.Arm.run_cons _ _ 1 fc (PublicIsa.Arm.frame_steps _ rb ab).2.2.1,← sc,
        PublicIsa.Arm.run_cons _ _ 0 fd (PublicIsa.Arm.frame_steps _ rc ac).2.2.2,← sd]
    rfl
  have pa : RefinesArm e pushed (steps s 1) := by
    rw [sa]
    exact (arm_spill _ _ _ 4#usize old rfl rfl (-16)#i32 (by decide) ready).sound old
      (step_arm_sound _ _ _ _ _ old.wf ha).1
  have pb : RefinesArm e framed (steps s 2) := by
    rw [sb]
    exact (arm_frame _ _ _ 8#usize pa.wf ra).sound pa (step_arm_sound _ _ _ _ _ pa.wf hb).1
  have lr : read (steps s 2).mem ((steps s 2).sp + 8) 8 = s.x 30 := by
    rw [sb,step,ite_eq_right (by simp [ra]),sa,step,ite_eq_right (by simp [ready])]
    exact roundtrip (Isa.write s.mem (s.sp + (-16)) 8 (s.x 29)) (s.sp + (-16) + 8) _
  have fresh : e.data (s.x 30) := old.regs _ ⟨30,by decide,rfl⟩
  have pc : RefinesArm e popped (steps s 3) := by
    rw [sc]
    exact (arm_reload _ _ _ 12#usize pb rfl (by decide) (lr.symm ▸ fresh)
      0#i32 (by decide) rb).sound pb (step_arm_sound _ _ _ _ _ pb.wf hc).1
  refine ⟨pa,pb,pc,?_⟩
  rw [sd,step,ite_eq_right (by simp [rc])]
  refine ⟨pc,hd,?_⟩
  change (steps s 3).x 30 = _
  rw [sc,step,ite_eq_right (by simp [rb])]
  exact lr

end inline_hook_core.StackArgs
