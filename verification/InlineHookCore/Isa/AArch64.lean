import InlineHookCore.Isa.Memory
import InlineHookCore.Verification.Relocation

namespace AArch64
open Isa
abbrev Word := BitVec 32

structure State where
  pc : Addr := 0
  x : Fin 31 → Addr := fun _ => 0
  sp : Addr := 0
  nzcv : Addr := 0
  fpcr : Word := 0
  fpsr : Word := 0
  q : Fin 32 → BitVec 128 := fun _ => 0
  mem : Memory := fun _ => 0
  tpidr_el0 : Addr := 0
  fault : Bool := false
  -- Identity in the absence of FEAT_PAuth.
  signIA : Addr → Addr → Addr := fun lr _ => lr
  authIA : Addr → Addr → Option Addr := fun lr _ => some lr

def reg (s : State) (i : Nat) : Addr := if h : i < 31 then s.x ⟨i,h⟩ else 0
def put (s : State) (i : Nat) (v : Addr) : State :=
  {s with x := fun j => if j.val == i then v else s.x j}
def putQ (s : State) (i : Nat) (v : BitVec 128) : State :=
  {s with q := fun j => if j.val == i then v else s.q j}

def cond (flags : Addr) (c : Nat) : Bool :=
  let n := flags.getLsbD 31
  let z := flags.getLsbD 30
  let carry := flags.getLsbD 29
  let v := flags.getLsbD 28
  let pass := match c / 2 with
    | 0 => z | 1 => carry | 2 => n | 3 => v | 4 => carry && !z
    | 5 => n == v | 6 => (n == v) && !z | _ => true
  if c % 2 == 1 && c != 15 then !pass else pass

inductive Op where
  | branch (link : Bool)
  | cc (c : Nat)
  | cb (wide nonzero : Bool) (r : Nat)
  | tb (bit : Nat) (nonzero : Bool) (r : Nat)
  | literal (vector : Bool) (kind r : Nat)
  | address (r : Nat)
  | pair (load vector : Bool) (a b : Nat) (off : Addr)
  | single (load wide : Bool) (r : Nat) (off : Addr)
  | adjust (offset : Addr)
  | mov (dst src : Nat)
  | moveWide (keep : Bool) (dst : Nat) (hw : BitVec 2) (v : BitVec 16)
  | fromSP (dst : Nat) (offset : Addr)
  | indirect (src : Nat)
  | sys (load : Bool) (code : Word) (r : Nat)
  | tlsLoad (offset : Addr) | tlsAdd
  | indexed (load : Bool) (a : Nat) (second : Option Nat) (base mode : Nat) (off : Addr)
  | frameAdd (dst src : Nat) (off : Addr)
  | hint | pac | aut | invalid
  deriving DecidableEq, Repr

def is19 (w : Word) : Bool :=
  w &&& 0xff000000 == 0x54000000 || w &&& 0x7e000000 == 0x34000000 ||
  w &&& 0x3b000000 == 0x18000000

def is14 (w : Word) : Bool := w &&& 0x7e000000 == 0x36000000

def decode19 (w : Word) : Op :=
  let r := (w &&& 31).toNat
  if w &&& 0xff000000 == 0x54000000 then .cc (r % 16)
  else if w &&& 0x7e000000 == 0x34000000 then .cb (w.getLsbD 31) (w.getLsbD 24) r
  else .literal (w.getLsbD 26) (w >>> 30).toNat r

def decode14 (w : Word) : Op :=
  .tb ((if w.getLsbD 31 then 32 else 0) + (w.extractLsb' 19 5).toNat)
    (w.getLsbD 24) (w &&& 31).toNat

-- Reject constrained-unpredictable writeback aliases and duplicate load
-- destinations before assigning any sequential register update order.
private def indexed (ld : Bool) (r : Nat) (second : Option Nat) (rn mode : Nat)
    (off : Addr) : Op :=
  if ((mode == 1 || mode == 3) && rn != 31 && (rn == r || second == some rn)) ||
      (ld && second == some r) then .invalid
  else .indexed ld r second rn mode off

def decode (w : Word) : Op :=
  let r := (w &&& 31).toNat
  let rn := (w.extractLsb' 5 5).toNat
  let imm := (w.extractLsb' 10 12).zeroExtend 64
  let ld := w.getLsbD 22
  let vec := w.getLsbD 26
  if w &&& 0x7c000000 == 0x14000000 then .branch (w.getLsbD 31)
  else if is19 w then decode19 (w &&& 0xff00001f)
  else if is14 w then decode14 (w &&& 0xfff8001f)
  else if w &&& 0x1f000000 == 0x10000000 then .address r
  else if w &&& 0xfbc003e0 == 0xa90003e0 || w &&& 0xfbc003e0 == 0xa94003e0 then
    let rt2 := (w.extractLsb' 10 5).toNat
    if ld && r == rt2 then .invalid else
    .pair ld vec r rt2
      ((w.extractLsb' 15 7).signExtend 64 <<< (if vec then 4 else 3 : Nat))
  else if w &&& 0xbf8003e0 == 0xb90003e0 then
    .single ld (w.getLsbD 30) r (imm <<< (if w.getLsbD 30 then 3 else 2 : Nat))
  else if w &&& 0xbfc003ff == 0x910003ff then .adjust (if w.getLsbD 30 then -imm else imm)
  else if w &&& 0xffc003e0 == 0x910003e0 then .fromSP r imm
  else if w &&& 0xffe0ffe0 == 0xaa0003e0 then .mov r (w.extractLsb' 16 5).toNat
  else if w &&& 0xfffffc1f == 0xd61f0000 || w &&& 0xfffffc1f == 0xd65f0000 then .indirect rn
  else if w &&& 0xffffff3f == 0xd503241f || w == 0xd503201f then .hint
  else if w == 0xd503233f then .pac
  else if w == 0xd50323bf then .aut
  else if w &&& 0xffdfffe0 == 0xd51b4200 || w &&& 0xffdfffc0 == 0xd51b4400 ||
          w &&& 0xffffffe0 == 0xd53bd040 then .sys (w.getLsbD 21) (w &&& 0xffdfffe0) r
  else if w &&& 0xffc003ff == 0xf9400021 then .tlsLoad (imm <<< 3)
  else if w == 0x8b010000 then .tlsAdd
  else if w &&& 0xdf800000 == 0xd2800000 then
    .moveWide (w.getLsbD 29) r (w.extractLsb' 21 2) (w.extractLsb' 5 16)
  else if w &&& 0xfe000000 == 0xa8000000 then
    indexed ld r (some (w.extractLsb' 10 5).toNat) rn (w.extractLsb' 23 2).toNat
      ((w.extractLsb' 15 7).signExtend 64 <<< 3)
  else if w &&& 0xff800000 == 0xf9000000 then .indexed ld r none rn 2 (imm <<< 3)
  else if w &&& 0xffa00000 == 0xf8000000 && w.extractLsb' 10 2 != 2 then
    indexed ld r none rn (w.extractLsb' 10 2).toNat ((w.extractLsb' 12 9).signExtend 64)
  else if w &&& 0xbf800000 == 0x91000000 then
    let n := if w.getLsbD 22 then imm <<< 12 else imm
    .frameAdd r rn (if w.getLsbD 30 then -n else n)
  else .invalid

theorem overlapping_accesses_rejected :
    [0xf8408421, 0xf8008c21, 0xa9bf0420, 0xa8c10040, 0xa94003e0,
     0xa8c17fff, 0xa9407fff, 0xa8407fff].map decode =
      List.replicate 8 .invalid := by decide +kernel

def target (w : Word) (pc : Addr) : Addr :=
  if w &&& 0x1f000000 == 0x10000000 then
    if w &&& 0x80000000 != 0 then (pc &&& ~~~(4095 : Addr)) + (Relocation.unpack21 w <<< 12)
    else pc + Relocation.unpack21 w
  else if w &&& 0x7c000000 == 0x14000000 then pc + Relocation.branchOffset w 26 0
  else if w &&& 0x7e000000 == 0x36000000 then pc + Relocation.branchOffset w 14 5
  else pc + Relocation.branchOffset w 19 5

def baseReg (s : State) (r : Nat) := if r == 31 then s.sp else reg s r
def setBase (s : State) (r : Nat) (v : Addr) :=
  if r == 31 then {s with sp := v} else put s r v

def execute (s : State) (op : Op) (dest next : Addr) : State :=
  let t := {s with pc := next}
  let branch := fun (take : Bool) => if take then {s with pc := dest} else t
  match op with
  | .branch link => if link then put (branch true) 30 next else branch true
  | .cc c => branch (cond s.nzcv c)
  | .cb wide nz r => branch (((reg s r &&& (if wide then ~~~0 else 0xffffffff)) != 0) == nz)
  | .tb bit nz r => branch ((reg s r).getLsbD bit == nz)
  | .address r => put t r dest
  | .literal vec k r =>
    if vec then match k with
      | 0 => putQ t r ((read s.mem dest 4).zeroExtend 128)
      | 1 => putQ t r ((read s.mem dest 8).zeroExtend 128)
      | 2 => putQ t r (read s.mem dest 16)
      | _ => {s with fault := true}
    else match k with
      | 0 => put t r ((read s.mem dest 4).zeroExtend 64)
      | 1 => put t r (read s.mem dest 8)
      | 2 => put t r ((read s.mem dest 4).signExtend 64)
      | _ => t -- PRFM
  | .pair load vec a b off =>
    let p := s.sp + off
    if vec then
      if load then putQ (putQ t a (read s.mem p 16)) b (read s.mem (p+16) 16)
      else {t with mem := write (write s.mem p 16 (s.q (Fin.ofNat 32 a))) (p+16) 16 (s.q (Fin.ofNat 32 b))}
    else if load then put (put t a (read s.mem p 8)) b (read s.mem (p+8) 8)
    else {t with mem := write (write s.mem p 8 (reg s a)) (p+8) 8 (reg s b)}
  | .single load wide r off =>
    let p := s.sp + off
    if load then put t r (if wide then read s.mem p 8 else (read s.mem p 4).zeroExtend 64)
    else {t with mem := if wide then write s.mem p 8 (reg s r)
                         else write s.mem p 4 ((reg s r).setWidth 32)}
  | .adjust n => {t with sp := s.sp + n}
  | .mov d r => put t d (reg s r)
  | .moveWide keep d hw v =>
    let off := (hw ++ 0#4).toNat
    let old := if keep then reg s d else 0
    put t d ((old &&& ~~~((0xffff : Addr) <<< off)) ||| (v.zeroExtend 64 <<< off))
  | .fromSP d off => put t d (s.sp + off)
  | .indirect r => {t with pc := reg s r}
  | .sys load code r =>
    if load then put t r (match code.toNat with
      | 0xd51b4200 => s.nzcv | 0xd51b4400 => s.fpcr.zeroExtend 64
      | 0xd51b4420 => s.fpsr.zeroExtend 64 | _ => s.tpidr_el0)
    else match code.toNat with
      | 0xd51b4200 => {t with nzcv := reg s r &&& 0xf0000000}
      | 0xd51b4400 => {t with fpcr := (reg s r).setWidth 32}
      | _ => {t with fpsr := (reg s r).setWidth 32}
  | .tlsLoad off => put t 1 (read s.mem (reg s 1 + off) 8)
  | .tlsAdd => put t 0 (reg s 0 + reg s 1)
  | .frameAdd d r off => setBase t d (baseReg s r + off)
  | .indexed load a b rn mode off =>
    let base := baseReg s rn
    let p := if mode == 1 then base else base + off
    let u := if mode == 1 || mode == 3 then setBase t rn (base + off) else t
    if load then
      let v := put u a (read s.mem p 8)
      match b with
      | some r => put v r (read s.mem (p+8) 8)
      | none => v
    else
      let m := write s.mem p 8 (reg s a)
      {u with mem := match b with
        | some r => write m (p+8) 8 (reg s r)
        | none => m}
  | .hint => t
  | .aut =>
    match s.authIA (s.x 30) s.sp with
    | some lr => put t 30 lr
    | none => {s with fault := true}
  | .pac => put t 30 (s.signIA (reg s 30) s.sp)
  | .invalid => {s with fault := true}

def step (s : State) (w : Word) : State :=
  if s.fault then s else execute s (decode w) (target w s.pc) (s.pc+4)

def steps (s : State) : Nat → State
  | 0 => s
  | n+1 => steps (step s (read s.mem s.pc 4)) n

theorem bl_link (s : State) (ok : s.fault = false) (w : Word)
    (h : decode w = .branch true) :
    (step s w).x 30 = s.pc + 4 ∧ (step s w).pc = target w s.pc := by
  rw [step, ok, h]
  exact ⟨rfl, rfl⟩

theorem branch_equivalence (s : State) (ok : s.fault = false) (w z : Word)
    (dst : Addr) (same : decode w = decode z) (jump : decode z = .branch false)
    (address : target w s.pc = target z dst) :
    step s w = step {s with pc := dst} z := by
  simp [step, ok, same, jump, address, execute]

-- Guarded target with the incoming branch type supplied by the edge.
inductive Incoming where
  | direct | call | jump | veneer
  deriving DecidableEq

def landing (edge : Incoming) (w : Word) : Bool :=
  match edge with
  | .direct => true
  | .call => w == 0xd503245f || w == 0xd50324df
  | .jump => w == 0xd503249f || w == 0xd50324df
  | .veneer => w == 0xd503245f || w == 0xd503249f || w == 0xd50324df

def land (edge : Incoming) (s : State) (w : Word) :=
  if landing edge w then step s w else {s with fault := true}

theorem bti_words :
    [0xd503241f,0xd503245f,0xd503249f,0xd50324df].map decode = [.hint,.hint,.hint,.hint] ∧
    [0xd503241f,0xd503245f,0xd503249f,0xd50324df].map (landing .call) =
      [false,true,false,true] ∧
    [0xd503241f,0xd503245f,0xd503249f,0xd50324df].map (landing .jump) =
      [false,false,true,true] := by decide +kernel

theorem bti_landing (edge : Incoming) (s : State) (ready : s.fault = false) :
    land edge s 0xd50324df = {s with pc := s.pc+4} := by
  have ok : landing edge 0xd50324df = true := by cases edge <;> rfl
  rw [land,ite_eq_left ok,step,ite_eq_right (by simp [ready])]
  rfl

theorem bti_fault (edge : Incoming) (s : State) (w : Word) (bad : landing edge w = false) :
    (land edge s w).fault = true := by simp [land,bad]

def paciasp (s : State) := execute s (decode 0xd503233f) 0 s.pc
def autiasp (s : State) := execute s (decode 0xd50323bf) 0 s.pc

theorem pac_roundtrip (s : State)
    (key : s.authIA (s.signIA (s.x 30) s.sp) s.sp = some (s.x 30)) :
    autiasp (paciasp s) = s := by
  have pac : decode 0xd503233f = .pac := rfl
  have aut : decode 0xd50323bf = .aut := rfl
  have lr : reg s 30 = s.x 30 := rfl
  simp only [autiasp,paciasp,pac,aut,execute,put,lr,show (30 : Fin 31).val = 30 from rfl,
    beq_self_eq_true,ite_true,key]
  congr 1
  funext i
  by_cases h : i.val = 30
  · have hi : i = 30 := Fin.ext h
    subst i
    rfl
  · simp [h]

end AArch64
