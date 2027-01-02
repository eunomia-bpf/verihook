import InlineHookCore.Isa.PublicRules
namespace PublicIsa
open Isa
namespace Intel
open X86_64 PublicX86

-- XCHG EAX,ECX is outside the common instruction subset.
theorem exchange_excluded (b : Bytes) (head : b 0 = 0x91) :
    decode b = (0,.invalid) := by
  simp [decode,head]

-- The instruction length and operands are supplied by the local decoder.
-- Public targets must pass the upstream 48-bit canonicality check.
def Agrees (op : Op) (inst : Instr) (s : Cpu) (next : Addr) :=
  execute s op next = eval s next inst

-- ENDBR64 (`F3 0F 1E FA`) is a no-op in both models: the local execute arm
-- and the upstream `endbr64` arm both advance only RIP.
theorem endbr_agrees (s : Cpu) (p : Addr) :
    Agrees .endbr .endbr64 s p := rfl

private theorem flag_ne (f : Addr) (i j : Nat) (hj : j < 64) (hij : i ≠ j)
    (b : Bool) :
    (flag f i b).getLsbD j = f.getLsbD j := by
  have h0 : ((1 : Addr) <<< i).getLsbD j = false := by
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hlt : j < i
    · simp [hlt]
    · have : j - i ≠ 0 := by omega
      simp [this]
  cases b
  · unfold flag
    show (f &&& ~~~((1 : Addr) <<< i)).getLsbD j = f.getLsbD j
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, h0]; simp [hj]
  · unfold flag
    show (f ||| ((1 : Addr) <<< i)).getLsbD j = f.getLsbD j
    rw [BitVec.getLsbD_or, h0]; simp

-- Writing flag bit `i` sets its value to `b`.
private theorem flag_self (f : Addr) (i : Nat) (hi : i < 64) (b : Bool) :
    (flag f i b).getLsbD i = b := by
  have h1 : ((1 : Addr) <<< i).getLsbD i = true := by
    rw [BitVec.getLsbD_shiftLeft]; simp [hi]
  cases b
  · unfold flag
    show (f &&& ~~~((1 : Addr) <<< i)).getLsbD i = false
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, h1]; simp [hi]
  · unfold flag
    show (f ||| ((1 : Addr) <<< i)).getLsbD i = true
    rw [BitVec.getLsbD_or, h1]; simp

private theorem flagChain_cld (f : Addr) :
    (flag (flag (flag (flag (flag (flag (flag f 0 (f.getLsbD 0)) 2 (f.getLsbD 2)) 4 (f.getLsbD 4)) 6 (f.getLsbD 6)) 7 (f.getLsbD 7)) 10 false) 11 (f.getLsbD 11)) = flag f 10 false := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h0 : j = 0
  · subst h0
    simp only [flag_ne _ 11 0 (by decide) (by decide), flag_ne _ 10 0 (by decide) (by decide), flag_ne _ 7 0 (by decide) (by decide), flag_ne _ 6 0 (by decide) (by decide), flag_ne _ 4 0 (by decide) (by decide), flag_ne _ 2 0 (by decide) (by decide), flag_self _ 0 (by decide) (f.getLsbD 0), flag_ne _ 10 0 (by decide) (by decide)]
  ·
    by_cases h2 : j = 2
    · subst h2
      simp only [flag_ne _ 11 2 (by decide) (by decide), flag_ne _ 10 2 (by decide) (by decide), flag_ne _ 7 2 (by decide) (by decide), flag_ne _ 6 2 (by decide) (by decide), flag_ne _ 4 2 (by decide) (by decide), flag_self _ 2 (by decide) (f.getLsbD 2), flag_ne _ 0 2 (by decide) (by decide), flag_ne _ 10 2 (by decide) (by decide)]
    ·
      by_cases h4 : j = 4
      · subst h4
        simp only [flag_ne _ 11 4 (by decide) (by decide), flag_ne _ 10 4 (by decide) (by decide), flag_ne _ 7 4 (by decide) (by decide), flag_ne _ 6 4 (by decide) (by decide), flag_self _ 4 (by decide) (f.getLsbD 4), flag_ne _ 2 4 (by decide) (by decide), flag_ne _ 0 4 (by decide) (by decide), flag_ne _ 10 4 (by decide) (by decide)]
      ·
        by_cases h6 : j = 6
        · subst h6
          simp only [flag_ne _ 11 6 (by decide) (by decide), flag_ne _ 10 6 (by decide) (by decide), flag_ne _ 7 6 (by decide) (by decide), flag_self _ 6 (by decide) (f.getLsbD 6), flag_ne _ 4 6 (by decide) (by decide), flag_ne _ 2 6 (by decide) (by decide), flag_ne _ 0 6 (by decide) (by decide), flag_ne _ 10 6 (by decide) (by decide)]
        ·
          by_cases h7 : j = 7
          · subst h7
            simp only [flag_ne _ 11 7 (by decide) (by decide), flag_ne _ 10 7 (by decide) (by decide), flag_self _ 7 (by decide) (f.getLsbD 7), flag_ne _ 6 7 (by decide) (by decide), flag_ne _ 4 7 (by decide) (by decide), flag_ne _ 2 7 (by decide) (by decide), flag_ne _ 0 7 (by decide) (by decide), flag_ne _ 10 7 (by decide) (by decide)]
          ·
            by_cases h10 : j = 10
            · subst h10
              simp only [flag_ne _ 11 10 (by decide) (by decide), flag_self _ 10 (by decide) false, flag_ne _ 7 10 (by decide) (by decide), flag_ne _ 6 10 (by decide) (by decide), flag_ne _ 4 10 (by decide) (by decide), flag_ne _ 2 10 (by decide) (by decide), flag_ne _ 0 10 (by decide) (by decide), flag_self _ 10 (by decide) false]
            ·
              by_cases h11 : j = 11
              · subst h11
                simp only [flag_self _ 11 (by decide) (f.getLsbD 11), flag_ne _ 10 11 (by decide) (by decide), flag_ne _ 7 11 (by decide) (by decide), flag_ne _ 6 11 (by decide) (by decide), flag_ne _ 4 11 (by decide) (by decide), flag_ne _ 2 11 (by decide) (by decide), flag_ne _ 0 11 (by decide) (by decide), flag_ne _ 10 11 (by decide) (by decide)]
              ·
                simp only [flag_ne _ 11 j hj (fun h => h11 h.symm), flag_ne _ 10 j hj (fun h => h10 h.symm), flag_ne _ 7 j hj (fun h => h7 h.symm), flag_ne _ 6 j hj (fun h => h6 h.symm), flag_ne _ 4 j hj (fun h => h4 h.symm), flag_ne _ 2 j hj (fun h => h2 h.symm), flag_ne _ 0 j hj (fun h => h0 h.symm), flag_ne _ 10 j hj (fun h => h10 h.symm)]

private theorem flagChain_arith (f : Addr) (c0 c2 c4 c6 c7 c11 : Bool) :
    (flag (flag (flag (flag (flag (flag f 0 c0) 2 c2) 4 c4) 6 c6) 7 c7) 11 c11) = (flag (flag (flag (flag (flag (flag (flag f 0 c0) 2 c2) 4 c4) 6 c6) 7 c7) 10 (f.getLsbD 10)) 11 c11) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h0 : j = 0
  · subst h0
    simp only [flag_ne _ 11 0 (by decide) (by decide), flag_ne _ 7 0 (by decide) (by decide), flag_ne _ 6 0 (by decide) (by decide), flag_ne _ 4 0 (by decide) (by decide), flag_ne _ 2 0 (by decide) (by decide), flag_self _ 0 (by decide) c0, flag_ne _ 11 0 (by decide) (by decide), flag_ne _ 10 0 (by decide) (by decide), flag_ne _ 7 0 (by decide) (by decide), flag_ne _ 6 0 (by decide) (by decide), flag_ne _ 4 0 (by decide) (by decide), flag_ne _ 2 0 (by decide) (by decide), flag_self _ 0 (by decide) c0]
  ·
    by_cases h2 : j = 2
    · subst h2
      simp only [flag_ne _ 11 2 (by decide) (by decide), flag_ne _ 7 2 (by decide) (by decide), flag_ne _ 6 2 (by decide) (by decide), flag_ne _ 4 2 (by decide) (by decide), flag_self _ 2 (by decide) c2, flag_ne _ 0 2 (by decide) (by decide), flag_ne _ 11 2 (by decide) (by decide), flag_ne _ 10 2 (by decide) (by decide), flag_ne _ 7 2 (by decide) (by decide), flag_ne _ 6 2 (by decide) (by decide), flag_ne _ 4 2 (by decide) (by decide), flag_self _ 2 (by decide) c2, flag_ne _ 0 2 (by decide) (by decide)]
    ·
      by_cases h4 : j = 4
      · subst h4
        simp only [flag_ne _ 11 4 (by decide) (by decide), flag_ne _ 7 4 (by decide) (by decide), flag_ne _ 6 4 (by decide) (by decide), flag_self _ 4 (by decide) c4, flag_ne _ 2 4 (by decide) (by decide), flag_ne _ 0 4 (by decide) (by decide), flag_ne _ 11 4 (by decide) (by decide), flag_ne _ 10 4 (by decide) (by decide), flag_ne _ 7 4 (by decide) (by decide), flag_ne _ 6 4 (by decide) (by decide), flag_self _ 4 (by decide) c4, flag_ne _ 2 4 (by decide) (by decide), flag_ne _ 0 4 (by decide) (by decide)]
      ·
        by_cases h6 : j = 6
        · subst h6
          simp only [flag_ne _ 11 6 (by decide) (by decide), flag_ne _ 7 6 (by decide) (by decide), flag_self _ 6 (by decide) c6, flag_ne _ 4 6 (by decide) (by decide), flag_ne _ 2 6 (by decide) (by decide), flag_ne _ 0 6 (by decide) (by decide), flag_ne _ 11 6 (by decide) (by decide), flag_ne _ 10 6 (by decide) (by decide), flag_ne _ 7 6 (by decide) (by decide), flag_self _ 6 (by decide) c6, flag_ne _ 4 6 (by decide) (by decide), flag_ne _ 2 6 (by decide) (by decide), flag_ne _ 0 6 (by decide) (by decide)]
        ·
          by_cases h7 : j = 7
          · subst h7
            simp only [flag_ne _ 11 7 (by decide) (by decide), flag_self _ 7 (by decide) c7, flag_ne _ 6 7 (by decide) (by decide), flag_ne _ 4 7 (by decide) (by decide), flag_ne _ 2 7 (by decide) (by decide), flag_ne _ 0 7 (by decide) (by decide), flag_ne _ 11 7 (by decide) (by decide), flag_ne _ 10 7 (by decide) (by decide), flag_self _ 7 (by decide) c7, flag_ne _ 6 7 (by decide) (by decide), flag_ne _ 4 7 (by decide) (by decide), flag_ne _ 2 7 (by decide) (by decide), flag_ne _ 0 7 (by decide) (by decide)]
          ·
            by_cases h10 : j = 10
            · subst h10
              simp only [flag_ne _ 11 10 (by decide) (by decide), flag_ne _ 7 10 (by decide) (by decide), flag_ne _ 6 10 (by decide) (by decide), flag_ne _ 4 10 (by decide) (by decide), flag_ne _ 2 10 (by decide) (by decide), flag_ne _ 0 10 (by decide) (by decide), flag_ne _ 11 10 (by decide) (by decide), flag_self _ 10 (by decide) (f.getLsbD 10), flag_ne _ 7 10 (by decide) (by decide), flag_ne _ 6 10 (by decide) (by decide), flag_ne _ 4 10 (by decide) (by decide), flag_ne _ 2 10 (by decide) (by decide), flag_ne _ 0 10 (by decide) (by decide)]
            ·
              by_cases h11 : j = 11
              · subst h11
                simp only [flag_self _ 11 (by decide) c11, flag_ne _ 7 11 (by decide) (by decide), flag_ne _ 6 11 (by decide) (by decide), flag_ne _ 4 11 (by decide) (by decide), flag_ne _ 2 11 (by decide) (by decide), flag_ne _ 0 11 (by decide) (by decide), flag_self _ 11 (by decide) c11, flag_ne _ 10 11 (by decide) (by decide), flag_ne _ 7 11 (by decide) (by decide), flag_ne _ 6 11 (by decide) (by decide), flag_ne _ 4 11 (by decide) (by decide), flag_ne _ 2 11 (by decide) (by decide), flag_ne _ 0 11 (by decide) (by decide)]
              ·
                simp only [flag_ne _ 11 j hj (fun h => h11 h.symm), flag_ne _ 7 j hj (fun h => h7 h.symm), flag_ne _ 6 j hj (fun h => h6 h.symm), flag_ne _ 4 j hj (fun h => h4 h.symm), flag_ne _ 2 j hj (fun h => h2 h.symm), flag_ne _ 0 j hj (fun h => h0 h.symm), flag_ne _ 11 j hj (fun h => h11 h.symm), flag_ne _ 10 j hj (fun h => h10 h.symm), flag_ne _ 7 j hj (fun h => h7 h.symm), flag_ne _ 6 j hj (fun h => h6 h.symm), flag_ne _ 4 j hj (fun h => h4 h.symm), flag_ne _ 2 j hj (fun h => h2 h.symm), flag_ne _ 0 j hj (fun h => h0 h.symm)]

-- CLD (`FC`) clears only DF (RFLAGS bit 10) in both models; every other
-- flag bit is preserved.
theorem cld_agrees (s : Cpu) (p : Addr) :
    Agrees .cld (.flagop .cld) s p := by
  simp only [Agrees, execute, eval, Cpu.setFlags, Cpu.flags, Cpu.setRip, reduceCtorEq]
  congr 1
  rw [flagChain_cld s.rflags]

-- FS:-prefixed quadword loads (`64 48 8B ..` / `64 4C 8B ..`) read at
-- `fs_base + disp`: the local `.tls` arm reads `data s.fs_base`, and the
-- upstream `mov` arm reads through `Ea.addr`, which adds the FS segment
-- base to the effective address.
theorem tls_agrees (s : Cpu) (p : Addr) (r : Reg) :
    Agrees (.tls r) (.mov .q (.reg r) (.mem ⟨0, none, none, .s1, false, some .fs⟩)) s p := by
  have add0 : ∀ x : Addr, x + 0 = x := fun x => by simp
  simp only [Agrees, execute, eval, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
    Cpu.readMem, Ea.addr, Ea.offset, Cpu.regs, Cpu.segBase, segBase, Cpu.fsBase, wellFormed2,
    Cpu.setRip, add0, reduceCtorEq, ite_false, Bool.not_true, Bool.false_eq_true, put]

-- One upstream `repstrop` step for REP STOSQ (`F3 48 AB`) with RCX = 1:
-- one quadword of RAX at RDI, RCX becomes 0, RDI advances by 8, and RIP
-- stays at the instruction (upstream loops back until RCX = 0 is seen on
-- entry). The result is stated through the local `put` and `write` so the
-- same shape can be iterated.
theorem rep_stosq_step (s : Cpu) (p : Addr)
    (ready : s.gpr 1 = 1) (zero : s.gpr 0 = 0) (forward : !s.rflags.getLsbD 10) :
    eval s p (.repstrop .rep .stos .q) =
      put (put { s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0) } 1 0) 7 (s.gpr 7 + 8) := by
  have rep : repApplies .rep .stos = true := rfl
  have term : ∀ b : Bool, RepPrefix.terminates .rep b = false := fun _ => rfl
  have f10 : s.rflags.getLsbD 10 = false := by
    cases h : s.rflags.getLsbD 10 <;> simp_all
  have h10 : ((1 : Addr) == 0) = false := rfl
  unfold eval stringIter Cpu.getReg Cpu.readMem Cpu.writeMem Cpu.setReg Cpu.setRip Cpu.flags
  simp only [ready, zero, f10, h10, rep, term, Size.bytes, Cpu.regs, Reg.rcx, Reg.rdi, Reg.rax,
    reduceCtorEq, ite_true, ite_false, beq_self_eq_true, decide_true, decide_false,
    Bool.false_eq_true, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true,
    show ∀ x : Addr, x + 8#64 = x + 8 from fun _ => rfl,
    show ((1 : Addr) - 1) = 0 from rfl]
  congr 1
  · funext i
    by_cases h1 : i = 1
    · subst h1
      simp [put]
    · by_cases h7 : i = 7
      · subst h7
        simp [put]
      · simp [put, beq_iff_eq, h1, h7]
  all_goals rfl

-- Eight upstream `repstrop` steps from RCX = 8 store the same eight
-- quadwords the local `.stosq` arm unrolls into one 64-byte write; the
-- upstream count test happens on entry, so after the eighth iteration
-- RIP is still at the instruction and the ninth step (RCX = 0) advances
-- it.
def stosLoop (s : Cpu) (p : Addr) : Nat → Cpu
  | 0 => s
  | n + 1 => stosLoop (eval s p (.repstrop .rep .stos .q)) p n

-- `writeBlocks m a n 0` writes `n` consecutive zero quadwords at `a`, `a+8`,
-- ..., `a + 8*(n-1)`: the memory after `n` REP STOSQ iterations.
private def writeBlocks (m : Memory) (a : Addr) (v : Addr) : Nat → Memory
  | 0 => m
  | n + 1 => writeBlocks (write m a 8 v) (a + 8) v n

theorem stosq_unroll (s : Cpu) (p : Addr)
    (ready : s.gpr 1 = 8) (zero : s.gpr 0 = 0) (forward : !s.rflags.getLsbD 10) :
    execute s .stosq p = { stosLoop s p 8 with rip := p } := by
  have f10 : s.rflags.getLsbD 10 = false := by
    cases h : s.rflags.getLsbD 10 <;> simp_all
  have not0 : ∀ k : Nat, 0 < k → k ≤ 8 → ¬(BitVec.ofNat 64 k = 0) := by
    intro k hk hk8 h0
    have h1 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at h1
    omega
  have ofNat_sub1 : ∀ k : Nat, 1 ≤ k → k ≤ 8 →
      ((BitVec.ofNat 64 k : Addr) - 1) = BitVec.ofNat 64 (k - 1) := by
    intro k hk hk8
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
    have h1 : 2 ^ 64 - 1 + k = (2 ^ 64) + (k - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)
  have step : ∀ (s : Cpu) (k : Nat) (hk : 0 < k) (hk8 : k ≤ 8)
      (hrcx : s.gpr 1 = BitVec.ofNat 64 k) (hzero : s.gpr 0 = 0)
      (hfwd : !s.rflags.getLsbD 10),
      eval s p (.repstrop .rep .stos .q) =
        put (put { s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0) } 1
          (BitVec.ofNat 64 (k - 1))) 7 (s.gpr 7 + 8) := by
    intro s k hk hk8 hrcx hzero hfwd
    have f10' : s.rflags.getLsbD 10 = false := by
      cases h : s.rflags.getLsbD 10 <;> simp_all
    have rep : repApplies .rep .stos = true := rfl
    have term : ∀ b : Bool, RepPrefix.terminates .rep b = false := fun _ => rfl
    have hne : ((BitVec.ofNat 64 k : Addr) == 0) = false := by
      by_cases h0 : BitVec.ofNat 64 k = 0
      · exact absurd h0 (not0 k hk hk8)
      · cases h : (BitVec.ofNat 64 k == 0) with
        | true => exact absurd (beq_iff_eq.mp h) h0
        | false => rfl
    unfold eval stringIter Cpu.getReg Cpu.readMem Cpu.writeMem Cpu.setReg Cpu.setRip Cpu.flags
    simp only [hrcx, hzero, f10', hne, rep, term, Size.bytes, Cpu.regs, Reg.rcx, Reg.rdi, Reg.rax,
      reduceCtorEq, ite_true, ite_false, beq_self_eq_true, decide_true, decide_false,
      Bool.false_eq_true, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true,
      show ∀ x : Addr, x + 8#64 = x + 8 from fun _ => rfl,
      show ((1 : Addr) - 1) = 0 from rfl, ofNat_sub1 k hk (by omega)]
    congr 1
    · funext i
      by_cases h1 : i = 1
      · subst h1
        simp [put]
      · by_cases h7 : i = 7
        · subst h7
          simp [put]
        · simp [put, beq_iff_eq, h1, h7]
    all_goals rfl
  -- After `n` iterations from RCX = k (1 ≤ k ≤ 8), the memory holds the
  -- first `n` zero quadwords, RCX = k - n and RDI has advanced by 8n.
  have loop : ∀ (n k : Nat) (s : Cpu), n ≤ k → k ≤ 8 →
      s.gpr 1 = BitVec.ofNat 64 k → s.gpr 0 = 0 → !s.rflags.getLsbD 10 →
      stosLoop s p n = put (put { s with mem := writeBlocks s.mem (s.gpr 7) 0 n } 1
        (BitVec.ofNat 64 (k - n))) 7 (s.gpr 7 + BitVec.ofNat 64 (8 * n)) := by
    intro n
    induction n with
    | zero =>
      intro k s _ _ hrcx _ _
      show s = put (put { s with mem := s.mem } 1 (BitVec.ofNat 64 (k - 0))) 7
        (s.gpr 7 + BitVec.ofNat 64 (8 * 0))
      have add0 : ∀ x : Addr, x + 0 = x := fun _ => by simp
      simp only [Nat.sub_zero, Nat.mul_zero,
        show BitVec.ofNat 64 0 = (0 : Addr) from rfl, add0]
      obtain ⟨rip, gpr, rflags, mem, fs_base, xsave_state, halted, fault⟩ := s
      dsimp only at hrcx
      unfold put
      congr 1
      · funext i
        by_cases h1 : i = 1
        · subst h1
          simp [hrcx]
        · by_cases h7 : i = 7
          · subst h7
            simp
          · simp [beq_iff_eq, h1, h7]
      all_goals rfl
    | succ n ih =>
      intro k s hnk hk8 hrcx hzero hfwd
      have hk : 0 < k := by omega
      have hstep := step s k hk hk8 hrcx hzero hfwd
      rw [show stosLoop s p (n + 1) = stosLoop (eval s p (.repstrop .rep .stos .q)) p n from rfl,
        hstep]
      have s1 : put (put { s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0) } 1
          (BitVec.ofNat 64 (k - 1))) 7 (s.gpr 7 + 8) =
          { s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0), gpr := fun i => if i == 1 then BitVec.ofNat 64 (k - 1) else if i == 7 then s.gpr 7 + 8 else s.gpr i } := by
        unfold put
        congr 1
        · funext i
          by_cases h1 : i = 1
          · subst h1
            simp
          · by_cases h7 : i = 7
            · subst h7
              simp [beq_iff_eq, h1]
            · simp [beq_iff_eq, h1, h7]
        all_goals rfl
      rw [s1]
      have hrcx'' : ({ s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0), gpr := fun i => if i == 1 then BitVec.ofNat 64 (k - 1) else if i == 7 then s.gpr 7 + 8 else s.gpr i }).gpr 1 =
          BitVec.ofNat 64 (k - 1) := by simp
      have hzero'' : ({ s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0), gpr := fun i => if i == 1 then BitVec.ofNat 64 (k - 1) else if i == 7 then s.gpr 7 + 8 else s.gpr i }).gpr 0 = 0 := by
        have h1 : (0 : Reg) ≠ 1 := by decide
        have h7 : (0 : Reg) ≠ 7 := by decide
        simp [beq_iff_eq, h1, h7, hzero]
      have hfwd'' : !(({ s with mem := write s.mem (s.gpr 7) 8 (s.gpr 0), gpr := fun i => if i == 1 then BitVec.ofNat 64 (k - 1) else if i == 7 then s.gpr 7 + 8 else s.gpr i }).rflags.getLsbD 10) = true := by
        show (!s.rflags.getLsbD 10) = true
        cases h : s.rflags.getLsbD 10 <;> simp_all
      rw [ih (k - 1) _ (by omega) (by omega) hrcx'' hzero'' hfwd'']
      -- The IH was applied to the explicit one-line structure; `dsimp only`
      -- reduces its projections back to `s`'s fields.
      dsimp only
      rw [show (if ((7 : Reg) == 1) = true then BitVec.ofNat 64 (k - 1)
          else if ((7 : Reg) == 7) = true then s.gpr 7 + 8 else s.gpr 7) = s.gpr 7 + 8 from by simp]
      have hkn : (k - 1) - n = k - (n + 1) := by omega
      have hmul : 8 * (n + 1) = 8 * n + 8 := by omega
      rw [hkn, hmul, hzero]
      have hri : s.gpr 7 + BitVec.ofNat 64 (8 * n + 8) =
          s.gpr 7 + 8 + BitVec.ofNat 64 (8 * n) := by
        have h8 : BitVec.toNat (8 : Addr) = 8 := rfl
        have hn : BitVec.toNat (BitVec.ofNat 64 (8 * n)) = 8 * n % 2 ^ 64 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, hn, h8]
        have h1 : 8 * n < 2 ^ 64 := by omega
        omega
      rw [hri]
      unfold put
      congr 1
      · funext i
        by_cases h1 : i = 1
        · subst h1
          simp
        · by_cases h7 : i = 7
          · subst h7
            simp
          · simp [beq_iff_eq, h1, h7]
  -- Shifting the origin by one quadword decreases the byte offset by 8.
  have shift8 : ∀ x a : Addr, 8 ≤ (x - a).toNat → (x - (a + 8)).toNat = (x - a).toNat - 8 := by
    intro x a h
    have hsub : x - (a + 8) = (x - a) - 8 := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rw [hsub, BitVec.toNat_sub, show BitVec.toNat (8 : Addr) = 8 from rfl]
    have h1 : (2 ^ 64 - 8) + (x - a).toNat = 2 ^ 64 + ((x - a).toNat - 8) := by omega
    have h2 : (x - a).toNat < 2 ^ 64 := by
      unfold BitVec.toNat
      simp
    rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have extract0 : ∀ (n k : Nat), (0 : BitVec (n * 8)).extractLsb' (k * 8) 8 = 0 := by
    intro n k
    simp [BitVec.extractLsb']
  have wb : ∀ (n : Nat) (m : Memory) (a : Addr), n ≤ 8 →
      writeBlocks m a 0 n = write m a (8 * n) 0 := by
    intro n
    induction n with
    | zero => intro m a _; rfl
    | succ n ih =>
      intro m a hn
      rw [show writeBlocks m a 0 (n + 1) = writeBlocks (write m a 8 0) (a + 8) 0 n from rfl,
        ih _ _ (by omega)]
      funext x
      -- If the byte offset is below 8, shifting the origin by 8 wraps.
      have wrap8 : (x - a).toNat < 8 → (x - (a + 8)).toNat = (x - a).toNat + 2 ^ 64 - 8 := by
        intro hlt
        have hsub : x - (a + 8) = (x - a) - 8 := by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
            BitVec.neg_add, BitVec.add_assoc, BitVec.sub_eq_add_neg]
        rw [hsub, BitVec.toNat_sub, show BitVec.toNat (8 : Addr) = 8 from rfl]
        have h2 : (2 ^ 64 - 8) + (x - a).toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h2]
        omega
      unfold write
      by_cases hge : (x - (a + 8)).toNat < 8 * n
      · rw [if_pos hge]
        have h8 : 8 ≤ (x - a).toNat := by
          rcases Nat.lt_or_ge (x - a).toNat 8 with hc | hge8
          · rw [wrap8 hc] at hge
            omega
          · exact hge8
        have hlt : (x - a).toNat < 8 * (n + 1) := by
          rw [shift8 x a h8] at hge
          omega
        rw [if_pos hlt]
        simp [BitVec.extractLsb']
      · rw [if_neg hge]
        by_cases h8 : (x - a).toNat < 8
        · rw [if_pos h8, if_pos (by omega : (x - a).toNat < 8 * (n + 1))]
          simp [BitVec.extractLsb']
        · rw [if_neg h8]
          have hlt : ¬((x - a).toNat < 8 * (n + 1)) := by
            intro hc
            have hsh := shift8 x a (by omega)
            omega
          rw [if_neg hlt]
  -- Apply the loop invariant at n = 8 from RCX = 8, and identify the local
  -- `.stosq` arm's 64-byte write with the eight quadword writes.
  have hloop := loop 8 8 s (by decide) (by decide) ready zero forward
  rw [wb 8 s.mem (s.gpr 7) (by decide)] at hloop
  simp only [show (8 : Nat) - 8 = 0 from rfl, show 8 * 8 = 64 from rfl,
    show BitVec.ofNat 64 0 = (0 : Addr) from rfl,
    show BitVec.ofNat 64 64 = (64 : Addr) from rfl] at hloop
  show execute s .stosq p = { stosLoop s p 8 with rip := p }
  rw [hloop]
  show (if s.gpr 1 == 8 && s.gpr 0 == 0 && !s.rflags.getLsbD 10 then
      put (put { { s with rip := p } with mem := write s.mem (s.gpr 7) 64 0 } 1 0) 7
        (s.gpr 7 + 64) else { s with fault := true }) =
    { put (put { s with mem := write s.mem (s.gpr 7) 64 0 } 1 0) 7 (s.gpr 7 + 64)
      with rip := p }
  rw [show (s.gpr 1 == 8) = true from by rw [ready]; rfl,
    show (s.gpr 0 == 0) = true from by rw [zero]; rfl,
    show (!s.rflags.getLsbD 10) = true from forward]
  simp only [Bool.true_and, ite_true]
  congr 1

-- The ninth upstream `repstrop` step sees RCX = 0 and only advances RIP,
-- so the local `.stosq` arm equals nine upstream steps from RCX = 8.
theorem stosq_nine_steps (s : Cpu) (p : Addr)
    (ready : s.gpr 1 = 8) (zero : s.gpr 0 = 0) (forward : !s.rflags.getLsbD 10) :
    execute s .stosq p = stosLoop s p 9 := by
  have ofNat_sub1 : ∀ k : Nat, 1 ≤ k → k ≤ 8 →
      ((BitVec.ofNat 64 k : Addr) - 1) = BitVec.ofNat 64 (k - 1) := by
    intro k hk1 hk8
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
    have h1 : 2 ^ 64 - 1 + k = (2 ^ 64) + (k - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_self, Nat.zero_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)
  -- One upstream `repstrop` step from RCX = k (1 ≤ k ≤ 8) decrements RCX
  -- and preserves RAX and the forward direction.
  have hstep : ∀ (t : Cpu) (k : Nat), 0 < k → k ≤ 8 →
      t.gpr 1 = BitVec.ofNat 64 k → t.gpr 0 = 0 → !t.rflags.getLsbD 10 →
      (eval t p (.repstrop .rep .stos .q)).gpr 1 = BitVec.ofNat 64 (k - 1) ∧
      (eval t p (.repstrop .rep .stos .q)).gpr 0 = 0 ∧
      !((eval t p (.repstrop .rep .stos .q)).rflags.getLsbD 10) = true := by
    intro t k hk hk8 hrcx hzero hfwd
    have f10 : t.rflags.getLsbD 10 = false := by
      cases h : t.rflags.getLsbD 10 <;> simp_all
    have rep : repApplies .rep .stos = true := rfl
    have term : ∀ b : Bool, RepPrefix.terminates .rep b = false := fun _ => rfl
    have hne : ((BitVec.ofNat 64 k : Addr) == 0) = false := by
      by_cases h0 : BitVec.ofNat 64 k = 0
      · exfalso
        have h1 := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          show BitVec.toNat (0 : BitVec 64) = 0 from rfl] at h1
        omega
      · cases h : (BitVec.ofNat 64 k == 0) with
        | true => exact absurd (beq_iff_eq.mp h) h0
        | false => rfl
    unfold eval stringIter Cpu.getReg Cpu.readMem Cpu.writeMem Cpu.setReg Cpu.setRip Cpu.flags
    simp only [hrcx, hzero, f10, hne, rep, term, Size.bytes, Cpu.regs, Reg.rcx, Reg.rdi, Reg.rax,
      reduceCtorEq, ite_true, ite_false, beq_self_eq_true, decide_true, decide_false,
      Bool.false_eq_true, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true,
      show ∀ x : Addr, x + 8#64 = x + 8 from fun _ => rfl,
      show ((1 : Addr) - 1) = 0 from rfl, ofNat_sub1 k hk hk8]
    refine ⟨?_, ?_, ?_⟩
    · simp [put]
    · simp [put, show ((0 : Reg) == 1) = false from by decide,
        show ((0 : Reg) == 7) = false from by decide, hzero]
    · show (!t.rflags.getLsbD 10) = true
      exact hfwd
  -- After `n` iterations from RCX = k, RCX = k - n, RAX is still zero and
  -- the direction is still forward.
  have htrack : ∀ n : Nat, ∀ (t : Cpu) (k : Nat), k ≤ 8 →
      t.gpr 1 = BitVec.ofNat 64 k → t.gpr 0 = 0 → !t.rflags.getLsbD 10 →
      n ≤ k →
      (stosLoop t p n).gpr 1 = BitVec.ofNat 64 (k - n) ∧
      (stosLoop t p n).gpr 0 = 0 ∧
      !((stosLoop t p n).rflags.getLsbD 10) = true := by
    intro n
    induction n with
    | zero =>
      intro t k _ hrcx hzero hfwd _
      refine ⟨?_, hzero, hfwd⟩
      show t.gpr 1 = BitVec.ofNat 64 (k - 0)
      rw [Nat.sub_zero]
      exact hrcx
    | succ n ih =>
      intro t k hk hrcx hzero hfwd hn
      have hk' : 0 < k := by omega
      have hs := hstep t k hk' hk hrcx hzero hfwd
      rw [show stosLoop t p (n + 1) = stosLoop (eval t p (.repstrop .rep .stos .q)) p n from rfl]
      obtain ⟨h1, h2, h3⟩ := ih _ _ (by omega) hs.1 hs.2.1 hs.2.2 (by omega)
      refine ⟨?_, h2, h3⟩
      rw [h1]; congr 1; omega
  -- Iterating `n + 1` times applies the step first or last: both are the
  -- same `n + 1` compositions of `eval`.
  have hsucc : ∀ (n : Nat) (t : Cpu),
      stosLoop t p (n + 1) = eval (stosLoop t p n) p (.repstrop .rep .stos .q) := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih =>
      intro t
      rw [show stosLoop t p (n + 2) = stosLoop (eval t p (.repstrop .rep .stos .q)) p (n + 1) from rfl,
        show stosLoop t p (n + 1) = stosLoop (eval t p (.repstrop .rep .stos .q)) p n from rfl]
      exact ih _
  have h8 := htrack 8 s 8 (by decide) ready zero forward (by decide)
  rw [show (8 : Nat) - 8 = 0 from rfl, show BitVec.ofNat 64 0 = (0 : Addr) from rfl] at h8
  have h9 : stosLoop s p 9 = { stosLoop s p 8 with rip := p } := by
    rw [hsucc 8 s]
    have hrep : repApplies .rep .stos = true := rfl
    unfold eval
    simp only [hrep, Cpu.regs, Reg.rcx, h8.1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false, Cpu.setRip]
  rw [h9]
  exact stosq_unroll s p ready zero forward

theorem step_agrees (s : Cpu) (b : Bytes) (n : Nat) (op : Op) (inst : Instr)
    (ready : s.halted = false ∧ s.fault = false) (decoded : decode b = (n,op))
    (sem : Agrees op inst s (s.rip + BitVec.ofNat 64 n)) :
    step s b = eval s (s.rip + BitVec.ofNat 64 n) inst := by
  rw [step,decoded,ready.1,ready.2]
  exact sem

theorem scalar (s : Cpu) (p v : Addr) (r t : Reg) (dst : Option Operand) :
    Agrees .nop (.nop dst) s p ∧
    Agrees (.mov r t) (.mov .q (.reg r) (.reg t)) s p ∧
    Agrees (.imm r v) (.mov .q (.reg r) (.imm v)) s p ∧
    Agrees (.push r) (.push .q (.reg r)) s p ∧
    Agrees (.pop r) (.pop .q (.reg r)) s p := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem rip (s : Cpu) (p d : Addr) (r : Reg) :
    Agrees (.rip 0x8b r d true) (.mov .q (.reg r) (.mem {disp := d, base := none, ripRel := true})) s p ∧
    Agrees (.rip 0x89 r d true) (.mov .q (.mem {disp := d, base := none, ripRel := true}) (.reg r)) s p ∧
    Agrees (.rip 0x8d r d true) (.lea .q r {disp := d, base := none, ripRel := true}) s p := by
  have mask (x : Addr) : x &&& ~~~(0 : Addr) = x := BitVec.and_allOnes
  refine ⟨rfl,?_,?_⟩ <;> unfold Agrees <;> simp only [execute,eval,Cpu.readOperand,Cpu.writeOperand,
    Cpu.readMem,Ea.addr,Ea.offset,Cpu.regs,ite_true,mask] <;> rfl

theorem transfer (s : Cpu) (p d : Addr) (valid : canonical (p+d)) :
    Agrees (.jump true false d) (.call (.rel d)) s p ∧
    Agrees (.jump false false d) (.jmp (.rel d)) s p := by
  simp only [Agrees,eval,Cpu.setRipChecked,valid,ite_true]
  exact ⟨rfl,rfl⟩

theorem indirect (s : Cpu) (p : Addr) (r : Reg) (valid : canonical (s.gpr r)) :
    Agrees (.indirectReg true r) (.call (.indirect (.reg r))) s p ∧
    Agrees (.indirectReg false r) (.jmp (.indirect (.reg r))) s p := by
  simp only [Agrees,eval,Cpu.readOperand,Cpu.setRipChecked,valid,ite_true]
  exact ⟨rfl,rfl⟩

theorem ret (s : Cpu) (p : Addr) (valid : canonical (read s.mem (s.gpr 4) 8)) :
    Agrees (.ret 0) .ret s p := by
  simp only [Agrees,eval,Cpu.readMem,Cpu.regs,Reg.rsp,valid,ite_true,execute,show s.gpr 4 + 8 + 0 = s.gpr 4 + 8 by simp]
  rfl

theorem codes (s : Cpu) (c : Cc) : condition s.rflags c.ctorIdx = c.eval s.flags := by
  cases c <;> simp [condition,Cc.ctorIdx,Cc.eval,Cpu.flags] <;>
    cases s.rflags[7] <;> cases s.rflags[11] <;> cases s.rflags[6] <;> cases s.rflags[0] <;> rfl

theorem jcc (s : Cpu) (p d : Addr) (c : Cc) (valid : canonical (p+d)) :
    Agrees (.jcc c.ctorIdx d) (.jcc c d) s p := by
  simp only [Agrees,execute,eval,codes,Cpu.setRipChecked,valid,ite_true]
  rfl
private theorem carry (a b : Addr) :
    decide ((a+b) < a) = decide (2^64 ≤ a.toNat+b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.lt_def,BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h,decide_eq_false (by omega),decide_eq_false (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [decide_eq_true (by omega),decide_eq_true (by omega)]

private theorem parity (v : Addr) :
    (List.range 8).foldl (fun p i => p != v.getLsbD i) true = Value.parity8 v := by
  simp [List.range_succ,Value.parity8]

theorem arithmetic (s : Cpu) (p imm : Addr) (r : Reg) (sub : Bool) :
    Agrees (.arith sub r imm) (.bin (if sub then .sub else .add) .q (.reg r) (.imm imm)) s p := by
  have sign (a b : Bool) : ((a != b) == false) = (a == b) := by cases a <;> cases b <;> rfl
  cases sub <;>
    simp only [Agrees,execute,eval,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setFlags,
      Cpu.flags,wellFormed2,
      Flags.add,Flags.sub,Flags.addCF,Flags.addOF,Flags.subCF,Flags.subOF,Flags.auxCarry,
      Flags.addResult,Flags.subResult,Flags.fromResult,Value.msb,Value.uval,Value.isZero,
      Value.trunc,Size.bits,X86_64.flags,
      ite_true,Bool.false_eq_true,ite_false,
      Bool.not_true,Bool.not_false,Bool.true_and,parity,carry,sign,show 64 - 1 = (63 : Nat) by rfl]
  all_goals
    simp only [Cpu.setReg, put,
      show ∀ (a b : Addr), decide (a < b) = decide (BitVec.toNat a < BitVec.toNat b) from fun _ _ => rfl,
      show ∀ (a b : Bool), ((a != b) == true) = (a != b) from fun a b => by cases a <;> cases b <;> rfl]
    rw [flagChain_arith s.rflags _ _ _ _ _ _]
    rfl

theorem ripTransfer (s : Cpu) (p d : Addr) (valid : canonical (read s.mem (p+d) 8)) :
    Agrees (.jump true true d) (.call (.indirect (.mem {disp := d, base := none, ripRel := true}))) s p ∧
    Agrees (.jump false true d) (.jmp (.indirect (.mem {disp := d, base := none, ripRel := true}))) s p := by
  simp only [Agrees,eval,Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Cpu.setRipChecked,valid,ite_true]
  exact ⟨rfl,rfl⟩

theorem stack_sub_step (s : Cpu) (b : Bytes) (ready : s.halted = false ∧ s.fault = false)
    (a : b 0 = 0x48) (c : b 1 = 0x83) (d : b 2 = 0xec) :
    step s b = eval s (s.rip+4) (.bin .sub .q (.reg 4) (.imm ((b 3).signExtend 64))) :=
  step_agrees _ _ _ _ _ ready (stack_sub_decode b a c d)
    (arithmetic s (s.rip+4) _ 4 true)

theorem indirect_step (s : Cpu) (b : Bytes) (ready : s.halted = false ∧ s.fault = false)
    (a : b 0 = 0xff) (c : b 1 = 0xd0) (valid : canonical (s.gpr 0)) :
    step s b = eval s (s.rip+2) (.call (.indirect (.reg 0))) := by
  have decoded : decode b = (2,.indirectReg true 0) := by simp [decode,a,c] <;> rfl
  exact step_agrees _ _ _ _ _ ready decoded (indirect s (s.rip+2) 0 valid).1


-- Translation either constructs a public instruction with its proof or fails.
-- The caller supplies neither the local decode nor a semantic equivalence.
def translate (s : Cpu) (p : Addr) (_n : Nat) :
    (op : Op) → Option {i : Instr // Agrees op i s p}
  | .nop => some ⟨.nop none,rfl⟩
  | .endbr => some ⟨.endbr64,endbr_agrees s p⟩
  | .cld => some ⟨.flagop .cld,cld_agrees s p⟩
  | .tls r => some ⟨.mov .q (.reg r) (.mem ⟨0, none, none, .s1, false, some .fs⟩),tls_agrees s p r⟩
  -- `.stosq` is an eight-step `repstrop` unroll, not a single `eval` step;
  -- it is covered by `stosq_unroll`, not by a single-step translation.
  | .stosq => none
  | .frame 0x89 r b d => some ⟨.mov .q (.mem {disp := d, base := some b}) (.reg r),
      by (have add0 : ∀ x : Addr, x + 0 = x := (fun x => by simp); simp only [Agrees, execute, eval, Cpu.readOperand, Cpu.writeOperand,
          Cpu.readMem, Cpu.writeMem, Ea.addr, Ea.offset, Cpu.regs, wellFormed2,
          Cpu.setRip, add0, reduceCtorEq, beq_self_eq_true, ite_true, ite_false, Bool.not_true, Bool.false_eq_true, put])⟩
  | .frame 0x8b r b d => some ⟨.mov .q (.reg r) (.mem {disp := d, base := some b}),
      by (have add0 : ∀ x : Addr, x + 0 = x := (fun x => by simp); simp only [Agrees, execute, eval, Cpu.readOperand, Cpu.writeOperand,
          Cpu.setReg, Cpu.readMem, Ea.addr, Ea.offset, Cpu.regs, wellFormed2,
          Cpu.setRip, add0, reduceCtorEq, beq_self_eq_true, ite_true, ite_false, Bool.not_true, Bool.false_eq_true, put])⟩
  | .frame 0x8d r b d => some ⟨.lea .q r {disp := d, base := some b},
      by (have add0 : ∀ x : Addr, x + 0 = x := (fun x => by simp); simp only [Agrees, execute, eval, Cpu.setReg, Ea.offset, Cpu.regs,
          Cpu.setRip, add0, reduceCtorEq, beq_self_eq_true, ite_true, ite_false, Bool.not_true, Bool.false_eq_true, put])⟩
  | .push r => some ⟨.push .q (.reg r),rfl⟩
  | .pop r => some ⟨.pop .q (.reg r),rfl⟩
  | .mov r t => some ⟨.mov .q (.reg r) (.reg t),rfl⟩
  | .imm r v => some ⟨.mov .q (.reg r) (.imm v),rfl⟩
  | .adjust d => some ⟨.lea .q 4 {disp := d, base := some 4},
      by (have add0 : ∀ x : Addr, x + 0 = x := (fun x => by simp); simp only [Agrees, execute, eval, Cpu.setReg, Ea.offset, Cpu.regs,
          Cpu.setRip, add0, reduceCtorEq, beq_self_eq_true, ite_true, ite_false, Bool.not_true, Bool.false_eq_true, put])⟩
  | .arith sub r v => some ⟨_,arithmetic s p v r sub⟩
  | .rip 0x8b r d true => some ⟨_,(rip s p d r).1⟩
  | .rip 0x89 r d true => some ⟨_,(rip s p d r).2.1⟩
  | .rip 0x8d r d true => some ⟨_,(rip s p d r).2.2⟩
  | .jump true false d => if h : canonical (p+d) then some ⟨_,(transfer s p d h).1⟩ else none
  | .jump false false d => if h : canonical (p+d) then some ⟨_,(transfer s p d h).2⟩ else none
  | .jump true true d =>
    if h : canonical (read s.mem (p+d) 8) then some ⟨_,(ripTransfer s p d h).1⟩ else none
  | .jump false true d =>
    if h : canonical (read s.mem (p+d) 8) then some ⟨_,(ripTransfer s p d h).2⟩ else none
  | .indirectReg true r => if h : canonical (s.gpr r) then some ⟨_,(indirect s p r h).1⟩ else none
  | .indirectReg false r => if h : canonical (s.gpr r) then some ⟨_,(indirect s p r h).2⟩ else none
  | .ret 0 => if h : canonical (read s.mem (s.gpr 4) 8) then some ⟨_,ret s p h⟩ else none
  | .jcc k d =>
    let codes : List Cc := [.o,.no,.b,.ae,.e,.ne,.be,.a,.s,.ns,.p,.np,.l,.ge,.le,.g]
    let c := codes[k]?.getD .o
    if eq : k = c.ctorIdx then
      if h : canonical (p+d) then some ⟨.jcc c d,by rw [eq]; exact jcc s p d c h⟩ else none
    else none
  | _ => none

private def applyRule (s : Cpu) (n : Nat) (op : Op) : Option Cpu :=
  let p := s.rip + BitVec.ofNat 64 n
  if s.halted || s.fault || n == 0 then none
  else (translate s p n op).map fun i => eval s p i.val

def publicStep (s : Cpu) (b : Bytes) : Option Cpu :=
  let (n,op) := decode b
  applyRule s n op

theorem public_step (s t : Cpu) (b : Bytes) (ok : publicStep s b = some t) :
    0 < (decode b).1 ∧ step s b = t := by
  unfold publicStep at ok
  cases dec : decode b with
  | mk n op =>
    rw [dec] at ok
    change applyRule s n op = some t at ok
    unfold applyRule at ok
    split at ok
    · contradiction
    rename_i h
    simp at h
    cases ht : translate s (s.rip + BitVec.ofNat 64 n) n op with
    | none => simp [ht] at ok
    | some i =>
      simp [ht] at ok
      subst t
      exact ⟨Nat.pos_of_ne_zero h.2,step_agrees _ _ _ _ _ h.1 dec i.property⟩

def run (s : Cpu) : Nat → Option Cpu
  | 0 => some s
  | n+1 => (publicStep s fun i => s.mem (s.rip + BitVec.ofNat 64 i)).bind fun t => run t n

theorem stream (n : Nat) (s t : Cpu) (ok : run s n = some t) : steps s n = t := by
  induction n generalizing s with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    obtain ⟨u,one,more⟩ := Option.bind_eq_some_iff.mp ok
    rw [steps,(public_step _ _ _ one).2]
    exact ih u more

-- Entry addresses are the ends of the five (fast path, three) instructions.
def entry (s : Cpu) (site : Addr) (fast : Bool) : Cpu :=
  let p := s.rip
  let t := eval s (p+4) .endbr64
  let u := if fast then t else
    eval (eval t (p+12) (.lea .q 4 {disp := -128, base := some 4})) (p+14) (.push .q (.reg 11))
  let v := eval u (p + (if fast then 14 else 24)) (.mov .q (.reg 11) (.imm site))
  eval v (p + (if fast then 20 else 30)) (.jmp (.indirect (.mem {disp := 0, base := none, ripRel := true})))

end Intel

namespace Arm
open PublicArm AArch64 BitVec

theorem step_agrees (s : State) (w : Word) (op : Op) (t : State)
    (ready : s.fault = false) (decoded : decode w = op)
    (sem : execute s op (target w s.pc) (s.pc+4) = t) : step s w = t := by
  rw [step,ready,decoded]
  exact sem

theorem nop (s : State) (d : Addr) :
    execute s .hint d (s.pc+4) = exec_hints ⟨0,0⟩ s := rfl

theorem ret (s : State) (r : R) (d p : Addr) (ordinary : r ≠ 31#5) :
    execute s (.indirect r.toNat) d p = exec_uncond_branch_reg ⟨2,31,0,r,0⟩ s := by
  simp [exec_uncond_branch_reg,read_gpr,ordinary,read_gpr_zr,execute,write_pc]

private theorem scaled (i : BitVec n) (k : Nat) (hn : 0 < n) :
    i.signExtend 64 <<< k = signExtend 64 (i ++ BitVec.zero k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_signExtend,BitVec.getLsbD_append,
    BitVec.msb_eq_getLsbD_last]
  by_cases small : j < k
  · simp [small, show j < n+k by omega]
  · have step : n+k-1-k = n-1 := by omega
    by_cases lo : j < n+k
    · simp [small,lo,hj,show j-k < 64 by omega,show j-k < n by omega]
    · simp [small,lo,hj,show j-k < 64 by omega,show ¬ j-k < n by omega,show ¬n+k-1 < k by omega,step]

theorem branch (s : State) (i : BitVec 26) (link : Bool) :
    execute s (.branch link) (s.pc + (i.signExtend 64 <<< 2)) (s.pc+4) =
    exec_uncond_branch_imm ⟨ofBool link,i⟩ s := by
  have off : i.signExtend 64 <<< 2 = signExtend 64 (i ++ 0#2) := scaled i 2 (by decide)
  rw [off]
  cases link <;> rfl

theorem address (s : State) (r : R) (hi : BitVec 19) (lo : BitVec 2) (page : Bool) :
    let v := (hi ++ lo).signExtend 64
    let d := if page then (s.pc &&& ~~~(4095 : Addr)) + (v <<< 12) else s.pc + v
    execute s (.address r.toNat) d (s.pc+4) = exec_pc_rel_addressing ⟨ofBool page,lo,hi,r⟩ s := by
  have off : (hi ++ lo).signExtend 64 <<< 12 =
      signExtend 64 (hi ++ lo ++ BitVec.zero 12) := scaled (hi ++ lo) 12 (by decide)
  have mask : s.pc &&& ~~~(4095 : Addr) = partInstall 0 12 0#12 s.pc := by
    simp [partInstall]
    <;> rfl
  cases page
  · rfl
  · dsimp only
    rw [mask,off]
    rfl

theorem moveWide (s : State) (r : R) (hw : BitVec 2) (v : BitVec 16) (keep : Bool) (d : Addr) :
    execute s (.moveWide keep r.toNat hw v) d (s.pc+4) =
    exec_move_wide_imm ⟨1,if keep then 3 else 2,hw,v,r⟩ s := by
  cases keep <;> rfl

theorem stack (s : State) (i : BitVec 12) (sub : Bool) (d : Addr) :
    let v := i.zeroExtend 64
    execute s (.adjust (if sub then -v else v)) d (s.pc+4) =
    exec_add_sub_imm ⟨1,ofBool sub,0,0,i,31,31⟩ s := by
  have add : s.sp + i.zeroExtend 64 = (AddWithCarry s.sp (0#52 ++ i) 0).1 := by
    simp [AddWithCarry,BitVec.setWidth_add,BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp; omega
  have minus : s.sp + -i.zeroExtend 64 = (AddWithCarry s.sp (~~~(0#52 ++ i)) 1).1 := by
    simp [AddWithCarry,BitVec.setWidth_add,BitVec.setWidth_eq,BitVec.add_assoc,BitVec.neg_eq_not_add]
    apply BitVec.eq_of_toNat_eq
    simp; omega
  cases sub
  · simp only [execute,Bool.false_eq_true,ite_false,add]
    rfl
  · simp only [execute,ite_true,minus]
    rfl

theorem single (s : State) (r : R) (d off : Addr) (load : Bool)
    (aligned : CheckSPAlignment s) :
    execute s (.single load true r.toNat off) d (s.pc+4) =
    write_pc (s.pc+4) (reg_imm_operation "" (ofBool load) false false false 64
      (some 64) 31 r off s (by decide)) := by
  rw [reg_imm_operation, ite_eq_right (fun h => h.2 aligned)]
  cases load <;> rfl

set_option maxHeartbeats 1800000 in
theorem condition_eq (s : State) (i : BitVec 19) (c : BitVec 4) :
    AArch64.cond s.nzcv c.toNat = Cond_branch_imm_inst.condition_holds ⟨i,0,c⟩ s := by
  have bit (n : Nat) : lsb s.nzcv n = BitVec.ofBool (s.nzcv.getLsbD n) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have : j = 0 := by omega
    subst j
    simp [lsb]
  have cases16 : ∀ c : BitVec 4, c = 0#4 ∨ c = 1#4 ∨ c = 2#4 ∨ c = 3#4 ∨ c = 4#4 ∨ c = 5#4 ∨ c = 6#4 ∨ c = 7#4 ∨ c = 8#4 ∨ c = 9#4 ∨ c = 10#4 ∨ c = 11#4 ∨ c = 12#4 ∨ c = 13#4 ∨ c = 14#4 ∨ c = 15#4 := by decide
  rcases cases16 c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [AArch64.cond,Cond_branch_imm_inst.condition_holds,read_flag,bit]
    simp [lsb]
    all_goals cases h0 : s.nzcv[28] <;> cases h1 : s.nzcv[29] <;> cases h2 : s.nzcv[30] <;> cases h3 : s.nzcv[31] <;> rfl

theorem bcond (s : State) (i : BitVec 19) (c : BitVec 4) :
    execute s (.cc c.toNat) (s.pc + (i.signExtend 64 <<< 2)) (s.pc+4) =
      exec_cond_branch_imm ⟨i,0,c⟩ s := by
  have off : i.signExtend 64 <<< 2 = signExtend 64 (i ++ 0#2) := scaled i 2 (by decide)
  simp only [execute,condition_eq s i c,off]
  rfl

private theorem read_pair (m : Memory) (p : Addr) :
    read m p 16 = read m (p+8) 8 ++ read m p 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append,read_lane _ _ _ _ hi]
  split
  · rw [read_lane _ _ _ _ (by omega)]
  · rw [read_lane _ _ _ _ (by omega),BitVec.add_assoc]
    have atByte : (8 : Addr) + BitVec.ofNat 64 ((i-8*8)/8) = BitVec.ofNat 64 (i/8) := by
      change BitVec.ofNat 64 8 + _ = _
      rw [← BitVec.ofNat_add,show 8 + (i-8*8)/8 = i/8 by omega]
    rw [atByte,show (i-8*8)%8 = i%8 by omega]

private theorem write_pair (m : Memory) (p a b : Addr) :
    write m p 16 (b ++ a) = write (write m p 8 a) (p+8) 8 b := by
  funext x
  have e : x - (p+8) = (x-p) - 8 := (BitVec.sub_sub _ _ _).symm
  have z : (x-(p+8)).toNat = ((2^64 - 8) + (x-p).toNat) % 2^64 := by
    rw [e,BitVec.toNat_sub]
    <;> rfl
  have bound := (x-p).isLt
  simp only [write]
  split
  · rename_i small
    split
    · rename_i upper
      rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
      congr 1
      omega
    · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact (ite_eq_left (by omega)).symm
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem pair (s : State) (r t : R) (d off : Addr) (load : Bool)
    (aligned : CheckSPAlignment s) :
    let pair : Reg_pair_cls := ⟨2,false,load,false,false,0,t,31,r⟩
    execute s (.pair load false r.toNat t.toNat off) d (s.pc+4) =
    write_pc (s.pc+4) (reg_pair_operation pair "" false 64 off s (by decide)) := by
  dsimp only
  rw [reg_pair_operation,ite_eq_right (fun h => h.2 aligned)]
  cases load
  · change _ = {s with pc := s.pc+4, mem := write s.mem (s.sp+off) 16 (reg s t.toNat ++ reg s r.toNat)}
    rw [write_pair]
    rfl
  · let v := read s.mem (s.sp+off) 16
    change _ = {put (put s r.toNat (v.extractLsb' 0 64)) t.toNat (v.extractLsb' 64 64)
      with pc := s.pc+4}
    unfold v
    rw [read_pair]
    have parts (a b : Addr) :
        (b ++ a).extractLsb' 0 64 = a ∧ (b ++ a).extractLsb' 64 64 = b := ⟨BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_left⟩
    rw [(parts _ _).1,(parts _ _).2]
    rfl

-- SP writeback is disjoint from the two GPR destinations. The public
-- rule accesses one concatenated pair before writing back SP.
theorem indexed_pair (s : State) (r t : R) (i : BitVec 7) (d : Addr)
    (load post : Bool) (aligned : CheckSPAlignment s) :
    let off := i.signExtend 64 <<< 3
    let inst : Reg_pair_cls := ⟨2,false,load,true,post,i,t,31,r⟩
    execute s (.indexed load r.toNat (some t.toNat) 31 (if post then 1 else 3) off) d (s.pc+4) =
      write_pc (s.pc+4) (reg_pair_operation inst "" false 64 off s (by decide)) := by
  dsimp only
  conv => rhs; rw [reg_pair_operation,ite_eq_right (fun h => h.2 aligned)]
  let off := i.signExtend 64 <<< 3
  let p := if post then s.sp else s.sp + off
  cases load
  · change _ = {s with pc := s.pc+4, sp := (if post then p + off else p), mem := write s.mem p 16 (reg s t.toNat ++ reg s r.toNat)}
    rw [write_pair]
    cases post <;> rfl
  · let v := read s.mem p 16
    change _ = {put (put s r.toNat (v.extractLsb' 0 64)) t.toNat (v.extractLsb' 64 64)
      with pc := s.pc+4, sp := if post then p + off else p}
    unfold v
    rw [read_pair,BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_left]
    cases post <;> rfl

theorem from_sp (s : State) (r : R) (i : BitVec 12) (d : Addr) (gpr : r ≠ 31) :
    execute s (.fromSP r.toNat (i.zeroExtend 64)) d (s.pc+4) =
      exec_add_sub_imm ⟨1,0,0,0,i,31,r⟩ s := by
  have add : s.sp + i.zeroExtend 64 = (AddWithCarry s.sp (0#52 ++ i) 0).1 := by
    simp [AddWithCarry,BitVec.setWidth_add,BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp; omega
  have ne : r ≠ 31#5 := gpr
  simp [execute,exec_add_sub_imm,ne,read_gpr,write_gpr_zr,write_pc,read_pc,add]

theorem mov (s : State) (r t : R) (d : Addr) :
    execute s (.mov r.toNat t.toNat) d (s.pc+4) =
      exec_logical_shifted_reg ⟨1,1,0,0,t,0,31,r⟩ s := by
  change _ = {put s r.toNat ((0 : Addr) ||| (reg s t.toNat <<< (0 : Nat))) with pc := s.pc+4}
  simp
  rfl

theorem branch_step (s : State) (w : Word) (ready : s.fault = false)
    (code : w &&& 0x7c000000 == 0x14000000) :
    step s w = exec_uncond_branch_imm ⟨ofBool (w.getLsbD 31),w.extractLsb' 0 26⟩ s := by
  have other : (w &&& 0x1f000000 == 0x10000000) = false := by
    have h := congrArg (fun v : Word => v &&& 0x1c000000) (beq_iff_eq.mp code)
    simp only [BitVec.and_assoc] at h
    apply Bool.eq_false_iff.mpr
    intro bad
    have q := congrArg (fun v : Word => v &&& 0x1c000000) (beq_iff_eq.mp bad)
    simp only [BitVec.and_assoc] at q
    have abs : (0x14000000 : Word) = 0x10000000 := h.symm.trans q
    exact (by decide : (0x14000000 : Word) ≠ 0x10000000) abs
  rw [step,ite_eq_right (by simp [ready])]
  simp only [decode,code,ite_true,target,other,Bool.false_eq_true,ite_false]
  exact branch s _ _

-- The public revision implements only RET. BR has a different branch type.
theorem upstream_br_unimplemented (s : State) (r : R) :
    (exec_uncond_branch_reg ⟨0,31,0,r,0⟩ s).fault = true := rfl

-- Arm ARM BR Xn, projected to PC, GPRs, flags and flat memory.
-- BranchTo(X[n], BranchType_INDIR) does not write a link register.
def branchIndirect (s : State) (r : R) : State :=
  write_pc (read_gpr_zr 64 r s) s

theorem br_agrees (s : State) (r : R) (ready : s.fault = false) :
    step s (0xd61f0000 ||| (r.zeroExtend 32 <<< 5)) = branchIndirect s r := by
  have dec : ∀ n : R, decode (0xd61f0000 ||| (n.zeroExtend 32 <<< 5)) =
      .indirect n.toNat := by decide +kernel
  rw [step, ite_eq_right (by simp [ready]), dec]
  simp [execute, branchIndirect, write_pc, read_gpr_zr]

-- Read each field from the word. An unsupported form has no public execution.
private def check (s : State) (w : Word) (ready : s.fault = false)
    (op : Op) (dest : Addr) {t : State}
    (proof : execute s op dest (s.pc+4) = t) : Option {u : State // step s w = u} :=
  if h : decode w = op ∧ target w s.pc = dest then
    some ⟨t,step_agrees s w op t ready h.1 (h.2.symm ▸ proof)⟩
  else none

def publicStep (s : State) (w : Word) : Option {t : State // step s w = t} :=
  if ready : s.fault = false then
    let r := w.extractLsb' 0 5
    let rn := w.extractLsb' 5 5
    let hi := w.extractLsb' 5 19
    let lo := w.extractLsb' 29 2
    let p := target w s.pc
    let load := w.getLsbD 22
    let imm := w.extractLsb' 10 12
    let sub := w.getLsbD 30
    if b : w &&& 0x7c000000 == 0x14000000 then
      some ⟨_,branch_step s w ready b⟩
    else if br : w = 0xd61f0000 ||| (rn.zeroExtend 32 <<< 5) then
      some ⟨branchIndirect s rn, by exact (congrArg (step s) br).trans (br_agrees s rn ready)⟩
    else if w &&& 0xfffffc1f == 0xd65f0000 then
      if h : rn ≠ 31 then check s w ready _ _ (ret s rn p (s.pc+4) h) else none
    else if w == 0xd503201f then check s w ready _ _ (nop s p)
    else if w &&& 0xff000010 == 0x54000000 then
      check s w ready _ _ (bcond s hi (w.extractLsb' 0 4))
    else if w &&& 0x1f000000 == 0x10000000 then
      check s w ready _ _ (address s r hi lo (w.getLsbD 31))
    else if w &&& 0xdf800000 == 0xd2800000 then
      check s w ready _ _ (moveWide s r (w.extractLsb' 21 2) (w.extractLsb' 5 16) (w.getLsbD 29) p)
    else if w &&& 0xffe0ffe0 == 0xaa0003e0 then
      check s w ready _ _ (mov s r (w.extractLsb' 16 5) p)
    else if w &&& 0xbfc003ff == 0x910003ff then
      check s w ready _ _ (stack s imm sub p)
    else if w &&& 0xffc003e0 == 0x910003e0 then
      if gpr : r ≠ 31 then check s w ready _ _ (from_sp s r imm p gpr) else none
    else if h : CheckSPAlignment s then
      if w &&& 0xff8003e0 == 0xf90003e0 then
        check s w ready _ _ (single s r p (imm.zeroExtend 64 <<< 3) load h)
      else if w &&& 0xff8003e0 == 0xa90003e0 && (!load || r != w.extractLsb' 10 5) then
        check s w ready _ _ (pair s r (w.extractLsb' 10 5) p
          ((w.extractLsb' 15 7).signExtend 64 <<< 3) load h)
      else if w &&& 0xfe8003e0 == 0xa88003e0 && (!load || r != w.extractLsb' 10 5) then
        check s w ready _ _ (indexed_pair s r (w.extractLsb' 10 5) (w.extractLsb' 15 7)
          p load (!w.getLsbD 24) h)
      else none
    else none
  else none

def run (s : State) : Nat → Option State
  | 0 => some s
  | n+1 => (publicStep s (read s.mem s.pc 4)).bind fun t => run t.val n

theorem frame_steps (s : State) (ready : s.fault = false) (aligned : CheckSPAlignment s) :
    (publicStep s 0xa9bf7bfd).isSome ∧ (publicStep s 0x910003fd).isSome ∧
    (publicStep s 0xa8c17bfd).isSome ∧ (publicStep s 0xd65f03c0).isSome := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp +decide [publicStep,ready,check]
  all_goals rw [dite_eq_left aligned]; rfl

theorem run_cons (s : State) (w : Word) (n : Nat) (fetch : read s.mem s.pc 4 = w)
    (ok : (publicStep s w).isSome) :
    run s (n+1) = run (step s w) n := by
  obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp ok
  rw [run,fetch,h]
  exact congrArg (fun u => run u n) t.property.symm

theorem stream (n : Nat) (s t : State) (ok : run s n = some t) : steps s n = t := by
  induction n generalizing s with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    obtain ⟨u,_,more⟩ := Option.bind_eq_some_iff.mp ok
    rw [steps,u.property]
    exact ih u.val more

end Arm
end PublicIsa
