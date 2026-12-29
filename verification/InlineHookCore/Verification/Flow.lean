-- A conservative intraprocedural semantics for Charon's unstructured MIR.
-- Every branch and unwind edge is possible. Operations include the original
-- operands, in evaluation order, so traces can be refined by value semantics.
namespace Flow

structure Block where
  event : String
  next : List Nat
  operations : String

def closed (code : List Block) : Bool :=
  !code.isEmpty && code.all fun b => b.next.all (· < code.length)

structure Body where
  code : List Block
  valid : closed code = true

inductive Walk (f : Body) : Nat → List Block → Nat → Prop where
  | nil (i) : Walk f i [] i
  | step {i j k b trace} : f.code[i]? = some b → j ∈ b.next →
      Walk f j trace k → Walk f i (b :: trace) k

theorem in_bounds (f : Body) {i trace k} (path : Walk f i trace k)
    (start : i < f.code.length) : k < f.code.length := by
  induction path with
  | nil => exact start
  | step atBlock edge _ ih =>
    have valid := f.valid
    simp only [closed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
    exact ih (valid.2 _ (List.mem_of_getElem? atBlock) _ edge)

-- Include the endpoint: terminal blocks have no outgoing step in Walk.
def OnlyEvents (f : Body) (allowed : List String) : Prop :=
  ∀ trace pc, Walk f 0 trace pc →
    (∀ b ∈ trace, b.event ∈ allowed) ∧ ∀ b, f.code[pc]? = some b → b.event ∈ allowed

theorem only_events {f : Body} {allowed : List String}
    (cert : f.code.all (fun b => allowed.contains b.event) = true) :
    OnlyEvents f allowed := by
  simp only [List.all_eq_true, List.contains_iff_mem] at cert
  intro trace pc path
  refine ⟨?_, fun b h => cert b (List.mem_of_getElem? h)⟩
  generalize 0 = start at path
  induction path with
  | nil => simp
  | step block _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨cert _ (List.mem_of_getElem? block), ih⟩

def Excludes (f : Body) (event : String) : Prop :=
  ∀ trace pc, Walk f 0 trace pc →
    (∀ b ∈ trace, b.event ≠ event) ∧ (f.code[pc]?).map Block.event ≠ some event

theorem OnlyEvents.excludes {f : Body} {allowed : List String} {event : String}
    (h : OnlyEvents f allowed) (absent : event ∉ allowed) : Excludes f event := by
  intro trace pc path
  obtain ⟨steps, last⟩ := h trace pc path
  refine ⟨fun b hb eq => absent (eq ▸ steps b hb), ?_⟩
  cases he : f.code[pc]? with
  | none => simp
  | some b => exact fun eq => absent (Option.some.inj eq ▸ last b he)

-- A cut is closed under every successor up to the first required event.
def cut (f : Body) (required : String) (forbidden : Nat) (region : List Nat) : Bool :=
  region.contains 0 && region.all fun i =>
    match f.code[i]? with
    | none => false
    | some b => i != forbidden &&
        (b.event == required || b.next.all region.contains)

theorem precedes (f : Body) (required : String) (forbidden : Nat) (region : List Nat)
    (certificate : cut f required forbidden region = true)
    {trace} (path : Walk f 0 trace forbidden) : ∃ a ∈ trace, a.event = required := by
  simp only [cut, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at certificate
  suffices ∀ i, Walk f i trace forbidden → i ∈ region → ∃ a ∈ trace, a.event = required from
    this 0 path certificate.1
  clear path
  intro i walk
  generalize eq : forbidden = k at walk
  induction walk with
  | nil i =>
    intro mem
    have h := certificate.2 i mem
    subst i
    cases hx : f.code[forbidden]? <;> simp [hx] at h
  | @step i j k a t block edge _ ih =>
    intro mem
    by_cases found : a.event = required
    · exact ⟨a, by simp, found⟩
    have h := certificate.2 i mem
    simp [block, found] at h
    obtain ⟨x,hx,eq⟩ := ih eq (h.2 _ edge)
    exact ⟨x, List.mem_cons_of_mem _ hx, eq⟩

def Requires (f : Body) (pc : Nat) (event prerequisite : String) : Prop :=
  (f.code[pc]?).map Block.event = some event ∧
  ∀ trace, Walk f 0 trace pc → ∃ a ∈ trace, a.event = prerequisite

-- Track whether a bracketed resource/guard is actively held after executing `trace`.
-- Entering `acquire` marks the guard held; executing `release` clears it.
-- Indexed trace walk recording the exact block index alongside each block.
inductive WalkAt (f : Body) : Nat → List (Nat × Block) → Nat → Prop where
  | nil (i) : WalkAt f i [] i
  | step {i j k b trace} : f.code[i]? = some b → j ∈ b.next →
      WalkAt f j trace k → WalkAt f i ((i, b) :: trace) k

-- Track whether a bracketed resource/guard acquired at `acquirePc` is actively held
-- (acquired at `acquirePc` and not subsequently released by any block emitting `release`).
def heldAfterAt (acquirePc : Nat) (release : String) : Bool → List (Nat × Block) → Bool
  | held, [] => held
  | held, (pc, b) :: rest =>
      let next := if pc == acquirePc then true
                  else if b.event == release then false
                  else held
      heldAfterAt acquirePc release next rest

-- Two-state abstract-interpretation certificate proving that every walk from entry 0
-- to `target` arrives with `held = true` (acquired at `acquirePc` and not yet released).
def guardCut (f : Body) (acquirePc : Nat) (release : String) (target : Nat)
    (unheld held : List Nat) : Bool :=
  unheld.contains 0 &&
  !unheld.contains target &&
  unheld.all (fun i =>
    match f.code[i]? with
    | none => false
    | some b =>
        if i == acquirePc then b.next.all held.contains
        else b.next.all unheld.contains) &&
  held.all (fun i =>
    match f.code[i]? with
    | none => false
    | some b =>
        if i == acquirePc then b.next.all held.contains
        else if b.event == release then b.next.all unheld.contains
        else b.next.all held.contains)

theorem guarded_by (f : Body) (acquirePc : Nat) (release : String) (target : Nat)
    (unheld held : List Nat)
    (cert : guardCut f acquirePc release target unheld held = true)
    {trace} (path : WalkAt f 0 trace target) :
    heldAfterAt acquirePc release false trace = true := by
  simp only [guardCut, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at cert
  obtain ⟨⟨⟨h0, hNotTarget⟩, hUnheld⟩, hHeld⟩ := cert
  have hInv : ∀ i h trace, WalkAt f i trace target →
      (if h then i ∈ held else i ∈ unheld) →
      heldAfterAt acquirePc release h trace = true := by
    intro i h trace walk
    generalize eq : target = k at walk
    induction walk generalizing h with
    | nil i =>
      intro mem
      subst eq
      cases h
      · simp at mem
        have hc : unheld.contains target = true := List.contains_iff_mem.mpr mem
        rw [hc] at hNotTarget
        cases hNotTarget
      · rfl
    | @step i j k b rest atBlock edge _ ih =>
      intro mem
      cases h with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at mem
        have hb := hUnheld i mem
        simp only [atBlock] at hb
        simp only [heldAfterAt]
        split
        · rename_i hAcq
          simp only [hAcq, ↓reduceIte, List.all_eq_true, List.contains_iff_mem] at hb
          exact ih true eq (by simpa using hb j edge)
        · rename_i hNotAcq
          simp only [hNotAcq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
            List.contains_iff_mem] at hb
          split
          · exact ih false eq (by simpa using hb j edge)
          · exact ih false eq (by simpa using hb j edge)
      | true =>
        simp only [↓reduceIte] at mem
        have hb := hHeld i mem
        simp only [atBlock] at hb
        simp only [heldAfterAt]
        split
        · rename_i hAcq
          simp only [hAcq, ↓reduceIte, List.all_eq_true, List.contains_iff_mem] at hb
          exact ih true eq (by simpa using hb j edge)
        · rename_i hNotAcq
          simp only [hNotAcq, Bool.false_eq_true, ↓reduceIte] at hb
          split
          · rename_i hRel
            simp only [hRel, ↓reduceIte, List.all_eq_true, List.contains_iff_mem] at hb
            exact ih false eq (by simpa using hb j edge)
          · rename_i hNotRel
            simp only [hNotRel, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
              List.contains_iff_mem] at hb
            exact ih true eq (by simpa using hb j edge)
  exact hInv 0 false trace path (by simpa using h0)

def Guarded (f : Body) (pc : Nat) (event : String) (acquirePc : Nat)
    (acquireEvent release : String) : Prop :=
  (f.code[pc]?).map Block.event = some event ∧
  (f.code[acquirePc]?).map Block.event = some acquireEvent ∧
  ∀ trace, WalkAt f 0 trace pc → heldAfterAt acquirePc release false trace = true

-- Post-dominance cut: every walk from `startPc` to any block emitting `stopEvent`
-- (e.g. `"Return"` or `"UnwindResume"`) must pass through a block emitting `release`.
def releaseCut (f : Body) (startPc : Nat) (release stopEvent : String)
    (region : List Nat) : Bool :=
  region.contains startPc && region.all fun i =>
    match f.code[i]? with
    | none => false
    | some b => b.event != stopEvent && (b.event == release || b.next.all region.contains)

theorem must_reach_before (f : Body) (startPc : Nat) (release stopEvent : String)
    (region : List Nat)
    (cert : releaseCut f startPc release stopEvent region = true)
    {trace endPc} (path : Walk f startPc trace endPc)
    (atStop : (f.code[endPc]?).map Block.event = some stopEvent) :
    ∃ a ∈ trace, a.event = release := by
  simp only [releaseCut, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at cert
  suffices ∀ i, Walk f i trace endPc → i ∈ region → ∃ a ∈ trace, a.event = release from
    this startPc path cert.1
  clear path
  intro i walk
  induction walk with
  | nil i =>
    intro mem
    have h := cert.2 i mem
    cases hx : f.code[i]? with
    | none => simp [hx] at h
    | some b =>
      simp [hx] at atStop h
      simp [atStop] at h
  | @step i j k b rest atBlock edge _ ih =>
    intro mem
    by_cases found : b.event = release
    · exact ⟨b, by simp, found⟩
    have h := cert.2 i mem
    simp [atBlock, found] at h
    obtain ⟨x, hx, eq⟩ := ih atStop (h.2 j edge)
    exact ⟨x, List.mem_cons_of_mem _ hx, eq⟩

def MustReachBefore (f : Body) (startPc : Nat) (release stopEvent : String) : Prop :=
  ∀ trace endPc, Walk f startPc trace endPc →
    (f.code[endPc]?).map Block.event = some stopEvent →
    ∃ a ∈ trace, a.event = release

end Flow
