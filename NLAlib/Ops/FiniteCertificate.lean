/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedLaunch
public import NLAlib.Ops.BoundedReplay
public import NLAlib.Ops.RoutineProblem

/-!
# Finite execution of certified algorithms

Check the sizes of a routine once for every input with the same slot lengths. In particular,
width selection needs no scalar values, sampled tape or numerical execution. A certificate
retains its total abstract claim and supplies a successful finite execution whenever its
size, primitive contracts and budgets fit the selected machine.

## Main results

* `NLAlib.Ops.Inputs.indexWidth?_eq_some_iff` characterizes the least admitted index width.
* `NLAlib.Ops.Algorithm.finiteOutcome` returns the numerical and resource guarantees on
  the same checked run, together with index and address safety at every reached statement.
* `NLAlib.Ops.Inputs.executionGuarantees` specializes both models to routine inputs.
-/

@[expose] public section

namespace NLAlib.Ops

variable {K Op Tst : Type} {r b : ℕ}

namespace Inputs

/-- Admission at fixed dimensions, independent of numerical inputs and the contents of the
tape. Slot lengths determine the shape and resident payload. The tape starts at zero. -/
def checkSize (D : Inputs K r b) (p : Program Op Tst r b) (R : ResourceModel Op Tst)
    (E : OperandExtents Op Tst) (sub : IndexSubtraction) (L : KernelLimits) (d : Fin r → ℕ) :
    Except KernelFault Unit := do
  unless p.wellTyped R D.formats do throw .layout
  unless 0 < L.indexValues do throw .index
  p.checkDimensions R E sub L d (List.ofFn fun i => (D.slot d i).len) (D.bytes d)

/-- Least unsigned register width up to `maxBits` admitted for these dimensions and the given
payload and instruction budgets. The search is bounded even for an invalid layout. -/
def indexWidth? (D : Inputs K r b) (p : Program Op Tst r b) (R : ResourceModel Op Tst)
    (E : OperandExtents Op Tst) (sub : IndexSubtraction) (d : Fin r → ℕ)
    (maxBits bytes instructions : ℕ) : Option ℕ :=
  (List.range (maxBits + 1)).find? fun w =>
    (D.checkSize p R E sub ⟨2 ^ w, bytes, instructions⟩ d).isOk

/-- An inferred width admits the sizes, fits the search cap, and every smaller width fails
the same dimensional checks at the same budgets. -/
theorem indexWidth?_eq_some_iff (D : Inputs K r b) (p : Program Op Tst r b)
    (R : ResourceModel Op Tst) (E : OperandExtents Op Tst) (sub : IndexSubtraction)
    (d : Fin r → ℕ) (cap bytes gas w : ℕ) :
    D.indexWidth? p R E sub d cap bytes gas = some w ↔
      D.checkSize p R E sub ⟨2 ^ w, bytes, gas⟩ d = .ok () ∧ w ≤ cap ∧
        ∀ j < w, D.checkSize p R E sub ⟨2 ^ j, bytes, gas⟩ d ≠ .ok () := by
  have eq (a : Except KernelFault Unit) : a.isOk = true ↔ a = .ok () := by
    cases a <;> simp [Except.isOk, Except.toBool]
  have ne (a : Except KernelFault Unit) : a.isOk = false ↔ a ≠ .ok () := by
    cases a <;> simp [Except.isOk, Except.toBool]
  simp [indexWidth?, List.find?_range_eq_some, eq, ne]

/-- Checking the initial memory is exactly the size check plus the backend's word-domain
test. Size admission can be reused for every scalar input of this shape. -/
theorem checkBounds_iff_checkSize (D : Inputs K r b) (p : Program Op Tst r b)
    (R : ResourceModel Op Tst) (F : KernelMachine Op Tst K) (L : KernelLimits)
    (d : Fin r → ℕ) (x : D.In d) :
    p.checkBounds F R D.formats L d (D.memory d x) = .ok () ↔
      D.checkSize p R (.ofFns F.operation F.testLens) F.subtraction L d = .ok () ∧
      (D.memory d x).store.all (·.all fun cell => cell.all F.wordFits) = true := by
  have hsh : (D.memory d x).store.shape = List.ofFn (fun i => (D.slot d i).len) := by
    simp [memory, Store.shape, List.map_ofFn, Function.comp_def]
  have hb : p.residentBytes D.formats (D.memory d x) = D.bytes d := by
    simp [Program.residentBytes, bytes, memory, Store.len]
  have len : (D.memory d x).store.length = b := List.length_ofFn
  have pos : (D.memory d x).pos = 0 := rfl
  by_cases ht : p.wellTyped R D.formats = true <;> by_cases hi : 0 < L.indexValues <;>
    by_cases hv : (D.memory d x).store.all (·.all fun cell => cell.all F.wordFits) = true <;>
    simp [Program.checkBounds, checkSize, ht, hi, hv, len, pos, hb, hsh, bind, Except.bind, throw]

end Inputs

/-- The checked result meets the declared numerical and resource claims. Every reachable
source access and index intermediate is safe under the selected subtraction and width. -/
structure Specification.FiniteOutcome {P : Problem K r b} (S : Specification Op Tst P)
    (p : Program Op Tst r b) (F : KernelMachine Op Tst K) (R : ResourceModel Op Tst)
    (L : KernelLimits) (τ : Tape K) (d : Fin r → ℕ) (x : P.Input d)
    (out : Tools.CSt (Op ⊕ Bookkeeping) Tst K) : Prop where
  /-- Successful checked execution, with this exact memory and log. -/
  execution : p.execBounded F R P.formats L τ d (P.initial d x) = .ok out
  /-- Safety includes source expressions, operands, read/write intervals and tape windows. -/
  access : ∀ point,
    Relation.ReflTransGen (Reference.Enters F.operation (F.interp L.indexValues) R τ)
      (.stmt p.body (Program.environment (b := b) d) (P.initial d x)) point →
      point.Safe (.ofFns F.operation F.testLens) L.indexValues F.subtraction
  /-- All five bounds of the abstract resource specification, on the checked result. -/
  resources : out.peak ≤ S.scratch d ∧ out.toSt.cost ≤ S.budget d ∧
    R.work out.toSt.cost ≤ S.work d ∧ R.span out.toSt.cost ≤ S.span d ∧
    P.initialBytes d x + out.peak ≤ S.memory d
  /-- The original numerical postcondition holds on this result. -/
  good : S.good d x τ out.toSt.cost out.mem

/-- The actual resident and peak payload fits the byte budget. Every entry of the checked
source log, including index arithmetic and control, counts against the instruction budget. -/
theorem Specification.FiniteOutcome.machineBounds {P : Problem K r b}
    {S : Specification Op Tst P} {p F R L τ d x out} (h : S.FiniteOutcome p F R L τ d x out) :
    P.initialBytes d x + out.peak ≤ L.payloadBytes ∧ out.log.length ≤ L.instructions := by
  have bounds := (Program.execution_of_execBounded h.execution).2
  simpa [Program.residentBytes, Problem.initialBytes, Problem.initial, Store.len] using bounds

/-- A concrete backend for a finite certificate. Supply the contracts of the checked
primitives directly, or use the source contracts with legal words and a bound on the last
tape cursor and each sampled stream. Admission handles the range of index-query results. -/
inductive AccessModel.FinitePrimitives {P : Problem K r b} (M : AccessModel Op Tst P)
    (S : Specification Op Tst P) (F : KernelMachine Op Tst K) (L : KernelLimits)
    (d : Fin r → ℕ) (x : P.Input d) (τ : Tape K) : Prop where
  /-- The checked interpreter itself realizes the primitive contracts. -/
  | checked (contracts : M.contracts d x (F.interp L.indexValues))
  /-- The abstract interpreter realizes the contracts. A sampled program can use its
  certificate's postcondition to bound the tape cursor. -/
  | ofAbstract (contracts : M.contracts d x F.abstractInterp) (words : ∀ v, F.wordFits v = true)
      (windows : ∀ c m, S.good d x τ c m → ∀ o ds, (F.operation o).win ds = 0 ∨
        (F.operation o).stream < L.indexValues ∧ m.pos < L.indexValues)

/-- Deterministic legal-word machines need only their original arithmetic contracts.
The finite executor still checks each actual data-dependent index under its source bound. -/
theorem AccessModel.FinitePrimitives.of_noSamples {P : Problem K r b} {M : AccessModel Op Tst P}
    {S : Specification Op Tst P} {F : KernelMachine Op Tst K} {L d x τ}
    (hI : M.contracts d x F.abstractInterp) (words : ∀ v, F.wordFits v = true)
    (hs : ∀ o ds, (F.operation o).win ds = 0) : M.FinitePrimitives S F L d x τ :=
  .ofAbstract hI words (fun _ _ _ o ds => Or.inl (hs o ds))

/-- A total algorithm yields a finite execution once the concrete primitive contracts,
admission and published budget bounds hold. Its success is part of the conclusion. -/
theorem Algorithm.finiteOutcome {P : Problem K r b} {M : AccessModel Op Tst P}
    {S : Specification Op Tst P} (A : Algorithm M S) (F : KernelMachine Op Tst K)
    (L : KernelLimits) (d : Fin r → ℕ) (hd : P.valid d) (x : P.Input d) (τ : Tape K)
    (hI : M.FinitePrimitives S F L d x τ)
    (ha : A.program.checkBounds F M.resources P.formats L d (P.initial d x) = .ok ())
    (hm : S.memory d ≤ L.payloadBytes)
    (hw : Count.lift (A := ℕ) (fun _ _ => 1) (S.budget d) ≤ L.instructions) :
    ∃ out, S.FiniteOutcome A.program F M.resources L τ d x out := by
  have accepted : S.Accepts A.program (F.interp L.indexValues) M.resources τ d x
      (S.good d x τ) := by
    cases hI with
    | checked h => exact A.correct d hd x _ h τ
    | ofAbstract h words hwindows =>
      obtain ⟨st, run, hp, hc, hwork, hspan, hmem, good⟩ := A.correct d hd x _ h τ
      refine ⟨st, F.execution_of_admission run (Program.accessSafe_of_checkBounds ha) ?_,
        hp, hc, hwork, hspan, hmem, good⟩
      intro o ds xs ys m m' hcall hpos
      apply F.call_of_window words hcall
      rcases hwindows _ _ good o ds with hs | ⟨hs, he⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hs, hpos.trans_lt he⟩
  obtain ⟨st, hr, hp, hc, hwork, hspan, hmem, hgood⟩ := accepted
  have hb : A.program.residentBytes P.formats (P.initial d x) = P.initialBytes d x := by
    simp [Program.residentBytes, Problem.initialBytes, Problem.initial, Store.len]
  obtain ⟨out, he, rfl⟩ := Program.exists_execBounded_of_execution hr ha
    (hb ▸ hmem.trans hm) (((Count.lift_mono (A := ℕ) (fun _ _ => 1)) hc).trans hw)
  exact ⟨out, he, (Program.accessSafe_of_execBounded he).2, ⟨hp, hc, hwork, hspan, hmem⟩, hgood⟩

/-- A readable numerical statement about one input, for every permitted backend. The
mathematical predicate is applied to the entire checked state, including its decoded output,
tape cursor and resource counts. -/
structure Algorithm.ExecutionResult {P : Problem K r b} {M : AccessModel Op Tst P}
    {S : Specification Op Tst P} (A : Algorithm M S) (d : Fin r → ℕ) (x : P.Input d)
    (Q : Tape K → Reference.State Op Tst K → Prop) : Prop where
  /-- The numerical statement on each original interpretation. -/
  reference : ∀ I, M.contracts d x I → ∀ τ, ∃ st,
    Reference.Execution A.program I M.resources P.formats τ d (P.initial d x) st ∧ Q τ st
  /-- The same numerical statement on the successful checked launch and its actual costs. -/
  finite : ∀ (F : KernelMachine Op Tst K) (L : KernelLimits) (τ : Tape K),
    M.FinitePrimitives S F L d x τ →
    A.program.checkBounds F M.resources P.formats L d (P.initial d x) = .ok () →
    S.memory d ≤ L.payloadBytes → Count.lift (A := ℕ) (fun _ _ => 1) (S.budget d) ≤ L.instructions →
    ∃ out, S.FiniteOutcome A.program F M.resources L τ d x out ∧ Q τ out.toSt

/-- Establish a numerical statement once on reference states and use determinism to identify
the full state returned by the bounded executor on the same input and tape. -/
theorem Algorithm.executionResult {P : Problem K r b} {M : AccessModel Op Tst P}
    {S : Specification Op Tst P} (A : Algorithm M S) {d : Fin r → ℕ} (hd : P.valid d)
    (x : P.Input d) (Q : Tape K → Reference.State Op Tst K → Prop)
    (readable : ∀ I, M.contracts d x I → ∀ τ, ∃ st,
      Reference.Execution A.program I M.resources P.formats τ d (P.initial d x) st ∧ Q τ st) :
    A.ExecutionResult d x Q where
  reference := readable
  finite F L τ hI ha hm hw := by
    obtain ⟨out, ho⟩ := A.finiteOutcome F L d hd x τ hI ha hm hw
    refine ⟨out, ho, ?_⟩
    have real := (Program.execution_of_execBounded ho.execution).1
    have identify (I : Interp Op Tst K) (hc : M.contracts d x I)
        (he : Reference.Execution A.program I M.resources P.formats τ d (P.initial d x) out.toSt) :
        Q τ out.toSt := by
      obtain ⟨st, hs, hq⟩ := readable I hc τ
      obtain rfl := Option.some.inj (((Reference.execution_iff_exec ..).mp hs).symm.trans
        ((Reference.execution_iff_exec ..).mp he))
      exact hq
    cases hI with
    | checked h => exact identify _ h real
    | ofAbstract h _ _ => exact identify _ h (F.execution_of_interp real)

namespace Inputs

/-- Total execution on the abstract model and checked execution at admitted finite sizes. -/
structure ExecutionGuarantees (D : Inputs K r b) {M : AccessModel Op Tst D.problem}
    {S : Specification Op Tst D.problem} (A : Algorithm M S) : Prop where
  /-- All originally admitted inputs, interpretations and tapes. -/
  reference : D.Checked A
  /-- Size admission treats all inputs of the same shape uniformly. The numerical backend
  supplies the word-domain and primitive-contract hypotheses. -/
  finite : ∀ (F : KernelMachine Op Tst K) (L : KernelLimits) (d : Fin r → ℕ), D.valid d →
    D.checkSize A.program M.resources (.ofFns F.operation F.testLens) F.subtraction L d = .ok () →
    S.memory d ≤ L.payloadBytes → Count.lift (A := ℕ) (fun _ _ => 1) (S.budget d) ≤ L.instructions →
    ∀ (x : D.In d) (hx : D.accepts d x),
      (D.memory d x).store.all (·.all fun cell => cell.all F.wordFits) = true →
      ∀ τ, M.FinitePrimitives S F L d (D.input d x hx) τ →
        ∃ out, S.FiniteOutcome A.program F M.resources L τ d (D.input d x hx) out

/-- Every algorithm on a routine's input domain has both execution guarantees. -/
theorem executionGuarantees (D : Inputs K r b) {M : AccessModel Op Tst D.problem}
    {S : Specification Op Tst D.problem} (A : Algorithm M S) : D.ExecutionGuarantees A where
  reference := D.checked_all A
  finite F L d hd hs hm hw x hx hv τ hI := by
    apply A.finiteOutcome F L d hd _ τ hI _ hm hw
    rw [D.initial_eq]
    exact (D.checkBounds_iff_checkSize ..).mpr ⟨hs, hv⟩

end Inputs

end NLAlib.Ops
