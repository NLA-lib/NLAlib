/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticAccuracy
public import NLAlib.Eigensolvers.SpectralSubdivision.Scalar
public import NLAlib.Ops.Profiles.StdModelCalls
public import NLAlib.Ops.Profiles.Prices

/-!
# Scalar linking for automatic Hermitian bisection

The dense link table expands the supplied matrix operations. The parameter
signature remains available to the automatic schedule and the scale driver.

## Main results

* `NLAlib.SpectralBisection.automaticScalarProgram` is the linked program.
* `NLAlib.SpectralBisection.AutomaticProfile.scalarRun_resources` counts the linked execution.
* `NLAlib.SpectralBisection.AutomaticProfile.scalarRun_success` transfers the accuracy event.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops MeasureTheory

/-- Supplied-radius bisection with the same scalar implementations of the dense kernels. -/
def bisectionScalarProgram : Program SpectralSubdivision.ScalarOperation ScalarIndex.Queries 3 4 :=
  bisectionProgram.link SpectralSubdivision.scalarTable

/-- The linked supplied-radius program uses the standard scalar catalog, explicit tape draws,
and stored-index operations. -/
theorem bisectionScalarProgram_stdCalls :
    StdModel.checkCalls bisectionScalarProgram StdModel.CallGroups.sampled = true := by
  rfl

/-- Ordinary scalar operations, draws, and indices, together with parameter arithmetic. -/
abbrev AutomaticScalarOp := SpectralSubdivision.ScalarOperation ⊕ ParameterOp

/-- Embed the scalar operations into the extended parameter signature without expanding them. -/
def keepAutomaticScalar :
    Table SpectralSubdivision.ScalarOperation AutomaticScalarOp ScalarIndex.Queries :=
  fun o => .inr (.inl o)

/-- Expand the dense kernels using the existing packed scalar multiplication and Givens
QR table, and keep the automatic driver's elementary parameter calls. -/
def automaticScalarTable : Table AutomaticOp AutomaticScalarOp ScalarIndex.Queries
  | .inl o => SpectralSubdivision.scalarTable.comp keepAutomaticScalar o
  | .inr o => .inr (.inr o)

/-- The full automatic eigensolver after expanding matrix multiplication, full QR and
triangular solve into their scalar instructions. -/
def automaticScalarProgram : Program AutomaticScalarOp ScalarIndex.Queries 3 5 :=
  automaticDenseProgram.link automaticScalarTable

/-- Linking the matrix kernels leaves parameter operations in the automatic driver. The
whole linked program therefore fails the standard scalar call check. -/
theorem automaticScalarProgram_stdCalls :
    StdModel.checkCalls automaticScalarProgram StdModel.CallGroups.sampled.keepLeft = false := by
  rfl

/-- Identify each surviving operation with the operation charged by the dense resource model. -/
def automaticScalarSourceOperation : AutomaticScalarOp → AutomaticOp
  | .inl (.inl (.inl o)) => .inl (.scalar o)
  | .inl (.inl (.inr o)) => .inl (.sample o)
  | .inl (.inr o) => .inl (.index o)
  | .inr o => .inr o

/-- The operation prices and workspace on the linked program. Ordinary scalar instructions,
queries, draws and bookkeeping cost one op. Each parameter operation has its declared price. -/
def AutomaticProfile.scalarResources (F : AutomaticProfile) :
    ResourceModel AutomaticScalarOp ScalarIndex.Queries :=
  let R := F.resources
  { formats := R.formats
    operation := R.operation ∘ automaticScalarSourceOperation
    testInputs := R.testInputs
    indexInputs := R.indexInputs
    workspace := fun o => R.workspace (automaticScalarSourceOperation o)
    queryWorkspace := R.queryWorkspace
    operationWork := fun o => R.operationWork (automaticScalarSourceOperation o)
    operationSpan := fun o => R.operationSpan (automaticScalarSourceOperation o)
    queryWork := R.queryWork
    querySpan := R.querySpan
    coreWork := R.coreWork
    coreSpan := R.coreSpan
    operation_span_le := fun o => R.operation_span_le (automaticScalarSourceOperation o)
    query_span_le := R.query_span_le
    core_span_le := R.core_span_le }

/-- The linked program satisfies the stored-word format checker. -/
theorem automaticScalarProgram_wellTyped (F : AutomaticProfile) :
    automaticScalarProgram.wellTyped F.scalarResources (fun _ => .cell) = true := by
  rfl

/-- Run elementary parameter calls and delegate scalar, index, and sampling instructions to
the supplied scalar interpretation on the same store. -/
noncomputable def automaticScalarInterp
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (round : ℝ → ℝ) :
    Interp AutomaticScalarOp ScalarIndex.Queries ℝ where
  call := Sum.elim I.call
    (Interp.ofFns (Tst := ScalarIndex.Queries) (fun o : ParameterOp => o.function round)).call
  test := I.test
  index := I.index

private theorem scalarInterp_link
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (round : ℝ → ℝ) :
    (automaticScalarInterp I round).link automaticScalarTable =
      automaticInterp (I.link SpectralSubdivision.scalarTable) round := by
  have keep : (automaticScalarInterp I round).link keepAutomaticScalar = I := by cases I; rfl
  have hd := (Interp.link_comp (automaticScalarInterp I round)
    SpectralSubdivision.scalarTable keepAutomaticScalar).symm.trans
    (congrArg (fun J => J.link SpectralSubdivision.scalarTable) keep)
  have hc : ((automaticScalarInterp I round).link automaticScalarTable).call =
      (automaticInterp (I.link SpectralSubdivision.scalarTable) round).call := by
    funext o
    cases o with
    | inl q => exact congrFun (congrArg Interp.call hd) q
    | inr _ => rfl
  have ht : ((automaticScalarInterp I round).link automaticScalarTable).test =
      (automaticInterp (I.link SpectralSubdivision.scalarTable) round).test := rfl
  have hi : ((automaticScalarInterp I round).link automaticScalarTable).index =
      (automaticInterp (I.link SpectralSubdivision.scalarTable) round).index := rfl
  cases h1 : (automaticScalarInterp I round).link automaticScalarTable
  cases h2 : automaticInterp (I.link SpectralSubdivision.scalarTable) round
  rw [h1, h2] at hc ht hi
  simp only at hc ht hi
  rw [hc, ht, hi]

/-- Counted execution of the scalar-linked automatic solver. -/
noncomputable def AutomaticProfile.scalarRun (F : AutomaticProfile)
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (round : ℝ → ℝ)
    {n : ℕ} (A : StoredMatrix round n) (δ : ℚ) (p : ℝ) (τ : Tape ℝ) :=
  exec automaticScalarProgram (automaticScalarInterp I round) F.scalarResources (fun _ => .cell)
    τ (F.dims n) (automaticMemory A.decode δ p)

/-- Linking preserves the output state, with matrix operations interpreted by the scalar
bodies. The two executions use their own resource counts. -/
theorem AutomaticProfile.scalarRun_map_mem (F : AutomaticProfile)
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (round : ℝ → ℝ)
    {n : ℕ} (A : StoredMatrix round n) (δ : ℚ) (p : ℝ) (τ : Tape ℝ) :
    (F.scalarRun I round A δ p τ).map St.mem =
      (F.run (I.link SpectralSubdivision.scalarTable) round A δ p τ).map St.mem := by
  unfold AutomaticProfile.scalarRun AutomaticProfile.run
  rw [exec_mem, exec_mem]
  change (automaticDenseProgram.link automaticScalarTable).run _ _ _ _ _ _ = _
  rw [Program.run_link _ _ _ F.resources _ _ _ _ _
    (automaticDenseProgram_wellTyped F.matrixWork F.matrixSpace F.parameterWork F.parameterSpace)
    (automaticScalarProgram_wellTyped F), scalarInterp_link]
  rfl

/-- Additions, subtractions, multiplications, and divisions on rounded real words each
contribute one flop. The other operations have separate prices or counts. -/
noncomputable def automaticScalarFlops :
    Count (AutomaticScalarOp ⊕ Bookkeeping) ScalarIndex.Queries →+ ℕ :=
  Count.lift (Price.operations fun o _ => match o with
    | .inl (.inl (.inl (.inl q))) => Price.binaryFlops q
    | _ => 0)

/-- Total work, rounded real flops, and peak resident cells for the whole linked call.
Its static count already includes the bodies of the linked kernels. -/
theorem AutomaticProfile.scalarRun_resources (F : AutomaticProfile)
    {I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ} {round : ℝ → ℝ}
    {n : ℕ} {A : StoredMatrix round n} {δ : ℚ} {p : ℝ} {τ : Tape ℝ}
    {st : St (AutomaticScalarOp ⊕ Bookkeeping) ScalarIndex.Queries ℝ}
    (h : F.scalarRun I round A δ p τ = some st) :
    let budget := staticCost automaticScalarProgram (F.dims n)
    F.scalarResources.work st.cost ≤ F.scalarResources.work budget ∧
    automaticScalarFlops st.cost ≤ automaticScalarFlops budget ∧
    automaticScalarProgram.residentBytes (fun _ => .cell) (automaticMemory A.decode δ p) + st.peak ≤
      4 * (n * n) + n + 2 + staticPeak F.scalarResources automaticScalarProgram (F.dims n) := by
  have hr := automaticMemory_resident A.decode δ p
  change automaticScalarProgram.residentBytes (fun _ => .cell)
    (automaticMemory A.decode δ p) = _ at hr
  obtain ⟨hc, hp⟩ := exec_static h
  exact ⟨F.scalarResources.work_mono hc, Count.lift_mono _ hc, by rw [hr]; gcongr⟩

/-- Any accuracy event proved for the induced dense interpretation holds on the scalar-linked
execution. Apply the automatic driver theorem with the linked kernels' error contracts.
[Shah2024, Theorem 1.1] -/
theorem AutomaticProfile.scalarRun_success (F : AutomaticProfile)
    (I : Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ) (round : ℝ → ℝ)
    {n : ℕ} (A : StoredMatrix round n) (δ : ℚ) (p : ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (τ : Ω → Tape ℝ)
    (h : 1 - p ≤ P.real {ω | ∃ st Q v,
      F.run (I.link SpectralSubdivision.scalarTable) round A δ p (τ ω) = some st ∧
      automaticResult n st.mem = some (Q, v) ∧
      IsApproxDiagonalization A.decode Q v ((δ : ℝ) * specNorm A.decode) ((δ : ℝ) / 3)}) :
    1 - p ≤ P.real {ω | ∃ st Q v, F.scalarRun I round A δ p (τ ω) = some st ∧
      automaticResult n st.mem = some (Q, v) ∧
      IsApproxDiagonalization A.decode Q v ((δ : ℝ) * specNorm A.decode) ((δ : ℝ) / 3)} := by
  refine h.trans (measureReal_mono ?_)
  rintro ω ⟨st, Q, v, hrun, hout, hacc⟩
  have eq := F.scalarRun_map_mem I round A δ p (τ ω)
  rw [hrun, Option.map_some] at eq
  obtain ⟨out, hr, hmem⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨out, Q, v, hr, hmem ▸ hout, hacc⟩

end NLAlib.SpectralBisection
