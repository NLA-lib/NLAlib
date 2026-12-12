/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.ValueMap
public import NLAlib.Ops.Profiles.StdModelCalls
public import NLAlib.Eigensolvers.SpectralSubdivision.Guarantee
public import NLAlib.Eigensolvers.SpectralSubdivision.GivensQRVerified

/-!
# Complex Schur subdivision with the scalar Givens factorization

Instantiate the conservative unit-radius theorem with the QR word map computed by the
linked Givens program. The supplied product and checked triangular solve retain their
normwise accuracy hypotheses.

## Main results

* `NLAlib.SpectralSubdivision.conservativeSchur_scalar_success`
  gives the Schur accuracy guarantee for scalar execution.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

/-- Embed scalar arithmetic in the sampled scalar and index instruction set. -/
local instance : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- The scalar operations, index functions and sample streams used in scalar subdivision. -/
def scalarFunctions (M : Machine ℝ) : ScalarOperation → BlockFn ℝ
  | .inl (.inl o) => M.fn o
  | .inl (.inr (.draw stream)) => BlockFn.draw stream
  | .inr o => M.indexOperation o

/-- Real-word relative scalar execution with independent tape streams and stored indices. -/
noncomputable def realScalarInterp (M : Machine ℝ) :
    Interp ScalarOperation ScalarIndex.Queries ℝ :=
  { ScalarIndex.interp M id with
    call := (Interp.ofFns (Tst := ScalarIndex.Queries) (scalarFunctions M)).call }

/-- Unit instruction work and zero primitive scratch for the scalar program. -/
def realScalarResources : ResourceModel ScalarOperation ScalarIndex.Queries :=
  { ScalarIndex.resources with
    operation := fun
      | .inl (.inl o) => Dense.signature (.scalar o)
      | .inl (.inr o) => Dense.signature (.sample o)
      | .inr o => Dense.signature (.index o)
    workspace := fun _ _ => 0
    operationWork := fun _ _ => 1
    operationSpan := fun _ _ => 1
    operation_span_le := fun _ _ => le_rfl }

/-- Every operation of the expanded program belongs to the sampled scalar and index vocabulary. -/
theorem scalarSchurProgram_stdCalls :
    StdModel.checkCalls scalarSchurProgram StdModel.CallGroups.sampled = true := by rfl

private theorem scalarTyped :
    scalarSchurProgram.wellTyped realScalarResources (problem (K := ℝ)).formats = true := by rfl

private theorem mem_map_id (m : Mem ℝ) : m.mapWords id = m := by
  simp [Mem.mapWords]

private def isCachedSquare : DenseOp → Bool
  | .matrix .hermitianSquare => true
  | _ => false

private theorem linked_simulates (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ))
    (solve : RightUpperSolve ℝ (ℝ × ℝ)) (zero : M.lit 0 = 0) (one : M.lit 1 = 1)
    (mulRuns : IsMatrixMul (EntryCodec.pair ℝ) mm ((realScalarInterp M).link scalarTable))
    (solveRuns : IsMatrixTrsm (EntryCodec.pair ℝ) solve ((realScalarInterp M).link scalarTable)) :
    (denseInterp M id (EntryCodec.pair ℝ) mm (GivensQR.wordMap M) solve).MapsWordsOn
      isCachedSquare id ((realScalarInterp M).link scalarTable) := by
  have sc : IsScalar M (realScalarInterp M) := fun o =>
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (scalarFunctions M) .total
      (.inl (.inl o)) AnyOperands
  have cq : IsCmp id (realScalarInterp M) := (ScalarIndex.interp_contracts M id).2.2.1
  have qrRuns := FullQR.linked_isMatrixQR sc cq zero one
  constructor
  · intro o used d xs ys τ m m' hc
    rw [mem_map_id, mem_map_id]
    change ((realScalarInterp M).link scalarTable).call o d xs ys τ m = some m'
    cases o with
    | scalar o => exact hc
    | index o => exact hc
    | sample o => cases o; exact hc
    | matrix o =>
      cases o with
      | hermitianSquare => contradiction
      | mul => exact (Interp.callS_eq_some_iff.mp (mulRuns.callS_eq trivial hc)).2.1
      | qr => exact (Interp.callS_eq_some_iff.mp (qrRuns.callS_eq trivial hc)).2.1
      | trsm => exact (Interp.callS_eq_some_iff.mp (solveRuns.callS_eq trivial hc)).2.1
  · intro q d xs m v h
    rw [mem_map_id]
    cases q <;> exact h
  · intro q xs m v h
    rw [mem_map_id]
    cases q with
    | inl c => exact h
    | inr i => cases i <;> exact h

/-- The unit-radius probability guarantee with the verified rectangular Givens QR routine.
The price in the numerical contracts is a dimension-dependent error coefficient. -/
theorem conservativeSchur_givens_success {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : IsMatMulErr (decodeComplex id) u 0 Ω price mm)
    (qrPrice : ∀ k, RectangularGivensQR.errorCoefficient u k ≤ price k)
    (htr : IsTrsmErr (decodeComplex id) (fun f => f = 0) u 0 Ω price solve)
    (work workspace : MatrixOp → List ℕ → ℕ) {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (normA : specNorm A ≤ 1)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := n + 1
    let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(δ*p))
    let cfg := conservativeSchedule N δ p
    let I := denseInterp M id (EntryCodec.pair ℝ) mm (GivensQR.wordMap M) solve
    let x := conservativeSchurInput A δ p (decode ∘ round)
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    1 - (p : ℝ) ≤ μ.real {ω | ReturnsApproxSchur id A δ I (Dense.resources work workspace)
      (fun i t => decode (round (ξ ω i t))) cfg.depth cfg.steps x} := by
  intro N s cfg I x prec prices range
  have scale := (conservativeSchedule_scale_bounds (n := n + 1) (by omega) hδ hδ' hp hp').1
  change (256 : ℝ) ≤ s at scale
  have hs : 100 ≤ s ^ 2500 := by
    have step : s ^ 1 ≤ s ^ 2500 := pow_le_pow_right₀ (by linarith) (by decide)
    rw [pow_one] at step
    linarith
  have small : u ≤ 1 / 100 := prec.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have qr : IsQRErr (decodeComplex id) u 0 Ω price (GivensQR.wordMap M) := by
    intro m r X hx
    obtain ⟨shape, V, unit, qerr, resid⟩ := GivensQR.isQRErr hm hu small Ω X hx
    have h := mul_le_mul_of_nonneg_right (qrPrice (max m r)) hu
    exact ⟨shape, V, unit, qerr.trans h,
      resid.trans (mul_le_mul_of_nonneg_right h (le_max_right _ _))⟩
  exact conservativeSchur_success ht hg unif round decode hr M mm _ solve hm one half hu err
    hmul qr htr work workspace exactN A normA hδ hδ' hp hp' prec prices range

/-- The native scalar program returns accurate Schur factors with the scheduled probability
when the linked product and right solve implement their supplied backward-stable word maps.
The execution and stability contracts for full rectangular Givens QR are discharged. -/
theorem conservativeSchur_scalar_success {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : IsMatMulErr (decodeComplex id) u 0 Ω price mm)
    (qrPrice : ∀ k, RectangularGivensQR.errorCoefficient u k ≤ price k)
    (htr : IsTrsmErr (decodeComplex id) (fun f => f = 0) u 0 Ω price solve)
    (mulRuns : IsMatrixMul (EntryCodec.pair ℝ) mm ((realScalarInterp M).link scalarTable))
    (solveRuns : IsMatrixTrsm (EntryCodec.pair ℝ) solve ((realScalarInterp M).link scalarTable))
    {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (normA : specNorm A ≤ 1)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := n + 1
    let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(δ*p))
    let cfg := conservativeSchedule N δ p
    let x := conservativeSchurInput A δ p (decode ∘ round)
    let d := ![N, cfg.depth, cfg.steps]
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    1 - (p : ℝ) ≤ μ.real {ω | ∃ out,
      scalarSchurProgram.run (realScalarInterp M) realScalarResources (problem (K := ℝ)).formats
        (fun i t => decode (round (ξ ω i t))) d (problem.initial d x) = some out ∧
      StoresApproxSchur id A δ out} := by
  intro N s cfg x d prec prices range
  have := ht.isProbabilityMeasure
  let w := fun (_ : MatrixOp) (_ : List ℕ) => 0
  have certified := conservativeSchur_givens_success ht hg unif round decode hr M mm solve hm
    one half hu err hmul qrPrice htr w w exactN A normA hδ hδ' hp hp' prec prices range
  apply certified.trans (measureReal_mono ?_)
  intro ω succeeded
  obtain ⟨out, run, ok⟩ := succeeded
  refine ⟨out, ?_, ok⟩
  rw [show scalarSchurProgram = schurProgram.link scalarTable from rfl,
    Program.run_link schurProgram scalarTable (realScalarInterp M) (Dense.resources w w) _
      (problem (K := ℝ)).formats _ _ _ (wellTyped_schurProgram w w) scalarTyped]
  unfold Program.run Ops.run at run ⊢
  rw [if_pos ⟨wellTyped_schurProgram w w, by simp [Problem.initial]⟩] at run ⊢
  have sim := linked_simulates M mm solve hm.zero one mulRuns solveRuns
  have tape_id (τ : Tape ℝ) : τ.mapWords id = τ := rfl
  simpa only [mem_map_id, tape_id] using sim.eval _ schurProgram.body (by rfl) _ run

end NLAlib.SpectralSubdivision
