/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Estimation.Trace.HutchPlusPlus.Certification
public import NLAlib.Estimation.Trace.HutchPlusPlusTail
public import NLAlib.Ops.Randomized

/-!
# Gaussian accuracy of the actual Hutch++ output

Independent real Gaussian sketch and probe matrices determine an explicit packed tape. Its
actual adjacent windows are the same matrices appearing in the pure Hutch++ tail theorem.
A total certificate transfers that bound to the stored estimate, retaining the word output,
sample advance, cleanup and every resource bound on the same counted run.

The input matrix is read through the chosen stored-operator representation. It is fixed before
the random sample; no positive-semidefinite assumption or preprocessing of its words is used.

## Main results

* `NLAlib.HutchPlusPlus.StoresApproxTrace`: actual scalar output near the input trace.
* `NLAlib.HutchPlusPlus.measureReal_not_accepts_le_of_hasLaw_gaussianMatrix`: concrete Gaussian
  accuracy and complete resource failure bound for a certificate of the actual word specification.
* `NLAlib.HutchPlusPlus.Certification.claim`: the Gaussian claim with an exact-recovery branch
  for positive tolerance and a sketch at least as wide as the matrix rank.
-/

@[expose] public section

namespace NLAlib.HutchPlusPlus

open Ops MeasureTheory ProbabilityTheory Certification
open scoped Matrix

/-- The output block contains an actual estimate within the stated absolute trace tolerance. -/
def StoresApproxTrace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (tolerance : ℝ)
    (out : ℕ × ℕ) (m : Mem ℝ) : Prop :=
  ∃ estimate : ℝ, m.store.readBlock out.1 out.2 1 = some [estimate] ∧
    |A.trace - estimate| < tolerance

/-- Gaussian matrix laws and independence give the existing explicit Hutch++ tail bound
for the actual stored output, with all same-run resource and word guarantees retained.
The positive sketch width and embedding dimension are numerical assumptions; the word
certificate itself admits rank deficiency and unrestricted sketch width. No execution-success
hypothesis or unknown reference failure estimate is supplied.
[MeyerMuscoMuscoWoodruff2021, Theorem 4 and §5, Algorithm 3]. -/
theorem measureReal_not_accepts_le_of_hasLaw_gaussianMatrix
    (dataLength : ℕ → ℕ → ℕ)
    (matrix : (m n : ℕ) → List ℝ → Matrix (Fin m) (Fin n) ℝ)
    (work workspace : ExactLinear.Operation → List ℕ → ℕ) (w stream : ℕ)
    (algorithm : Algorithm
      (ExactLinear.model (problem (𝕜 := ℝ) dataLength) dataLength matrix work workspace)
      (specification dataLength matrix work workspace w stream))
    {d : Fin 3 → ℕ} (hProbes : 0 < d 2) (hSketch : 0 < d 1)
    (input : (problem (𝕜 := ℝ) dataLength).Input d)
    (I : Interp ExactLinear.Operation CmpTst ℝ)
    (hI : (ExactLinear.model (problem (𝕜 := ℝ) dataLength)
      dataLength matrix work workspace).contracts d input I)
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (S : Omega → Matrix (Fin (d 0)) (Fin (d 1)) ℝ)
    (G : Omega → Matrix (Fin (d 0)) (Fin (d 2)) ℝ)
    (hS : HasLaw S (gaussianMatrix (Fin (d 0)) (Fin (d 1))) P)
    (hG : HasLaw G (gaussianMatrix (Fin (d 0)) (Fin (d 2))) P)
    (hSG : IndepFun S G P) {rank : ℕ} {delta tolerance : ℝ} (hDelta : 0 < delta)
    (hSize : subgaussianEmbeddingDim 1 rank (1 / 2) (delta / 2) ≤ d 1)
    (hTolerance : 0 ≤ tolerance) :
    P.real {omega | ¬ (specification dataLength matrix work workspace w stream).Accepts
        algorithm.program I (ExactLinear.resources work workspace)
        (packedSampleTape stream (S omega) (G omega)) d input
        (fun c m => (specification dataLength matrix work workspace w stream).good
            d input (packedSampleTape stream (S omega) (G omega)) c m ∧
          StoresApproxTrace (matrix (d 0) (d 0) input.val.1.val) tolerance (1, 0) m)} ≤
      delta + 2 * Real.exp (-(hansonWrightConstant *
        min ((d 2 : ℝ) * tolerance ^ 2 / (subgaussianRangeFinderFactor 1 *
          frobNorm (matrix (d 0) (d 0) input.val.1.val -
            truncatedSVD (matrix (d 0) (d 0) input.val.1.val) rank) ^ 2))
          ((d 2 : ℝ) * tolerance / (√(subgaussianRangeFinderFactor 1) *
            frobNorm (matrix (d 0) (d 0) input.val.1.val -
              truncatedSVD (matrix (d 0) (d 0) input.val.1.val) rank))))) := by
  have : Nonempty (Fin (d 1)) := ⟨⟨0, hSketch⟩⟩
  have : IsProbabilityMeasure P := hS.isProbabilityMeasure
  let A := matrix (d 0) (d 0) input.val.1.val
  have hTail := measureReal_abs_trace_sub_hutchpp_ge_le_of_hasLaw_gaussianMatrix A
    hS hG hSG hDelta (by simpa using hSize) hTolerance
  have hReference : P.real {omega | ¬ |A.trace - hutchpp A (S omega) (G omega)| < tolerance} ≤
      delta + 2 * Real.exp (-(hansonWrightConstant *
        min ((d 2 : ℝ) * tolerance ^ 2 /
          (subgaussianRangeFinderFactor 1 * frobNorm (A - truncatedSVD A rank) ^ 2))
          ((d 2 : ℝ) * tolerance /
            (√(subgaussianRangeFinderFactor 1) * frobNorm (A - truncatedSVD A rank))))) := by
    simpa only [not_lt, Fintype.card_fin] using hTail
  refine algorithm.measureReal_failure_le hProbes input I hI
    (fun omega => packedSampleTape stream (S omega) (G omega)) _ _ ?_ P hReference
  intro omega count m hgood hreference
  refine ⟨hgood, hutchpp A (S omega) (G omega), ?_, hreference⟩
  simpa only [sampleMatrices_packedSampleTape] using hgood.2.2

/-- The fixed canonical Hutch++ program has the concrete Gaussian trace-error bound,
including every counted resource bound and exact word/cleanup guarantee on that same run.
The only additional resource premise is the declared common primitive workspace ceiling.
All Gaussian independence and numerical size hypotheses remain explicit.
[MeyerMuscoMuscoWoodruff2021, Theorem 4 and §5, Algorithm 3]. -/
theorem Certification.measureReal_not_accepts_le_of_hasLaw_gaussianMatrix
    (dataLength : ℕ → ℕ → ℕ)
    (matrix : (m n : ℕ) → List ℝ → Matrix (Fin m) (Fin n) ℝ)
    (work workspace : ExactLinear.Operation → List ℕ → ℕ) (w stream : ℕ)
    (hWorkspace : ∀ o d, workspace o d ≤ w)
    {d : Fin 3 → ℕ} (hProbes : 0 < d 2) (hSketch : 0 < d 1)
    (input : (problem (𝕜 := ℝ) dataLength).Input d)
    (I : Interp ExactLinear.Operation CmpTst ℝ)
    (hI : (ExactLinear.model (problem (𝕜 := ℝ) dataLength)
      dataLength matrix work workspace).contracts d input I)
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (S : Omega → Matrix (Fin (d 0)) (Fin (d 1)) ℝ)
    (G : Omega → Matrix (Fin (d 0)) (Fin (d 2)) ℝ)
    (hS : HasLaw S (gaussianMatrix (Fin (d 0)) (Fin (d 1))) P)
    (hG : HasLaw G (gaussianMatrix (Fin (d 0)) (Fin (d 2))) P)
    (hSG : IndepFun S G P) {rank : ℕ} {delta tolerance : ℝ} (hDelta : 0 < delta)
    (hSize : subgaussianEmbeddingDim 1 rank (1 / 2) (delta / 2) ≤ d 1)
    (hTolerance : 0 ≤ tolerance) :
    P.real {omega | ¬ (specification dataLength matrix work workspace w stream).Accepts
        (Certification.algorithm dataLength matrix work workspace w hWorkspace stream).program I
        (ExactLinear.resources work workspace) (packedSampleTape stream (S omega) (G omega)) d input
        (fun c m => (specification dataLength matrix work workspace w stream).good
            d input (packedSampleTape stream (S omega) (G omega)) c m ∧
          StoresApproxTrace (matrix (d 0) (d 0) input.val.1.val) tolerance (1, 0) m)} ≤
      delta + 2 * Real.exp (-(hansonWrightConstant *
        min ((d 2 : ℝ) * tolerance ^ 2 / (subgaussianRangeFinderFactor 1 *
          frobNorm (matrix (d 0) (d 0) input.val.1.val -
            truncatedSVD (matrix (d 0) (d 0) input.val.1.val) rank) ^ 2))
          ((d 2 : ℝ) * tolerance / (√(subgaussianRangeFinderFactor 1) *
            frobNorm (matrix (d 0) (d 0) input.val.1.val -
              truncatedSVD (matrix (d 0) (d 0) input.val.1.val) rank))))) := by
  exact HutchPlusPlus.measureReal_not_accepts_le_of_hasLaw_gaussianMatrix
    dataLength matrix work workspace w stream
    (Certification.algorithm dataLength matrix work workspace w hWorkspace stream)
    hProbes hSketch input I hI P S G hS hG hSG hDelta hSize hTolerance

/-- For a standard Gaussian sketch and exact truncation the range-finder event alone
guarantees exact trace recovery for every probe matrix. This avoids division by the norm
of the zero truncation error in the general Hanson–Wright estimate. -/
private theorem measureReal_abs_trace_sub_hutchpp_ge_le_of_rank_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n s t : Type*} [Fintype n] [Fintype s] [Fintype t] [DecidableEq n] [Nonempty s]
    (A : Matrix n n ℝ) {S : Ω → Matrix n s ℝ} {G : Ω → Matrix n t ℝ}
    (hS : HasLaw S (gaussianMatrix n s) μ) {r : ℕ}
    (hrank : A.rank ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hs : subgaussianEmbeddingDim 1 r (1 / 2) (δ / 2) ≤ Fintype.card s)
    {τ : ℝ} (hτ : 0 < τ) :
    μ.real {ω | τ ≤ |A.trace - hutchpp A (S ω) (G ω)|} ≤ δ := by
  classical
  have := hS.isProbabilityMeasure
  have hSt := hasLaw_conjTranspose_of_hasLaw_gaussianMatrix hS
  have hRF := measureReal_frobNorm_sub_rsvd_sq_gt_le_mul_of_isSubgaussianVector (c := 1) (k := r) A
    hSt.iIndepFun_eval (fun i => isSubgaussianVector_of_hasLaw_gaussianVector (hSt.eval i))
    (fun i => isIsotropic_of_hasLaw_gaussianVector (hSt.eval i)) hδ (by simpa using hs)
  refine (measureReal_mono fun ω hω => ?_).trans hRF
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [truncatedSVD_of_rank_le A hrank, sub_self, frobNorm_zero, sq, mul_zero, mul_zero]
  by_contra hle
  have h0 : A - rsvd A (S ω) = 0 :=
    frobNorm_eq_zero_iff.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (not_lt.1 hle) (sq_nonneg _)))
  rw [hutchpp_eq_trace_of_rsvd_eq (sub_eq_zero.1 h0).symm, sub_self, abs_zero] at hω
  exact hτ.not_ge hω

/-- **The randomized claim of the Hutch++ certificate** ([MeyerMuscoMuscoWoodruff2021,
Theorem 4]). The tape is the packing of two independent standard Gaussian matrices, the sketch
of `d 1` columns and the `d 2` probes, on the stream `stream`. For a sketch of positive width
at least the subgaussian embedding dimension of the rank at failure probability `delta / 2`,
the counted run stores a trace estimate within `tolerance` of the trace, except with
probability at most `delta` plus the Hanson–Wright tail of the residual of rank `rank`.
For positive tolerance the failure bound is zero if the sketch width covers the matrix rank,
and at most `delta` whenever the target rank covers it. At zero tolerance even an exact
estimate fails the strict comparison, so the general bound applies. -/
noncomputable def Certification.claim (dataLength : ℕ → ℕ → ℕ)
    (matrix : (m n : ℕ) → List ℝ → Matrix (Fin m) (Fin n) ℝ)
    (work workspace : ExactLinear.Operation → List ℕ → ℕ) (w stream : ℕ)
    (hWorkspace : ∀ o d, workspace o d ≤ w) (rank : ℕ) (delta tolerance : ℝ)
    (hDelta : 0 < delta) (hTolerance : 0 ≤ tolerance) :
    RandomizedClaim (Certification.algorithm dataLength matrix work workspace w hWorkspace
      stream) where
  law d _ := fun Ω _ μ ξ => ∃ (S : Ω → Matrix (Fin (d 0)) (Fin (d 1)) ℝ)
    (G : Ω → Matrix (Fin (d 0)) (Fin (d 2)) ℝ),
    HasLaw S (gaussianMatrix (Fin (d 0)) (Fin (d 1))) μ ∧
      HasLaw G (gaussianMatrix (Fin (d 0)) (Fin (d 2))) μ ∧ IndepFun S G μ ∧
        ξ = fun ω => packedSampleTape stream (S ω) (G ω)
  admits d _ := 0 < d 1 ∧ subgaussianEmbeddingDim 1 rank (1 / 2) (delta / 2) ≤ d 1
  interprets _ _ _ := True
  event d x τ c m := (specification dataLength matrix work workspace w stream).good d x τ c m ∧
    StoresApproxTrace (matrix (d 0) (d 0) x.val.1.val) tolerance (1, 0) m
  bound d x :=
    if 0 < tolerance ∧ (matrix (d 0) (d 0) x.val.1.val).rank ≤ d 1 then 0
    else if 0 < tolerance ∧ (matrix (d 0) (d 0) x.val.1.val).rank ≤ rank then delta
    else delta + 2 * Real.exp (-(hansonWrightConstant *
      min ((d 2 : ℝ) * tolerance ^ 2 / (subgaussianRangeFinderFactor 1 *
        frobNorm (matrix (d 0) (d 0) x.val.1.val -
          truncatedSVD (matrix (d 0) (d 0) x.val.1.val) rank) ^ 2))
        ((d 2 : ℝ) * tolerance / (√(subgaussianRangeFinderFactor 1) *
          frobNorm (matrix (d 0) (d 0) x.val.1.val -
            truncatedSVD (matrix (d 0) (d 0) x.val.1.val) rank)))))
  realizable d _ _ _ := by
    obtain ⟨Ω, mΩ, μ, S, G, hμ, hS, hG, hSG⟩ := TapeModel.exists_indepFun_hasLaw
      (gaussianMatrix (Fin (d 0)) (Fin (d 1))) (gaussianMatrix (Fin (d 0)) (Fin (d 2)))
    exact ⟨Ω, mΩ, μ, _, hμ, S, G, hS, hG, hSG, rfl⟩
  holds := fun d hd x hx I hI _ Ω _ μ _ tape hlaw => by
    obtain ⟨S, G, hS, hG, hSG, rfl⟩ := hlaw
    let A := matrix (d 0) (d 0) x.val.1.val
    let al := Certification.algorithm dataLength matrix work workspace w hWorkspace stream
    refine al.measureReal_failure_le hd x I hI
      (fun ω => packedSampleTape stream (S ω) (G ω))
      (fun ω => |A.trace - hutchpp A (S ω) (G ω)| < tolerance) _ ?_ μ ?_
    · intro ω count m hgood hreference
      refine ⟨hgood, hutchpp A (S ω) (G ω), ?_, hreference⟩
      simpa only [sampleMatrices_packedSampleTape] using hgood.2.2
    · have : Nonempty (Fin (d 1)) := ⟨⟨0, hx.1⟩⟩
      dsimp only
      split
      next h =>
        refine (measureReal_mono_ae (t := ∅) ?_).trans (by simp)
        filter_upwards [ae_hutchpp_eq_trace_of_hasLaw_gaussianMatrix A hS
          (by simpa only [Fintype.card_fin] using h.2) G] with ω hω hbad
        exact False.elim (hbad (by rw [hω, sub_self, abs_zero]; exact h.1))
      · split
        next h =>
          simpa only [not_lt] using
            measureReal_abs_trace_sub_hutchpp_ge_le_of_rank_le A (G := G) hS h.2 hDelta
              (by simpa using hx.2) h.1
        · simpa only [not_lt, Fintype.card_fin] using
            measureReal_abs_trace_sub_hutchpp_ge_le_of_hasLaw_gaussianMatrix A
              hS hG hSG (r := rank) hDelta (by simpa using hx.2) hTolerance

end NLAlib.HutchPlusPlus
