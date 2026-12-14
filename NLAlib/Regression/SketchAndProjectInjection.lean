/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Regression.SketchAndProject
public import NLAlib.Sketching.Gaussian.Gaussian

/-!
# Sketch-and-project with a subspace injection

A sketch injective on the range of the system matrix preserves its row space. For a consistent
system, a single step then removes the entire row-space component of the error. For initial
error in that space and independent draws, the failure probability bounds the per-step
mean-square contraction factor.

## Main results

* `NLAlib.IsSubspaceInjection.rangeProjector_conjTranspose_mul` identifies the row projectors.
* `NLAlib.integral_norm_sub_sketchAndProjectIterate_sq_le_of_hasLaw_iidSequence_of_injection`
  gives the rate.
* `NLAlib.integral_norm_sub_sketchAndProjectIterate_sq_le_of_hasLaw_iidSequence_of_gaussian`
  specializes it to normalized Gaussian sketches.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace NLAlib

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {𝕜 : Type*} [RCLike 𝕜]
  {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]

/-- An injection with positive lower constant preserves the row space of the system matrix.
The sketched row space lies in the original one and their dimensions agree. -/
theorem IsSubspaceInjection.rangeProjector_conjTranspose_mul {T : Matrix k m 𝕜}
    {A : Matrix m n 𝕜} {a : ℝ} (h : IsSubspaceInjection T A a) (ha : 0 < a) :
    rangeProjector (T * A)ᴴ = rangeProjector Aᴴ := by
  apply rangeProjector_inj.mpr
  refine Submodule.eq_of_le_of_finrank_eq
    (range_le_iff_exists_mul.mpr ⟨Tᴴ, Matrix.conjTranspose_mul _ _⟩) ?_
  change (T * A)ᴴ.rank = Aᴴ.rank
  rw [Matrix.rank_conjTranspose, Matrix.rank_conjTranspose, h.rank_mul_eq ha]

/-- For a consistent system and initial error in the row space, independent sketches whose law
gives a subspace injection with positive lower constant and failure probability at most
$\delta$ satisfy
$$\mathbb{E}\|\mathbf{x}_\star - \mathsf{sketchAndProjectIterate}(
\mathbf{A}, \mathbf{S}, \mathbf{b}, \mathbf{x}_0, q)\|^2 \le
\delta^q \|\mathbf{x}_\star - \mathbf{x}_0\|^2\,.$$
This gives geometric decay when $\delta < 1$. -/
theorem integral_norm_sub_sketchAndProjectIterate_sq_le_of_hasLaw_iidSequence_of_injection
    {ν : Measure (Matrix k m 𝕜)} [IsProbabilityMeasure ν] {S : Ω → ℕ → Matrix k m 𝕜}
    (hS : HasLaw S (iidSequence ν) μ) {A : Matrix m n 𝕜} {b : m → 𝕜} {xs x₀ : n → 𝕜}
    (hxs : A *ᵥ xs = b) (hx₀ : xs - x₀ ∈ LinearMap.range Aᴴ.mulVecLin)
    {a δ : ℝ} (ha : 0 < a) (hinj : HasSubspaceInjection id A a δ ν) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (xs - sketchAndProjectIterate A (S ω) b x₀ q)‖ ^ 2 ∂μ ≤
      δ ^ q * ‖WithLp.toLp 2 (xs - x₀)‖ ^ 2 := by
  have hE : MeasurableSet {T : Matrix k m 𝕜 | IsSubspaceInjection T A a} :=
    measurableSet_setOf_isSubspaceInjection A a
  refine integral_norm_sub_sketchAndProjectIterate_sq_le_of_hasLaw_iidSequence_of_ae_eq hS hxs hx₀
    hE ?_ (ae_of_all _ fun T hT => IsSubspaceInjection.rangeProjector_conjTranspose_mul hT ha) q
  change ν.real {T : Matrix k m 𝕜 | IsSubspaceInjection T A a}ᶜ ≤ δ at hinj
  rw [measureReal_compl hE, probReal_univ] at hinj
  linarith

/-- For a consistent real system with initial error in the row space, independent copies of
a normalized Gaussian sketch give mean-square contraction by $\delta^q$ in $q$ steps when
the row count meets the Gaussian injection threshold for the rank of the system matrix.
For $0 < \varepsilon < 1$ and $0 < \delta < 1$, the bound is
$$\mathbb{E}\|\mathbf{x}_\star - \mathsf{sketchAndProjectIterate}(
\mathbf{A}, \mathbf{S}, \mathbf{b}, \mathbf{x}_0, q)\|^2 \le
\delta^q \|\mathbf{x}_\star - \mathbf{x}_0\|^2\,.$$ -/
theorem integral_norm_sub_sketchAndProjectIterate_sq_le_of_hasLaw_iidSequence_of_gaussian
    {ν : Measure (Matrix k m ℝ)} [IsProbabilityMeasure ν] {S : Ω → ℕ → Matrix k m ℝ}
    (hS : HasLaw S (iidSequence ν) μ) {A : Matrix m n ℝ} {b : m → ℝ} {xs x₀ : n → ℝ}
    (hxs : A *ᵥ xs = b) (hx₀ : xs - x₀ ∈ LinearMap.range Aᴴ.mulVecLin)
    {G : Ω → Matrix k m ℝ} (hG : HasLaw G (gaussianMatrix k m) μ)
    (hlaw : HasLaw (fun ω => (√(Fintype.card k : ℝ))⁻¹ • G ω) ν μ)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hk : gaussianInjectionDim A.rank ε δ ≤ Fintype.card k) (q : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (xs - sketchAndProjectIterate A (S ω) b x₀ q)‖ ^ 2 ∂μ ≤
      δ ^ q * ‖WithLp.toLp 2 (xs - x₀)‖ ^ 2 := by
  classical
  have hi := isObliviousSubspaceInjection_of_hasLaw_gaussianMatrix_of_gaussianInjectionDim_le
    hG hε (by linarith) hδ hδ1 hk
  exact integral_norm_sub_sketchAndProjectIterate_sq_le_of_hasLaw_iidSequence_of_injection
    hS hxs hx₀
    (sub_pos.mpr hε1) (hlaw.hasSubspaceInjection_iff.mp (hi.hasSubspaceInjection le_rfl)) q

end NLAlib
