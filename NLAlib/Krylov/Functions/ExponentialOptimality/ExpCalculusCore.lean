/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exponential semigroups and Duhamel's formula

This file contains the operator-valued analysis used by the exact-arithmetic
Lanczos exponential optimality proof.  It is stated for a continuous linear
operator on a real Banach space, independently of the Lanczos construction.

## Main results

* `hasDerivAt_exp_smul_sub`
* `exp_add_smul`
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Topology

namespace NLAlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

private noncomputable local instance : NormedAlgebra ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAlgebra

private noncomputable local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  .restrictScalars ℚ ℝ _

/-- The exponential of a scalar multiple of an operator, after an affine
change of the scalar variable. -/
theorem hasDerivAt_exp_smul_sub (L : E →L[ℝ] E) (t s : ℝ) :
    HasDerivAt (fun r : ℝ => exp ((r - t) • L)) (exp ((s - t) • L) * L) s := by
  have h := (hasDerivAt_exp_smul_const L (s - t)).scomp s
    ((hasDerivAt_id s).sub_const t)
  convert h using 1 <;> try rfl
  simp

/-- Scalar addition becomes multiplication of operator exponentials. -/
theorem exp_add_smul (L : E →L[ℝ] E) (s u : ℝ) :
    exp ((s + u) • L) = exp (s • L) * exp (u • L) := by
  rw [add_smul, NormedSpace.exp_add_of_commute]
  exact ((Commute.refl L).smul_left s).smul_right u

/-- The derivative of `r ↦ exp (-rL)` in the continuous-linear-operator
algebra. -/
theorem hasDerivAt_exp_neg_smul (L : E →L[ℝ] E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => exp ((-r) • L)) (-L * exp ((-s) • L)) s := by
  have h := hasDerivAt_exp_smul_const' (-L) s
  have hs : s • (-L) = (-s) • L := by module
  rw [hs] at h
  convert h using 1 <;> try rfl
  funext r
  congr 1
  module

/-- Duhamel's formula for `e' = -Le - g`. -/
theorem eq_neg_integral_exp_mul_of_hasDerivAt (L : E →L[ℝ] E) (e g : ℝ → E) (t : ℝ)
    (he : ∀ s, HasDerivAt e (-L (e s) - g s) s) (hg : Continuous g) (he0 : e 0 = 0) :
    e t = -∫ s : ℝ in 0..t, exp ((s - t) • L) (g s) := by
  let F : ℝ → E := fun s => exp ((s - t) • L) (e s)
  let H : ℝ → E := fun s => -(exp ((s - t) • L) (g s))
  have hF (s : ℝ) : HasDerivAt F (H s) s := by
    have hprod := (hasDerivAt_exp_smul_sub L t s).clm_apply (he s)
    convert hprod using 1
    simp only [H, mul_apply_eq_comp, map_sub, map_neg]
    abel
  have hH : Continuous H := by
    dsimp [H]
    fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (fun s _ => hF s) (hH.intervalIntegrable 0 t)
  have hi' : (∫ s : ℝ in 0..t, H s) = e t := by
    simpa [F, he0] using hi
  rw [← hi']
  simp only [H, intervalIntegral.integral_neg]

/-- The semigroup contraction bound turns Duhamel's formula into a norm
estimate.  Only nonpositive times occur in the formula below. -/
theorem norm_le_mul_of_hasDerivAt (L : E →L[ℝ] E) (e g : ℝ → E) {C t : ℝ}
    (he : ∀ s, HasDerivAt e (-L (e s) - g s) s) (hg : Continuous g) (he0 : e 0 = 0)
    (hcontract : ∀ a : ℝ, a ≤ 0 → ‖exp (a • L)‖ ≤ 1)
    (hC : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ C) (ht : 0 ≤ t) :
    ‖e t‖ ≤ C * t := by
  rw [eq_neg_integral_exp_mul_of_hasDerivAt L e g t he hg he0, norm_neg]
  calc
    ‖∫ s : ℝ in 0..t, exp ((s - t) • L) (g s)‖
        ≤ C * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      calc
        ‖exp ((s - t) • L) (g s)‖ ≤ ‖exp ((s - t) • L)‖ * ‖g s‖ :=
          (exp ((s - t) • L)).le_opNorm (g s)
        _ ≤ 1 * ‖g s‖ := mul_le_mul_of_nonneg_right
          (hcontract (s - t) (by linarith [hs.2])) (norm_nonneg _)
        _ = ‖g s‖ := one_mul _
        _ ≤ C := hC s ⟨by linarith [hs.1], hs.2⟩
    _ = C * t := by rw [sub_zero, abs_of_nonneg ht]

section MatrixBridge

open NLAlib
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable local instance : NormedSpace ℝ (Matrix n n 𝕜) where
  norm_smul_le r A := by
    rw [← algebraMap_smul 𝕜 r A, norm_smul, norm_algebraMap']

private noncomputable local instance : NormedAlgebra ℝ (Matrix n n 𝕜) :=
  ⟨norm_smul_le⟩

private noncomputable local instance : NormedAlgebra ℚ (Matrix n n 𝕜) :=
  .restrictScalars ℚ ℝ _

omit [DecidableEq n] in
/-- Transport a derivative from the ordinary finite Pi space to Euclidean
space (`WithLp 2`). -/
theorem hasDerivAt_toLp_two {v : ℝ → n → 𝕜} {w : n → 𝕜} {s : ℝ}
    (hv : HasDerivAt v w s) :
    HasDerivAt (fun r => WithLp.toLp 2 (v r)) (WithLp.toLp 2 w) s := by
  have h := ((EuclideanSpace.equiv n 𝕜).symm.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hv
  convert h using 1 <;> rfl

omit [DecidableEq n] in
/-- Transport a derivative from Euclidean space (`WithLp 2`) to the ordinary
finite Pi space. -/
theorem hasDerivAt_ofLp_two {v : ℝ → EuclideanSpace 𝕜 n} {w : EuclideanSpace 𝕜 n} {s : ℝ}
    (hv : HasDerivAt v w s) :
    HasDerivAt (fun r => (v r).ofLp) w.ofLp s := by
  have h := ((EuclideanSpace.equiv n 𝕜).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hv
  convert h using 1 <;> rfl

/-- A matrix acting on Euclidean space, regarded as a real continuous linear
operator even when the matrix entries are complex. -/
noncomputable def toEuclideanCLMReal (A : Matrix n n 𝕜) :
    EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n :=
  ((Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A).restrictScalars ℝ

/-- The real restriction acts by matrix-vector multiplication. -/
@[simp] theorem toEuclideanCLMReal_toLp (A : Matrix n n 𝕜) (b : n → 𝕜) :
    toEuclideanCLMReal A (WithLp.toLp 2 b) = WithLp.toLp 2 (A *ᵥ b) := by
  exact Matrix.toEuclideanCLM_toLp A b

/-- The operator norm of the real restriction is the spectral norm. -/
@[simp] theorem norm_toEuclideanCLMReal (A : Matrix n n 𝕜) :
    ‖toEuclideanCLMReal A‖ = specNorm A := by
  rw [toEuclideanCLMReal, ContinuousLinearMap.norm_restrictScalars,
    Matrix.l2_opNorm_toEuclideanCLM, specNorm_eq_norm]

/-- The matrix functional calculus exponential is the ordinary real-operator
exponential under the standard identification with Euclidean endomorphisms. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_eq_exp_toEuclideanCLMReal {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    toEuclideanCLMReal (cfc (fun x : ℝ => Real.exp (c * x)) A) =
      exp (c • toEuclideanCLMReal A) := by
  let f : Matrix n n 𝕜 →+* (EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n) :=
    { toFun := toEuclideanCLMReal
      map_one' := by simp [toEuclideanCLMReal, ContinuousLinearMap.ext_iff]
      map_mul' := fun _ _ => by
        simp [toEuclideanCLMReal, ContinuousLinearMap.ext_iff]
      map_zero' := by simp [toEuclideanCLMReal]
      map_add' := fun _ _ => by simp [toEuclideanCLMReal] }
  have hcont0 : Continuous ((Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) :
      Matrix n n 𝕜 → EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv.toLinearEquiv.toLinearMap
  have hf : Continuous f := by
    have h := (ContinuousLinearMap.restrictScalarsIsometry 𝕜 (EuclideanSpace 𝕜 n)
      (EuclideanSpace 𝕜 n) ℝ ℝ).continuous.comp hcont0
    convert h using 1 <;> rfl
  have hfc : f (c • A) = c • toEuclideanCLMReal A := by
    ext x i
    change ((c • A) *ᵥ x.ofLp) i = c • (A *ᵥ x.ofLp) i
    rw [Matrix.smul_mulVec]
    rfl
  calc
    toEuclideanCLMReal (cfc (fun x : ℝ => Real.exp (c * x)) A) =
        toEuclideanCLMReal (exp (c • A)) := by
      congr 1
      rw [← hA.exp_cfc (fun x : ℝ => c * x), cfc_const_mul_id c A hA.isSelfAdjoint]
    _ = exp (f (c • A)) :=
      NormedSpace.map_exp f hf (c • A)
    _ = exp (c • toEuclideanCLMReal A) := by rw [hfc]

/-- Real scalar restriction is injective on matrix actions. -/
theorem toEuclideanCLMReal_injective :
    Function.Injective (toEuclideanCLMReal : Matrix n n 𝕜 →
      EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n) := by
  intro A B h
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)).injective
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n => L x) h

/-- Real scalar restriction is multiplicative. -/
@[simp] theorem toEuclideanCLMReal_mul (A B : Matrix n n 𝕜) :
    toEuclideanCLMReal (A * B) = toEuclideanCLMReal A * toEuclideanCLMReal B := by
  simp [toEuclideanCLMReal, ContinuousLinearMap.ext_iff]

/-- The functional-calculus exponential semigroup law. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_add {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (s u : ℝ) :
    cfc (fun x : ℝ => Real.exp ((s + u) * x)) A =
      cfc (fun x : ℝ => Real.exp (s * x)) A *
        cfc (fun x : ℝ => Real.exp (u * x)) A := by
  apply toEuclideanCLMReal_injective
  rw [toEuclideanCLMReal_mul, hA.cfc_exp_eq_exp_toEuclideanCLMReal,
    hA.cfc_exp_eq_exp_toEuclideanCLMReal,
    hA.cfc_exp_eq_exp_toEuclideanCLMReal, exp_add_smul]

/-- Applying a functional-calculus exponential to a Euclidean vector. -/
theorem _root_.Matrix.IsHermitian.toLp_cfc_exp_mulVec {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) (b : n → 𝕜) :
    WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (c * x)) A *ᵥ b) =
      exp (c • toEuclideanCLMReal A) (WithLp.toLp 2 b) := by
  rw [← toEuclideanCLMReal_toLp, hA.cfc_exp_eq_exp_toEuclideanCLMReal]

/-- Positive semidefinite matrices generate a contraction semigroup in
nonpositive time. -/
theorem _root_.Matrix.PosSemidef.norm_exp_smul_toEuclideanCLMReal_le_one
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : c ≤ 0) :
    ‖exp (c • toEuclideanCLMReal A)‖ ≤ 1 := by
  rw [← hA.isHermitian.cfc_exp_eq_exp_toEuclideanCLMReal c,
    norm_toEuclideanCLMReal]
  refine hA.isHermitian.specNorm_cfc_le zero_le_one fun x hx => ?_
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hx0 : 0 ≤ x := hA.spectrum_subset_Ici hx
  nlinarith

/-- Derivative of a functional-calculus exponential applied to a fixed
vector. -/
theorem _root_.Matrix.IsHermitian.hasDerivAt_toLp_cfc_exp_neg_mulVec {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (-r * x)) A *ᵥ b))
      (-toEuclideanCLMReal A
        (WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (-s * x)) A *ᵥ b))) s := by
  have h := hasDerivAt_exp_neg_smul (toEuclideanCLMReal A) s
  have happ := h.clm_apply (hasDerivAt_const s (WithLp.toLp 2 b))
  convert happ using 1 <;> try rfl
  · funext r
    exact hA.toLp_cfc_exp_mulVec (-r) b
  · simp only [map_zero, add_zero, mul_apply_eq_comp, neg_apply]
    rw [hA.toLp_cfc_exp_mulVec]

/-- **Duhamel estimate for an exponential approximation.**  If
`g = A *ᵥ u + u'` along a differentiable curve and the exponential curve starts
at the same vector, then the error at time `t` is at most `t` times a uniform
bound for `g`. -/
theorem _root_.Matrix.PosSemidef.norm_toLp_cfc_exp_neg_mulVec_sub_le_mul_of_hasDerivAt
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) (u g : ℝ → n → 𝕜) {C t : ℝ}
    (hu : ∀ s, HasDerivAt (fun r : ℝ => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (g s - A *ᵥ u s)) s)
    (hg : Continuous (fun s => WithLp.toLp 2 (g s))) (hu0 : u 0 = b)
    (hC : ∀ s ∈ Set.Icc 0 t, ‖WithLp.toLp 2 (g s)‖ ≤ C) (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (-t * x)) A *ᵥ b - u t)‖ ≤ C * t := by
  let E : ℝ → n → 𝕜 := fun r =>
    cfc (fun x : ℝ => Real.exp (-r * x)) A *ᵥ b - u r
  let G : ℝ → EuclideanSpace 𝕜 n := fun s => WithLp.toLp 2 (g s)
  have he (s : ℝ) : HasDerivAt (fun r : ℝ => WithLp.toLp 2 (E r))
      (-toEuclideanCLMReal A (WithLp.toLp 2 (E s)) - G s) s := by
    have h := (hA.isHermitian.hasDerivAt_toLp_cfc_exp_neg_mulVec b s).sub (hu s)
    convert h using 1 <;> try rfl
    simp only [E, G, WithLp.toLp_sub, toEuclideanCLMReal_toLp, map_sub]
    abel
  have he0 : WithLp.toLp 2 (E 0) = 0 := by
    dsimp [E]
    rw [hu0]
    have hf : (fun x : ℝ => Real.exp (-(0 : ℝ) * x)) = (1 : ℝ → ℝ) := by
      funext x
      simp
    rw [hf, cfc_one ℝ A, Matrix.one_mulVec, sub_self]
  exact norm_le_mul_of_hasDerivAt (toEuclideanCLMReal A) (fun r => WithLp.toLp 2 (E r)) G
    he hg he0 (fun c hc => hA.norm_exp_smul_toEuclideanCLMReal_le_one hc) hC ht

end MatrixBridge

end NLAlib
