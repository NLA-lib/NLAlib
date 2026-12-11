/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.HermitianCalculus
public import NLAlib.Matrix.Functions.Polynomial
public import NLAlib.Matrix.Functions.Exponential

/-!
# Functional-calculus and polynomial bridges for DGK exponential optimality

This module collects the matrix identities needed to move between scalar functional
calculus, real matrix polynomials, invariant frames, and Euclidean vector norms.
In particular, an invariant frame `A * Q = Q * T` between Hermitian matrices intertwines
every continuous functional calculus, and an orthonormal such frame preserves the norm of
`f(A)b - p(A)b`. The file also contains the negative-exponential semigroup and contraction bounds
used in Duhamel estimates, and composition of the calculus with real scalar
multiplication.

The results are finite-dimensional and hold over any `RCLike` scalar field.

## Main results

* `Matrix.IsHermitian.cfc_mul_eq_mul_cfc_of_mul_eq`
* `Matrix.IsHermitian.norm_toLp_cfc_mulVec_le`
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder NNReal
open Polynomial

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n r : Type*} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r]

/-- Functional calculus intertwines an invariant rectangular frame. -/
theorem _root_.Matrix.IsHermitian.cfc_mul_eq_mul_cfc_of_mul_eq {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {T : Matrix r r 𝕜} (hT : T.IsHermitian) {Q : Matrix n r 𝕜}
    (hAQ : A * Q = Q * T) (f : ℝ → ℝ) : cfc f A * Q = Q * cfc f T := by
  obtain ⟨p, hpA, hpT⟩ := exists_eval_eq_of_mem_spectrum A T f
  rw [hA.cfc_eq_aeval_of_forall_eval_eq hpA, hT.cfc_eq_aeval_of_forall_eval_eq hpT,
    aeval_mul_eq_mul_aeval_of_mul_eq_mul hAQ p]

/-- A spectral bound for a function of a Hermitian matrix gives the same bound after
applying it to a vector. -/
theorem _root_.Matrix.IsHermitian.norm_toLp_cfc_mulVec_le {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ spectrum ℝ A, |f x| ≤ c) (b : n → 𝕜) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ b)‖ ≤ c * ‖WithLp.toLp 2 b‖ := by
  exact (norm_toLp_mulVec_le _ b).trans
    (mul_le_mul_of_nonneg_right (hA.specNorm_cfc_le hc hf) (norm_nonneg _))

/-- Positive semidefinite matrices have contractive negative-time spectral exponentials. -/
theorem _root_.Matrix.PosSemidef.specNorm_cfc_exp_neg_le_one {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    specNorm (cfc (fun x => Real.exp (-s * x)) A) ≤ 1 := by
  refine hA.isHermitian.specNorm_cfc_le zero_le_one fun x hx => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hs (hA.spectrum_subset_Ici hx))

/-- The spectral exponential of a positive semidefinite matrix does not increase Euclidean
vector norms for nonnegative time. -/
theorem _root_.Matrix.PosSemidef.norm_toLp_cfc_exp_neg_mulVec_le {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) (b : n → 𝕜) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-s * x)) A *ᵥ b)‖ ≤
      ‖WithLp.toLp 2 b‖ := by
  calc
    _ ≤ specNorm (cfc (fun x => Real.exp (-s * x)) A) * ‖WithLp.toLp 2 b‖ :=
      norm_toLp_mulVec_le _ b
    _ ≤ 1 * ‖WithLp.toLp 2 b‖ :=
      mul_le_mul_of_nonneg_right (hA.specNorm_cfc_exp_neg_le_one hs) (norm_nonneg _)
    _ = _ := one_mul _

/-- The spectral exponential at time zero is the identity matrix. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_neg_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    cfc (fun x => Real.exp (-(0 : ℝ) * x)) A = 1 := by
  simpa using cfc_const_one ℝ A hA.isSelfAdjoint

/-- The spectral exponential at time zero fixes every vector. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_neg_zero_mulVec {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (b : n → 𝕜) :
    cfc (fun x => Real.exp (-(0 : ℝ) * x)) A *ᵥ b = b := by
  rw [hA.cfc_exp_neg_zero, Matrix.one_mulVec]


/-- Subtracting a matrix polynomial is the functional calculus of the scalar difference. -/
theorem _root_.Matrix.IsHermitian.cfc_sub_aeval {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (p : ℝ[X]) : cfc (fun x => f x - p.eval x) A = cfc f A - aeval A p := by
  rw [cfc_sub f p.eval A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_polynomial p A hA.isSelfAdjoint]

/-- A scalar spectral approximation bound controls the corresponding matrix-polynomial
vector approximation error. -/
theorem _root_.Matrix.IsHermitian.norm_toLp_cfc_mulVec_sub_aeval_mulVec_le
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ} {p : ℝ[X]} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ spectrum ℝ A, |f x - p.eval x| ≤ c) (b : n → 𝕜) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ b - aeval A p *ᵥ b)‖ ≤ c * ‖WithLp.toLp 2 b‖ := by
  rw [← Matrix.sub_mulVec, ← hA.cfc_sub_aeval]
  exact hA.norm_toLp_cfc_mulVec_le hc hf b

/-- Multiplication by the underlying matrix is the functional calculus of multiplication
by the identity scalar function. -/
theorem _root_.Matrix.IsHermitian.cfc_id_mul_eval {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : ℝ[X]) : cfc (fun x => x * p.eval x) A = A * aeval A p := by
  rw [cfc_mul (fun x : ℝ => x) p.eval A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_polynomial p A hA.isSelfAdjoint]

/-- Scalar multiplication of a matrix polynomial is the functional calculus of scalar
multiplication of its scalar polynomial. -/
theorem _root_.Matrix.IsHermitian.cfc_const_mul_eval {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (c : ℝ) (p : ℝ[X]) : cfc (fun x => c * p.eval x) A = c • aeval A p := by
  rw [cfc_const_mul c p.eval A (A.finite_real_spectrum.continuousOn _),
    cfc_polynomial p A hA.isSelfAdjoint]

/-- The defect operator `A * p(A) + c • p(A)` is the functional calculus of
`x * p(x) + c * p(x)`. -/
theorem _root_.Matrix.IsHermitian.cfc_id_mul_eval_add_const_mul_eval
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) (p : ℝ[X]) :
    cfc (fun x => x * p.eval x + c * p.eval x) A = A * aeval A p + c • aeval A p := by
  rw [cfc_add A (fun x => x * p.eval x) (fun x => c * p.eval x)
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    hA.cfc_id_mul_eval, hA.cfc_const_mul_eval]

/-- Functional calculus on an invariant frame, applied to an arbitrary coordinate vector. -/
theorem _root_.Matrix.IsHermitian.cfc_mulVec_mulVec_eq_mulVec_cfc_mulVec
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {T : Matrix r r 𝕜} (hT : T.IsHermitian)
    {Q : Matrix n r 𝕜} (hAQ : A * Q = Q * T) (f : ℝ → ℝ) (x : r → 𝕜) :
    cfc f A *ᵥ (Q *ᵥ x) = Q *ᵥ (cfc f T *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, hA.cfc_mul_eq_mul_cfc_of_mul_eq hT hAQ,
    ← Matrix.mulVec_mulVec]

/-- Matrix polynomials on an invariant frame, applied to an arbitrary coordinate vector. -/
theorem aeval_mulVec_mulVec_eq_mulVec_aeval_mulVec {A : Matrix n n 𝕜} {T : Matrix r r 𝕜}
    {Q : Matrix n r 𝕜} (hAQ : A * Q = Q * T) (p : ℝ[X]) (x : r → 𝕜) :
    aeval A p *ᵥ (Q *ᵥ x) = Q *ᵥ (aeval T p *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, aeval_mul_eq_mul_aeval_of_mul_eq_mul hAQ,
    ← Matrix.mulVec_mulVec]

/-- An orthonormal invariant frame exactly transfers a scalar-polynomial vector defect,
including its Euclidean norm. -/
theorem HasOrthonormalCols.norm_toLp_cfc_mulVec_sub_aeval_mulVec_eq
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} {Q : Matrix n r 𝕜}
    (hQ : HasOrthonormalCols Q) (hA : A.IsHermitian) (hT : T.IsHermitian)
    (hAQ : A * Q = Q * T) (f : ℝ → ℝ) (p : ℝ[X]) (β : ℝ) (x : r → 𝕜) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ ((β : 𝕜) • (Q *ᵥ x)) -
      aeval A p *ᵥ ((β : 𝕜) • (Q *ᵥ x)))‖ =
      |β| * ‖WithLp.toLp 2 (cfc f T *ᵥ x - aeval T p *ᵥ x)‖ := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
    hA.cfc_mulVec_mulVec_eq_mulVec_cfc_mulVec hT hAQ,
    aeval_mulVec_mulVec_eq_mulVec_aeval_mulVec hAQ, ← smul_sub, ← Matrix.mulVec_sub,
    WithLp.toLp_smul, norm_smul, hQ.norm_toLp_mulVec, RCLike.norm_ofReal]

/-- Negative spectral exponentials of a Hermitian matrix form a semigroup. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_neg_add {A : Matrix n n 𝕜}
    (_hA : A.IsHermitian) (s u : ℝ) :
    cfc (fun x => Real.exp (-(s + u) * x)) A =
      cfc (fun x => Real.exp (-s * x)) A * cfc (fun x => Real.exp (-u * x)) A := by
  calc
    cfc (fun x => Real.exp (-(s + u) * x)) A =
        cfc (fun x => Real.exp (-s * x) * Real.exp (-u * x)) A := by
      apply cfc_congr
      intro x _
      change Real.exp (-(s + u) * x) = Real.exp (-s * x) * Real.exp (-u * x)
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)

/-- Vector form of the semigroup law for negative spectral exponentials. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_neg_add_mulVec {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (s u : ℝ) (b : n → 𝕜) :
    cfc (fun x => Real.exp (-(s + u) * x)) A *ᵥ b =
      cfc (fun x => Real.exp (-s * x)) A *ᵥ
        (cfc (fun x => Real.exp (-u * x)) A *ᵥ b) := by
  rw [hA.cfc_exp_neg_add, ← Matrix.mulVec_mulVec]

/-- Functional calculus on a real scalar multiple is composition with scalar multiplication. -/
theorem _root_.Matrix.IsHermitian.cfc_real_smul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc f (c • A) = cfc (f ∘ (c * ·)) A := by
  exact (cfc_comp_const_mul c f A ((A.finite_real_spectrum.image _).continuousOn _)
    hA.isSelfAdjoint).symm

/-- The scalar exponential is contractive on a positive semidefinite matrix at every
nonpositive scalar coefficient. -/
theorem _root_.Matrix.PosSemidef.specNorm_cfc_exp_le_one_of_nonpos {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {c : ℝ} (hc : c ≤ 0) :
    specNorm (cfc (fun x => Real.exp (c * x)) A) ≤ 1 := by
  refine hA.isHermitian.specNorm_cfc_le zero_le_one fun x hx => ?_
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hx0 : 0 ≤ x := hA.spectrum_subset_Ici hx
  nlinarith

/-- Vector contraction for positive semidefinite exponentials at nonpositive coefficients. -/
theorem _root_.Matrix.PosSemidef.norm_toLp_cfc_exp_mulVec_le_of_nonpos
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ} (hc : c ≤ 0) (b : n → 𝕜) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (c * x)) A *ᵥ b)‖ ≤
      ‖WithLp.toLp 2 b‖ := by
  calc
    _ ≤ specNorm (cfc (fun x => Real.exp (c * x)) A) * ‖WithLp.toLp 2 b‖ :=
      norm_toLp_mulVec_le _ b
    _ ≤ 1 * ‖WithLp.toLp 2 b‖ :=
      mul_le_mul_of_nonneg_right (hA.specNorm_cfc_exp_le_one_of_nonpos hc) (norm_nonneg _)
    _ = _ := one_mul _

/-- Specialized composition rule for spectral exponentials of real scalar multiples. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_real_smul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    cfc Real.exp (c • A) = cfc (fun x => Real.exp (c * x)) A := by
  exact hA.cfc_real_smul c Real.exp

/-- Scalar transfer of functional calculus across an invariant frame. -/
theorem _root_.Matrix.IsHermitian.cfc_mulVec_smul_mulVec {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {T : Matrix r r 𝕜} (hT : T.IsHermitian)
    {Q : Matrix n r 𝕜} (hAQ : A * Q = Q * T) (f : ℝ → ℝ) (β : ℝ) (x : r → 𝕜) :
    cfc f A *ᵥ ((β : 𝕜) • (Q *ᵥ x)) =
      (β : 𝕜) • (Q *ᵥ (cfc f T *ᵥ x)) := by
  rw [Matrix.mulVec_smul, hA.cfc_mulVec_mulVec_eq_mulVec_cfc_mulVec hT hAQ]

/-- Scalar transfer of a negative spectral exponential across an invariant frame. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_neg_mulVec_smul_mulVec {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {T : Matrix r r 𝕜} (hT : T.IsHermitian)
    {Q : Matrix n r 𝕜} (hAQ : A * Q = Q * T) (s β : ℝ) (x : r → 𝕜) :
    cfc (fun y => Real.exp (-s * y)) A *ᵥ ((β : 𝕜) • (Q *ᵥ x)) =
      (β : 𝕜) • (Q *ᵥ (cfc (fun y => Real.exp (-s * y)) T *ᵥ x)) := by
  exact hA.cfc_mulVec_smul_mulVec hT hAQ _ β x

/-- Scalar transfer of matrix polynomials across an invariant frame. -/
theorem aeval_mulVec_smul_mulVec {A : Matrix n n 𝕜} {T : Matrix r r 𝕜}
    {Q : Matrix n r 𝕜} (hAQ : A * Q = Q * T) (p : ℝ[X]) (β : ℝ) (x : r → 𝕜) :
    aeval A p *ᵥ ((β : 𝕜) • (Q *ᵥ x)) =
      (β : 𝕜) • (Q *ᵥ (aeval T p *ᵥ x)) := by
  rw [Matrix.mulVec_smul, aeval_mulVec_mulVec_eq_mulVec_aeval_mulVec hAQ]

/-- An orthonormal invariant frame preserves a functional-calculus/polynomial vector defect. -/
theorem HasOrthonormalCols.norm_toLp_cfc_mulVec_sub_aeval_mulVec_mulVec_eq
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} {Q : Matrix n r 𝕜}
    (hQ : HasOrthonormalCols Q) (hA : A.IsHermitian) (hT : T.IsHermitian)
    (hAQ : A * Q = Q * T) (f : ℝ → ℝ) (p : ℝ[X]) (x : r → 𝕜) :
    ‖WithLp.toLp 2 (cfc f A *ᵥ (Q *ᵥ x) - aeval A p *ᵥ (Q *ᵥ x))‖ =
      ‖WithLp.toLp 2 (cfc f T *ᵥ x - aeval T p *ᵥ x)‖ := by
  rw [hA.cfc_mulVec_mulVec_eq_mulVec_cfc_mulVec hT hAQ,
    aeval_mulVec_mulVec_eq_mulVec_aeval_mulVec hAQ, ← Matrix.mulVec_sub,
    hQ.norm_toLp_mulVec]

open NormedSpace (exp)
open scoped Matrix.Norms.Operator

/-- CFC exponentials map to ordinary exponentials of Euclidean endomorphisms. -/
theorem _root_.Matrix.IsHermitian.toEuclideanCLM_cfc_exp {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
        (cfc (fun x : ℝ => Real.exp (c * x)) A) =
      exp (c • (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A) := by
  let e : Matrix n n 𝕜 ≃ₗ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
    (Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap
  have hf : Continuous ((Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) : Matrix n n 𝕜 →
      EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) := by
    exact LinearMap.continuous_of_finiteDimensional e.toLinearMap
  have h : (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
        (cfc (fun x : ℝ => Real.exp (c * x)) A) =
      exp ((c : 𝕜) • (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A) := by
    calc
      (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜))
          (cfc (fun x : ℝ => Real.exp (c * x)) A) =
          (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) (exp ((c : 𝕜) • A)) := by
        congr 1
        rw [← hA.exp_cfc (fun x : ℝ => c * x), cfc_const_mul_id c A hA.isSelfAdjoint]
        congr 1
        ext i j
        change c • A i j = (c : 𝕜) • A i j
        simpa only [smul_eq_mul] using
          (RCLike.real_smul_eq_coe_smul (K := 𝕜) c (A i j))
      _ = exp ((Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) ((c : 𝕜) • A)) :=
        NormedSpace.map_exp (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) hf ((c : 𝕜) • A)
      _ = exp ((c : 𝕜) • (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A) := by rw [map_smul]
  convert h using 1
  congr 1
  ext x i
  simp

/-- Applying a CFC exponential to a vector agrees with applying the ordinary Euclidean
operator exponential. -/
theorem _root_.Matrix.IsHermitian.toLp_cfc_exp_mulVec_eq_exp {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (c : ℝ) (b : n → 𝕜) :
    WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (c * x)) A *ᵥ b) =
      exp (c • (Matrix.toEuclideanCLM (n := n) (𝕜 := 𝕜)) A) (WithLp.toLp 2 b) := by
  rw [← Matrix.toEuclideanCLM_toLp, hA.toEuclideanCLM_cfc_exp]

end NLAlib
