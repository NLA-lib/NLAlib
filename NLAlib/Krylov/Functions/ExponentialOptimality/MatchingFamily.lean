/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.ForMathlib.Analysis.InnerProductSpace.PiL2
public import NLAlib.Matrix.Factorizations.Hessenberg
public import NLAlib.Matrix.Norms.Spectral
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Matching polynomial families on a finite Krylov basis

This file isolates the finite-dimensional linear algebra used in the matching-family step of
Druskin--Greenbaum--Knizhnerman. Polynomials are parameterized by their first `m` coefficients.
Consequently differentiability can be proved in coefficient space, without putting a topology on
the ring of polynomials.

## Main results

* `finPolynomial`
* `krylovVandermonde`
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial
open NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The polynomial whose coefficient of `X ^ j` is `c j`, for `j < m`. -/
noncomputable def finPolynomial {m : ℕ} (c : Fin m → 𝕜) : 𝕜[X] :=
  ∑ j : Fin m, Polynomial.monomial (j : ℕ) (c j)

/-- The finite Krylov matrix whose column `j` is `T ^ j` applied to `e`. -/
noncomputable def krylovVandermonde (T : Matrix n n 𝕜) (e : n → 𝕜) (m : ℕ) :
    Matrix n (Fin m) 𝕜 :=
  Matrix.of fun i j => (T ^ (j : ℕ) *ᵥ e) i

/-- Evaluation of a finitely supported polynomial on the Krylov vector is multiplication by the
finite Krylov matrix. -/
theorem aeval_finPolynomial_mulVec {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (c : Fin m → 𝕜) :
    Polynomial.aeval T (finPolynomial c) *ᵥ e = krylovVandermonde T e m *ᵥ c := by
  classical
  simp only [finPolynomial, map_sum, Polynomial.aeval_monomial,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  ext i
  simp [krylovVandermonde, Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]

/-- A finitely supported polynomial has degree strictly less than its number of coefficients. -/
theorem degree_finPolynomial_lt {m : ℕ} (c : Fin m → 𝕜) :
    (finPolynomial c).degree < m := by
  classical
  rw [finPolynomial]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j _
  exact (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.2 j.2)

/-- The triangular system defining the matching coefficients. -/
noncomputable def matchingCoeff {m : ℕ} (V : Matrix (Fin m) (Fin m) 𝕜)
    (y : ℝ → Fin m → 𝕜) (r : ℝ) : Fin m → 𝕜 :=
  V⁻¹ *ᵥ y r

/-- The derivative of a triangular solve is the solve applied to the derivative of its right-hand
side. -/
theorem hasDerivAt_matchingCoeff {m : ℕ} (V : Matrix (Fin m) (Fin m) 𝕜)
    (y y' : ℝ → Fin m → 𝕜) (r : ℝ)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' r i) r) :
    HasDerivAt (matchingCoeff V y) (matchingCoeff V y' r) r := by
  rw [hasDerivAt_pi]
  intro i
  simp only [matchingCoeff, Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hy j).const_mul (V⁻¹ i j)

/-- Multiplication by a fixed finite Krylov matrix is differentiable with the expected
derivative. -/
theorem hasDerivAt_krylovVandermonde_mulVec {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (c c' : ℝ → Fin m → 𝕜) (r : ℝ)
    (hc : ∀ j, HasDerivAt (fun s => c s j) (c' r j) r) :
    HasDerivAt (fun s => krylovVandermonde T e m *ᵥ c s)
      (krylovVandermonde T e m *ᵥ c' r) r := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hc j).const_mul (krylovVandermonde T e m i j)

/-- A square upper-triangular matrix with nonzero diagonal is invertible. -/
theorem isUnit_det_of_isUpperTriangular {m : ℕ} {V : Matrix (Fin m) (Fin m) 𝕜}
    (hV : V.IsUpperTriangular) (hdiag : ∀ i, V i i ≠ 0) : IsUnit V.det := by
  rw [Matrix.det_of_isUpperTriangular hV]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hdiag i)

/-- The coefficients returned by `matchingCoeff` solve `V c = y`. -/
theorem mulVec_matchingCoeff {m : ℕ} {V : Matrix (Fin m) (Fin m) 𝕜}
    (hV : IsUnit V.det) (y : Fin m → 𝕜) :
    V *ᵥ matchingCoeff V (fun _ => y) 0 = y := by
  rw [matchingCoeff, Matrix.mulVec_mulVec, V.mul_nonsing_inv hV, Matrix.one_mulVec]

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The coefficients returned by `matchingCoeff` solve the system at every time. -/
theorem mulVec_matchingCoeff_apply {m : ℕ} {V : Matrix (Fin m) (Fin m) 𝕜}
    (hV : IsUnit V.det) (y : ℝ → Fin m → 𝕜) (r : ℝ) :
    V *ᵥ matchingCoeff V y r = y r := by
  rw [matchingCoeff, Matrix.mulVec_mulVec, V.mul_nonsing_inv hV, Matrix.one_mulVec]

/-- The solution returned by `matchingCoeff` is unique. -/
theorem eq_matchingCoeff {m : ℕ} {V : Matrix (Fin m) (Fin m) 𝕜}
    (hV : IsUnit V.det) {y : Fin m → 𝕜} {c : Fin m → 𝕜} (hc : V *ᵥ c = y) :
    c = matchingCoeff V (fun _ => y) 0 := by
  rw [← hc, matchingCoeff, Matrix.mulVec_mulVec, V.nonsing_inv_mul hV, Matrix.one_mulVec]

variable {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜) (ρ : Fin m → n)

/-- The square leading system obtained by restricting a finite Krylov matrix to the rows `ρ`. -/
noncomputable def krylovHeadMatrix : Matrix (Fin m) (Fin m) 𝕜 :=
  (krylovVandermonde T e m).submatrix ρ id

/-- The polynomial family obtained by matching the values of `E` on the rows `ρ`. -/
noncomputable def matchingFamily (E : ℝ → n → 𝕜) (r : ℝ) : 𝕜[X] :=
  finPolynomial (matchingCoeff (krylovHeadMatrix T e ρ) (fun s i => E s (ρ i)) r)

/-- The derivative coefficients of `matchingFamily`, with respect to its time parameter. -/
noncomputable def matchingFamilyDerivCoeff (E' : ℝ → n → 𝕜) (r : ℝ) : Fin m → 𝕜 :=
  matchingCoeff (krylovHeadMatrix T e ρ) (fun s i => E' s (ρ i)) r

/-- Every polynomial in the matching family has fewer than `m` coefficients. -/
theorem degree_matchingFamily_lt (E : ℝ → n → 𝕜) (r : ℝ) :
    (matchingFamily T e ρ E r).degree < m :=
  degree_finPolynomial_lt _

/-- The matching polynomial really interpolates `E r` at every selected coordinate. -/
theorem aeval_matchingFamily_mulVec_apply (E : ℝ → n → 𝕜)
    (hV : IsUnit (krylovHeadMatrix T e ρ).det) (r : ℝ) (i : Fin m) :
    (Polynomial.aeval T (matchingFamily T e ρ E r) *ᵥ e) (ρ i) = E r (ρ i) := by
  rw [matchingFamily, aeval_finPolynomial_mulVec]
  exact congrFun (mulVec_matchingCoeff_apply hV (fun s i => E s (ρ i)) r) i

/-- If the right-hand side is differentiable coordinatewise, the polynomial coefficients and their
Krylov vector are differentiable. -/
theorem hasDerivAt_aeval_matchingFamily_mulVec (E E' : ℝ → n → 𝕜) (r : ℝ)
    (hE : ∀ i, HasDerivAt (fun s => E s (ρ i)) (E' r (ρ i)) r) :
    HasDerivAt (fun s => Polynomial.aeval T (matchingFamily T e ρ E s) *ᵥ e)
      (krylovVandermonde T e m *ᵥ matchingFamilyDerivCoeff T e ρ E' r) r := by
  have hc : HasDerivAt
      (matchingCoeff (krylovHeadMatrix T e ρ) (fun s i => E s (ρ i)))
      (matchingFamilyDerivCoeff T e ρ E' r) r :=
    hasDerivAt_matchingCoeff _ _ _ _ hE
  simp_rw [matchingFamily, aeval_finPolynomial_mulVec]
  exact hasDerivAt_krylovVandermonde_mulVec T e _ _ _ (hasDerivAt_pi.1 hc)

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The coefficient vector of the constant polynomial one, regarded as having `m` coefficients. -/
noncomputable def firstCoeff {m : ℕ} (hm : 0 < m) : Fin m → 𝕜 :=
  Pi.single ⟨0, hm⟩ 1

/-- The coefficient vector `firstCoeff` represents the constant polynomial one. -/
theorem finPolynomial_firstCoeff {m : ℕ} (hm : 0 < m) :
    finPolynomial (firstCoeff (𝕜 := 𝕜) hm) = 1 := by
  classical
  rw [finPolynomial, Finset.sum_eq_single ⟨0, hm⟩]
  · simp [firstCoeff]
  · intro b _ hb
    simp [firstCoeff, Pi.single_eq_of_ne hb]
  · simp

/-- Matching the initial Krylov vector forces the matching polynomial at time zero to be one. -/
theorem matchingFamily_zero {m : ℕ} (hm : 0 < m) (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E : ℝ → n → 𝕜) (hE : E 0 = e)
    (hV : IsUnit (krylovHeadMatrix T e ρ).det) :
    matchingFamily T e ρ E 0 = 1 := by
  have hc : krylovHeadMatrix T e ρ *ᵥ firstCoeff (𝕜 := 𝕜) hm = fun i => E 0 (ρ i) := by
    rw [firstCoeff, Matrix.mulVec_single_one]
    ext i
    simp [krylovHeadMatrix, krylovVandermonde, Matrix.col_apply, hE]
  have hu := eq_matchingCoeff hV hc
  have hu' : firstCoeff (𝕜 := 𝕜) hm = matchingCoeff (krylovHeadMatrix T e ρ)
      (fun s i => E s (ρ i)) 0 := by
    simpa only [matchingCoeff] using hu
  change finPolynomial (matchingCoeff (krylovHeadMatrix T e ρ)
    (fun s i => E s (ρ i)) 0) = 1
  rw [← hu']
  exact finPolynomial_firstCoeff hm

/-- A one-coordinate correction gives the entrywise norm comparison used in the matching-defect
estimate. Here `m` is the first index outside the matched initial segment. -/
theorem norm_toLp_le_norm_toLp_mulVec_add {N m : ℕ} (hm : m < N)
    (T : Matrix (Fin N) (Fin N) 𝕜) (d d' : Fin N → 𝕜) (a : 𝕜)
    (hlow : ∀ i : Fin N, (i : ℕ) < m → d' i = 0)
    (hmid : ∀ i : Fin N, (i : ℕ) = m → d' i = -(T *ᵥ d) i - a)
    (hhigh : ∀ i : Fin N, m < (i : ℕ) → d' i = -(T *ᵥ d) i) :
    ‖WithLp.toLp 2 d'‖ ≤ ‖WithLp.toLp 2 (T *ᵥ d)‖ + ‖a‖ := by
  classical
  let im : Fin N := ⟨m, hm⟩
  let correction : Fin N → 𝕜 := Pi.single im a
  have hpoint : ∀ i, ‖d' i‖ ≤ ‖(T *ᵥ d + correction) i‖ := by
    intro i
    rcases lt_trichotomy (i : ℕ) m with hi | hi | hi
    · rw [hlow i hi, norm_zero]
      exact norm_nonneg ((T *ᵥ d + correction) i)
    · have him : i = im := Fin.ext hi
      subst i
      rw [hmid im rfl]
      simp only [correction, Pi.add_apply, Pi.single_eq_same]
      have heq : -(T *ᵥ d) im - a = -((T *ᵥ d) im + a) := by abel
      rw [heq, norm_neg]
    · have hne : i ≠ im := by
        intro h
        rw [h] at hi
        exact (lt_irrefl m hi)
      rw [hhigh i hi]
      simp [correction, Pi.single_eq_of_ne hne, norm_neg]
  calc
    ‖WithLp.toLp 2 d'‖ ≤ ‖WithLp.toLp 2 (T *ᵥ d + correction)‖ :=
      EuclideanSpace.norm_toLp_le_norm_toLp hpoint
    _ ≤ ‖WithLp.toLp 2 (T *ᵥ d)‖ + ‖WithLp.toLp 2 correction‖ :=
      EuclideanSpace.norm_toLp_add_le _ _
    _ = ‖WithLp.toLp 2 (T *ᵥ d)‖ + ‖a‖ := by
      simp [correction]

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The matching-defect operator has the exact `2 * specNorm T` bound obtained from the
one-coordinate entry comparison. -/
theorem norm_toLp_mulVec_add_le {N m : ℕ} (hm : m < N)
    (T : Matrix (Fin N) (Fin N) 𝕜) (d d' : Fin N → 𝕜) (a : 𝕜)
    (hlow : ∀ i : Fin N, (i : ℕ) < m → d' i = 0)
    (hmid : ∀ i : Fin N, (i : ℕ) = m → d' i = -(T *ᵥ d) i - a)
    (hhigh : ∀ i : Fin N, m < (i : ℕ) → d' i = -(T *ᵥ d) i) :
    ‖WithLp.toLp 2 (T *ᵥ d + d')‖ ≤
      2 * specNorm T * ‖WithLp.toLp 2 d‖ + ‖a‖ := by
  have hd' := norm_toLp_le_norm_toLp_mulVec_add hm T d d' a hlow hmid hhigh
  have hTd := norm_toLp_mulVec_le T d
  calc
    ‖WithLp.toLp 2 (T *ᵥ d + d')‖ ≤ ‖WithLp.toLp 2 (T *ᵥ d)‖ + ‖WithLp.toLp 2 d'‖ :=
      EuclideanSpace.norm_toLp_add_le _ _
    _ ≤ (specNorm T * ‖WithLp.toLp 2 d‖) +
        ((specNorm T * ‖WithLp.toLp 2 d‖) + ‖a‖) := by linarith
    _ = 2 * specNorm T * ‖WithLp.toLp 2 d‖ + ‖a‖ := by ring

/-- Combined defect comparison: the one-coordinate correction is allowed to carry an additional
nonnegative factor of the comparison level `D`. -/
theorem norm_toLp_mulVec_add_le_of_le {N m : ℕ} (hm : m < N)
    (T : Matrix (Fin N) (Fin N) 𝕜) (d d' : Fin N → 𝕜) (a : 𝕜) (β D : ℝ)
    (hlow : ∀ i : Fin N, (i : ℕ) < m → d' i = 0)
    (hmid : ∀ i : Fin N, (i : ℕ) = m → d' i = -(T *ᵥ d) i - a)
    (hhigh : ∀ i : Fin N, m < (i : ℕ) → d' i = -(T *ᵥ d) i)
    (hd : ‖WithLp.toLp 2 d‖ ≤ D) (ha : ‖a‖ ≤ β * D) :
    ‖WithLp.toLp 2 (T *ᵥ d + d')‖ ≤ (2 * specNorm T + β) * D := by
  have hbase := norm_toLp_mulVec_add_le hm T d d' a hlow hmid hhigh
  have hcoef : 0 ≤ 2 * specNorm T := by positivity
  have hmul := mul_le_mul_of_nonneg_left hd hcoef
  calc
    ‖WithLp.toLp 2 (T *ᵥ d + d')‖ ≤
        2 * specNorm T * ‖WithLp.toLp 2 d‖ + ‖a‖ := hbase
    _ ≤ 2 * specNorm T * D + β * D := add_le_add hmul ha
    _ = (2 * specNorm T + β) * D := by ring

/-- A tridiagonal Krylov walk with nonzero subdiagonal entries has a nonzero entry on the leading
edge. The support hypothesis is precisely the walk-counting statement proved separately. -/
theorem pow_apply_leading_ne_zero {N : ℕ} [NeZero N] {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T)
    (hsupp : ∀ (p : ℕ) (i : Fin N), p < (i : ℕ) → (T ^ p) i 0 = 0)
    (hsub : ∀ (j : ℕ) (hj : j + 1 < N),
      T ⟨j + 1, hj⟩ ⟨j, by omega⟩ ≠ 0) :
    ∀ (j : ℕ) (hj : j < N), (T ^ j) ⟨j, hj⟩ 0 ≠ 0 := by
  intro j
  induction j with
  | zero =>
      intro hj
      simp
  | succ j ih =>
      intro hj
      let prev : Fin N := ⟨j, by omega⟩
      let next : Fin N := ⟨j + 1, hj⟩
      change (T ^ (j + 1)) next 0 ≠ 0
      rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_eq_single prev]
      · exact mul_ne_zero (hsub j hj) (ih (by omega))
      · intro b _ hb
        have hbv : (b : ℕ) ≠ j := by
          intro h
          apply hb
          exact Fin.ext h
        rcases lt_or_gt_of_ne hbv with hbj | hjb
        · rw [hT next b (Or.inr (by dsimp [next]; omega)), zero_mul]
        · rw [hsupp j b hjb, mul_zero]
      · simp

/-- The leading Krylov system is invertible for an unreduced tridiagonal matrix. -/
theorem isUnit_det_krylovHeadMatrix_castLE {N m : ℕ} [NeZero N]
    (hmn : m ≤ N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T)
    (hsupp : ∀ (p : ℕ) (i : Fin N), p < (i : ℕ) → (T ^ p) i 0 = 0)
    (hsub : ∀ (j : ℕ) (hj : j + 1 < N),
      T ⟨j + 1, hj⟩ ⟨j, by omega⟩ ≠ 0) :
    IsUnit (krylovHeadMatrix T (Pi.single 0 1) (Fin.castLE hmn)).det := by
  apply isUnit_det_of_isUpperTriangular
  · intro i j hji
    simpa only [krylovHeadMatrix, krylovVandermonde, Matrix.submatrix_apply, Matrix.of_apply,
      id_eq, Matrix.mulVec_single_one, Matrix.col_apply] using
      hsupp (j : ℕ) (Fin.castLE hmn i) (by simpa using hji)
  · intro i
    have hi : (i : ℕ) < N := lt_of_lt_of_le i.2 hmn
    have hidx : Fin.castLE hmn i = (⟨(i : ℕ), hi⟩ : Fin N) := Fin.ext rfl
    simp only [krylovHeadMatrix, krylovVandermonde, Matrix.submatrix_apply, Matrix.of_apply,
      id_eq, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [hidx]
    exact pow_apply_leading_ne_zero hT hsupp hsub (i : ℕ) hi

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open NLAlib

/-- Tridiagonal entry comparison in support form. If `d` agrees with `E` from `m` onward and
`d' = -T E` there, while both vanish below `m`, the defect operator obeys DGK's norm estimate. -/
theorem norm_toLp_mulVec_add_le_tridiagonal {N m : ℕ} (hm0 : 0 < m) (hm : m < N)
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T)
    (E d d' : Fin N → 𝕜)
    (hdlow : ∀ i : Fin N, (i : ℕ) < m → d i = 0)
    (hdtail : ∀ i : Fin N, m ≤ (i : ℕ) → d i = E i)
    (hd'low : ∀ i : Fin N, (i : ℕ) < m → d' i = 0)
    (hd'tail : ∀ i : Fin N, m ≤ (i : ℕ) → d' i = -(T *ᵥ E) i) :
    ‖WithLp.toLp 2 (T *ᵥ d + d')‖ ≤
      2 * specNorm T * ‖WithLp.toLp 2 d‖ +
        ‖T ⟨m, hm⟩ ⟨m - 1, by omega⟩ * E ⟨m - 1, by omega⟩‖ := by
  classical
  let im : Fin N := ⟨m, hm⟩
  let prev : Fin N := ⟨m - 1, by omega⟩
  let δ : Fin N → 𝕜 := E - d
  have hδtail : ∀ j : Fin N, m ≤ (j : ℕ) → δ j = 0 := by
    intro j hj
    simp [δ, hdtail j hj]
  have hδprev : δ prev = E prev := by
    have hp : (prev : ℕ) < m := by dsimp [prev]; omega
    simp [δ, hdlow prev hp]
  have hmidδ : (T *ᵥ δ) im = T im prev * E prev := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single prev]
    · rw [hδprev]
    · intro j _ hjp
      by_cases hj : m ≤ (j : ℕ)
      · rw [hδtail j hj, mul_zero]
      · have hjprev : (j : ℕ) ≠ m - 1 := by
          intro h
          apply hjp
          apply Fin.ext
          simpa [prev] using h
        rw [hT im j (Or.inr (by dsimp [im]; omega)), zero_mul]
    · simp
  apply norm_toLp_mulVec_add_le hm T d d' (T im prev * E prev) hd'low
  · intro i hi
    have him : i = im := Fin.ext hi
    subst i
    rw [hd'tail im le_rfl]
    have hmat : (T *ᵥ δ) im = (T *ᵥ E) im - (T *ᵥ d) im := by
      simp [δ, Matrix.mulVec_sub]
    rw [hmidδ] at hmat
    linear_combination hmat
  · intro i hi
    rw [hd'tail i (Nat.le_of_lt hi)]
    have hzero : (T *ᵥ δ) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : m ≤ (j : ℕ)
      · rw [hδtail j hj, mul_zero]
      · rw [hT i j (Or.inr (by omega)), zero_mul]
    have hmat : (T *ᵥ δ) i = (T *ᵥ E) i - (T *ᵥ d) i := by
      simp [δ, Matrix.mulVec_sub]
    rw [hzero] at hmat
    linear_combination hmat

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Evaluation of a real finitely supported polynomial in a matrix over `𝕜`, with the
coefficients cast into `𝕜`. -/
theorem aeval_finPolynomial_real_mulVec {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (c : Fin m → ℝ) :
    Polynomial.aeval T (finPolynomial c) *ᵥ e =
      krylovVandermonde T e m *ᵥ (fun j => (c j : 𝕜)) := by
  classical
  simp only [finPolynomial, map_sum, Polynomial.aeval_monomial,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec]
  ext i
  simp [krylovVandermonde, Matrix.mulVec, dotProduct, mul_comm]

/-- The matching family with real polynomial coefficients, suitable for the real-polynomial
approximation defect. -/
noncomputable def realMatchingFamily {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → Fin m → ℝ) (r : ℝ) : ℝ[X] :=
  finPolynomial (matchingCoeff V y r)

/-- A real matching polynomial has fewer than `m` coefficients. -/
theorem degree_realMatchingFamily_lt {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → Fin m → ℝ) (r : ℝ) :
    (realMatchingFamily V y r).degree < m :=
  degree_finPolynomial_lt _

/-- Casting a real matching polynomial into `𝕜` preserves the interpolation property. -/
theorem aeval_realMatchingFamily_mulVec_apply {m : ℕ}
    (T : Matrix n n 𝕜) (e : n → 𝕜) (ρ : Fin m → n)
    (V : Matrix (Fin m) (Fin m) ℝ)
    (hV : krylovHeadMatrix T e ρ = V.map (fun x => (x : 𝕜)))
    (hVunit : IsUnit V.det) (y : ℝ → Fin m → ℝ) (E : ℝ → n → 𝕜)
    (hE : ∀ r i, E r (ρ i) = (y r i : 𝕜)) (r : ℝ) (i : Fin m) :
    (Polynomial.aeval T (realMatchingFamily V y r) *ᵥ e) (ρ i) = E r (ρ i) := by
  rw [realMatchingFamily, aeval_finPolynomial_real_mulVec, hE r i]
  change ((krylovHeadMatrix T e ρ) *ᵥ
    (fun j => ((matchingCoeff V y r j : ℝ) : 𝕜))) i = (y r i : 𝕜)
  rw [hV]
  have hc := congrFun (mulVec_matchingCoeff_apply hVunit y r) i
  simp only [Matrix.mulVec, dotProduct] at hc ⊢
  simp only [Matrix.map_apply, ← RCLike.ofReal_mul, ← RCLike.ofReal_sum]
  rw [hc]

/-- The coefficients of a real matching polynomial are differentiable whenever the selected
right-hand-side data are differentiable. -/
theorem hasDerivAt_realMatchingFamily_coeff {m : ℕ} (V : Matrix (Fin m) (Fin m) ℝ)
    (y y' : ℝ → Fin m → ℝ) (r : ℝ)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' r i) r) :
    HasDerivAt (matchingCoeff V y) (matchingCoeff V y' r) r :=
  hasDerivAt_matchingCoeff V y y' r hy

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Triangular solves depend continuously on their right-hand-side data. -/
theorem continuous_matchingCoeff {m : ℕ} (V : Matrix (Fin m) (Fin m) 𝕜)
    (y : ℝ → Fin m → 𝕜) (hy : Continuous y) : Continuous (matchingCoeff V y) := by
  apply continuous_pi
  intro i
  simp only [matchingCoeff, Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hy).const_mul (V⁻¹ i j)

/-- A fixed Krylov matrix acts continuously on a coefficient curve. -/
theorem continuous_krylovVandermonde_mulVec {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (c : ℝ → Fin m → 𝕜) (hc : Continuous c) :
    Continuous (fun r => krylovVandermonde T e m *ᵥ c r) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hc).const_mul (krylovVandermonde T e m i j)

omit [DecidableEq n] in
/-- A fixed matrix acts continuously on a vector curve. -/
theorem continuous_fixed_mulVec (T : Matrix n n 𝕜) (v : ℝ → n → 𝕜) (hv : Continuous v) :
    Continuous (fun r => T *ᵥ v r) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hv).const_mul (T i j)

/-- The evaluated matching family is continuous whenever its target curve is continuous. -/
theorem continuous_aeval_matchingFamily_mulVec {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E : ℝ → n → 𝕜) (hE : Continuous E) :
    Continuous (fun r => Polynomial.aeval T (matchingFamily T e ρ E r) *ᵥ e) := by
  have hy : Continuous (fun r i => E r (ρ i)) :=
    continuous_pi fun i => (continuous_apply (ρ i)).comp hE
  have hc := continuous_matchingCoeff (krylovHeadMatrix T e ρ) _ hy
  simp_rw [matchingFamily, aeval_finPolynomial_mulVec]
  exact continuous_krylovVandermonde_mulVec T e _ hc

/-- The matching-polynomial defect operator is continuous whenever both the target and its
derivative curve are continuous. -/
theorem continuous_toLp_matching_operator {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E E' : ℝ → n → 𝕜) (hE : Continuous E) (hE' : Continuous E') :
    Continuous (fun r => WithLp.toLp 2
      (T *ᵥ (Polynomial.aeval T (matchingFamily T e ρ E r) *ᵥ e) +
        krylovVandermonde T e m *ᵥ matchingFamilyDerivCoeff T e ρ E' r)) := by
  have hp := continuous_aeval_matchingFamily_mulVec T e ρ E hE
  have hy : Continuous (fun r i => E' r (ρ i)) :=
    continuous_pi fun i => (continuous_apply (ρ i)).comp hE'
  have hc := continuous_matchingCoeff (krylovHeadMatrix T e ρ) _ hy
  have hq := continuous_krylovVandermonde_mulVec T e _ hc
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_fixed_mulVec T _ hp).add hq)

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The polynomial whose coefficients solve for the derivative of the selected target data. -/
noncomputable def matchingFamilyDerivative {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E' : ℝ → n → 𝕜) (r : ℝ) : 𝕜[X] :=
  finPolynomial (matchingFamilyDerivCoeff T e ρ E' r)

/-- The derivative polynomial has the same degree bound as the matching polynomial. -/
theorem degree_matchingFamilyDerivative_lt {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E' : ℝ → n → 𝕜) (r : ℝ) :
    (matchingFamilyDerivative T e ρ E' r).degree < m :=
  degree_finPolynomial_lt _

/-- Evaluation of the derivative polynomial is the derivative Krylov-vector expression. -/
theorem aeval_matchingFamilyDerivative_mulVec {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E' : ℝ → n → 𝕜) (r : ℝ) :
    Polynomial.aeval T (matchingFamilyDerivative T e ρ E' r) *ᵥ e =
      krylovVandermonde T e m *ᵥ matchingFamilyDerivCoeff T e ρ E' r := by
  rw [matchingFamilyDerivative, aeval_finPolynomial_mulVec]

/-- The matching coefficients give differentiable polynomial evaluations on any fixed matrix.
This form is useful when the matching system is built on a full matrix but evaluated on a
leading block. -/
theorem hasDerivAt_aeval_finPolynomial_matchingCoeff {m : ℕ}
    (V : Matrix (Fin m) (Fin m) 𝕜) (y y' : ℝ → Fin m → 𝕜) (r : ℝ)
    (M : Matrix n n 𝕜) (e : n → 𝕜)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' r i) r) :
    HasDerivAt (fun s => Polynomial.aeval M (finPolynomial (matchingCoeff V y s)) *ᵥ e)
      (Polynomial.aeval M (finPolynomial (matchingCoeff V y' r)) *ᵥ e) r := by
  have hc := hasDerivAt_matchingCoeff V y y' r hy
  have he := hasDerivAt_krylovVandermonde_mulVec M e _ _ _
    (hasDerivAt_pi.1 hc)
  simpa only [aeval_finPolynomial_mulVec, matchingCoeff] using he

/-- Polynomial evaluations of continuously varying matching coefficients are continuous on any
fixed matrix. -/
theorem continuous_aeval_finPolynomial_matchingCoeff {m : ℕ}
    (V : Matrix (Fin m) (Fin m) 𝕜) (y : ℝ → Fin m → 𝕜) (hy : Continuous y)
    (M : Matrix n n 𝕜) (e : n → 𝕜) :
    Continuous (fun s => Polynomial.aeval M (finPolynomial (matchingCoeff V y s)) *ᵥ e) := by
  have hc := continuous_matchingCoeff V y hy
  simp_rw [aeval_finPolynomial_mulVec]
  exact continuous_krylovVandermonde_mulVec M e _ hc

/-- The `WithLp` form of continuity for evaluations of matching coefficients. -/
theorem continuous_toLp_aeval_finPolynomial_matchingCoeff {m : ℕ}
    (V : Matrix (Fin m) (Fin m) 𝕜) (y : ℝ → Fin m → 𝕜) (hy : Continuous y)
    (M : Matrix n n 𝕜) (e : n → 𝕜) :
    Continuous (fun s => WithLp.toLp 2
      (Polynomial.aeval M (finPolynomial (matchingCoeff V y s)) *ᵥ e)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_aeval_finPolynomial_matchingCoeff V y hy M e)

end NLAlib
