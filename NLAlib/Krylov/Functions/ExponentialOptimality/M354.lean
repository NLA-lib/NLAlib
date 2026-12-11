/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.LeadingBlock
public import NLAlib.Krylov.Functions.Quadrature
public import NLAlib.Krylov.Functions.ExponentialOptimality.ShiftReduction
public import NLAlib.Krylov.Functions.ExponentialOptimality.GrowingDuhamel
public import NLAlib.Krylov.Functions.ExponentialOptimality.NonnegExp
public import NLAlib.Krylov.Processes.LanczosPolynomials
public import NLAlib.Polynomial.Orthogonal.Zeros

/-!
# Orthogonal polynomial comparisons for Jacobi matrices

Relate leading Jacobi blocks and spectral measures to polynomial matching.

## Main results

* `dotProduct_aeval_orthogonalPolynomial_exp_nonneg`
* `isMomentPosDef_spectralMeasure_filter_sub`
-/

open Filter MeasureTheory NormedSpace Polynomial
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

@[expose] public section

namespace NLAlib

open NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A orthogonal-polynomial coordinate of a full Krylov exponential is nonnegative.
This is the finite-dimensional form of positivity of a first-column Jacobi exponential. -/
theorem dotProduct_aeval_orthogonalPolynomial_exp_nonneg
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (y : n → ℝ)
    {j : ℕ} (hj : j < krylovGrade A y) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (aeval A (orthogonalPolynomial (spectralMeasure A y) j) *ᵥ y) ⬝ᵥ
      (exp (s • A) *ᵥ y) := by
  let q := krylovGrade A y - 1
  have hq : q + 1 = krylovGrade A y := by omega
  let jj : Fin (q + 1) := ⟨j, by omega⟩
  let Q := lanczosMatrix A y (q + 1)
  let T := lanczosTridiagonalReal A y (q + 1)
  let p := orthogonalPolynomial (spectralMeasure A y) j
  let z := aeval A p *ᵥ y
  let N := ‖WithLp.toLp 2 z‖
  have hpdeg : p.degree < krylovGrade A y := by
    rw [degree_orthogonalPolynomial]
    exact_mod_cast hj
  have hz0 : z ≠ 0 := by
    exact aeval_mulVec_ne_zero_of_degree_lt_krylovGrade
      (monic_orthogonalPolynomial _ _).ne_zero hpdeg
  have hN : 0 < N := norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hz0)
  have hQ : HasOrthonormalCols Q :=
    hA.isHermitian.hasOrthonormalCols_lanczosMatrix y hq.le
  have hcol : Q.col jj = (N⁻¹ : ℝ) • z := by
    dsimp only [Q, jj, N, z, p]
    rw [hA.isHermitian.lanczosMatrix_eq_arnoldiMatrix]
    exact hA.isHermitian.arnoldiMatrix_col_eq_smul_aeval_orthogonalPolynomial_mulVec y jj
  have hz : z = N • (Q *ᵥ Pi.single jj 1) := by
    rw [Matrix.mulVec_single_one, hcol, smul_smul]
    simp [hN.ne']
  have hT : (lanczosTridiagonal A y (q + 1)) = T := by
    have hh := lanczosTridiagonalReal_map (𝕜 := ℝ) A y (q + 1)
    simpa [T] using hh.symm
  have hexp : exp (s • A) *ᵥ y =
      (‖WithLp.toLp 2 y‖ : ℝ) •
        (Q *ᵥ (exp (s • T) *ᵥ Pi.single 0 1)) := by
    have hh := hA.isHermitian.cfc_mulVec_eq_lanczosMatrix_of_grade_eq
      (fun x : ℝ => Real.exp (s * x)) y hq
    rw [cfc_exp_eq_exp_smul hA.isHermitian,
      cfc_exp_eq_exp_smul (hA.isHermitian.isHermitian_lanczosTridiagonal y (q + 1)), hT] at hh
    exact hh
  have hpair : z ⬝ᵥ (exp (s • A) *ᵥ y) =
      N * ‖WithLp.toLp 2 y‖ * exp (s • T) jj 0 := by
    rw [hz, hexp, dotProduct_smul, smul_dotProduct]
    have hp := hQ.star_mulVec_dotProduct_mulVec (Pi.single jj (1 : ℝ))
      (exp (s • T) *ᵥ Pi.single 0 1)
    simp only [star_trivial, Pi.star_def] at hp
    rw [hp]
    simp [single_dotProduct, Matrix.col_apply]
    ring
  change 0 ≤ z ⬝ᵥ (exp (s • A) *ᵥ y)
  rw [hpair]
  exact mul_nonneg (mul_nonneg hN.le (norm_nonneg _))
    (exp_smul_nonneg_apply (hA.lanczosTridiagonalReal_nonneg y (q + 1)) hs jj 0)


/-- Filtering by `X - C θ` preserves moment definiteness with the loss of one degree. -/
theorem isMomentPosDef_spectralMeasure_filter_sub
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : n → ℝ) (θ : ℝ)
    {k : ℕ} (hk : k + 1 ≤ krylovGrade A b) :
    IsMomentPosDef (spectralMeasure A (aeval A (X - C θ) *ᵥ b)) k := by
  have hμ : IsMomentPosDef (spectralMeasure A b) (k + 1) :=
    (hA.isMomentPosDef_spectralMeasure_iff b (k + 1)).mpr hk
  intro p hp0 hpdeg
  rw [← hA.norm_aeval_mulVec_sq]
  have hvec : aeval A p *ᵥ (aeval A (X - C θ) *ᵥ b) =
      aeval A (p * (X - C θ)) *ᵥ b := by
    rw [map_mul, Matrix.mulVec_mulVec]
  rw [hvec, hA.norm_aeval_mulVec_sq]
  apply hμ (p * (X - C θ)) (mul_ne_zero hp0 (monic_X_sub_C θ).ne_zero)
  have hq0 : (X - C θ : ℝ[X]) ≠ 0 := (monic_X_sub_C θ).ne_zero
  rw [degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0,
    natDegree_X_sub_C]
  have hp := (natDegree_lt_iff_degree_lt hp0).mpr hpdeg
  exact_mod_cast (show p.natDegree + 1 < k + 1 by omega)

/-- The Christoffel transform at a root of the `k`-th orthogonal polynomial. -/
theorem christoffel_orthogonalPolynomial_filter_sub
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (b : n → ℝ) (θ : ℝ)
    {k : ℕ} (hk : k + 1 ≤ krylovGrade A b)
    (hθ : (orthogonalPolynomial (spectralMeasure A b) k).IsRoot θ) :
    ∃ r : ℝ[X],
      orthogonalPolynomial (spectralMeasure A b) k = (X - C θ) * r ∧
      r = orthogonalPolynomial
        (spectralMeasure A (aeval A (X - C θ) *ᵥ b)) (k - 1) := by
  obtain ⟨r, hr0, hrdeg, hπ⟩ := exists_orthogonalPolynomial_eq_X_sub_C_mul hθ
  have hrmonic : r.Monic := by
    apply Polynomial.Monic.of_mul_monic_left (monic_X_sub_C θ)
    rw [← hπ]
    exact monic_orthogonalPolynomial _ _
  have hrnat : r.natDegree = k - 1 := by
    have hd := (monic_X_sub_C θ).natDegree_mul hrmonic
    rw [← hπ, natDegree_orthogonalPolynomial, natDegree_X_sub_C] at hd
    omega
  obtain ⟨a₀, a₁, hμmem⟩ := exists_ae_mem_Icc_spectralMeasure A b
  let y := aeval A (X - C θ) *ᵥ b
  obtain ⟨c₀, c₁, hνmem⟩ := exists_ae_mem_Icc_spectralMeasure A y
  have hν : IsMomentPosDef (spectralMeasure A y) k := by
    exact isMomentPosDef_spectralMeasure_filter_sub hA b θ hk
  have horth : IsOrthogonalPolynomial (spectralMeasure A y) (k - 1) r := by
    intro p hpdeg
    by_cases hp0 : p = 0
    · simp [hp0]
    have hq0 : (X - C θ : ℝ[X]) ≠ 0 := (monic_X_sub_C θ).ne_zero
    have hqdeg : ((X - C θ) * p).degree < (k : WithBot ℕ) := by
      rw [degree_eq_natDegree (mul_ne_zero hq0 hp0), natDegree_mul hq0 hp0,
        natDegree_X_sub_C]
      have hp := (natDegree_lt_iff_degree_lt hp0).mpr hpdeg
      exact_mod_cast (show 1 + p.natDegree < k by omega)
    have hzero := isOrthogonalPolynomial_orthogonalPolynomial
      hμmem k ((X - C θ) * p) hqdeg
    have h0 := hA.star_aeval_mulVec_dotProduct_aeval_mulVec b
      (orthogonalPolynomial (spectralMeasure A b) k) ((X - C θ) * p)
    rw [hzero] at h0
    simp only [RCLike.ofReal_zero] at h0
    have h1 := hA.star_aeval_mulVec_dotProduct_aeval_mulVec y r p
    have hvec1 : aeval A r *ᵥ y = aeval A (orthogonalPolynomial (spectralMeasure A b) k) *ᵥ b := by
      dsimp only [y]
      calc
        _ = (aeval A r * aeval A (X - C θ)) *ᵥ b := by rw [Matrix.mulVec_mulVec]
        _ = aeval A (r * (X - C θ)) *ᵥ b := by rw [map_mul]
        _ = _ := by rw [mul_comm r, ← hπ]
    have hvec2 : aeval A p *ᵥ y = aeval A ((X - C θ) * p) *ᵥ b := by
      dsimp only [y]
      calc
        _ = (aeval A p * aeval A (X - C θ)) *ᵥ b := by rw [Matrix.mulVec_mulVec]
        _ = aeval A (p * (X - C θ)) *ᵥ b := by rw [map_mul]
        _ = _ := by rw [mul_comm p]
    have h1r : star (aeval A r *ᵥ y) ⬝ᵥ (aeval A p *ᵥ y) =
        ∫ x, r.eval x * p.eval x ∂spectralMeasure A y := by
      simpa using h1
    rw [hvec1, hvec2, h0] at h1r
    exact h1r.symm
  exact ⟨r, hπ, (hν.mono (by omega : k - 1 ≤ k)).eq_orthogonalPolynomial
    hνmem hrmonic hrnat horth⟩


/-- Nonnegativity of the derivative of a shifted orthogonal-polynomial coordinate. -/
theorem dotProduct_orthogonalPolynomial_mul_exp_sub_nonneg
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (b : n → ℝ) (θ : ℝ)
    {k : ℕ} (hk : k + 1 ≤ krylovGrade A b)
    (hθ : (orthogonalPolynomial (spectralMeasure A b) k).IsRoot θ)
    {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (aeval A (orthogonalPolynomial (spectralMeasure A b) k) *ᵥ b) ⬝ᵥ
      ((A - θ • (1 : Matrix n n ℝ)) *ᵥ
        (exp (s • (A - θ • (1 : Matrix n n ℝ))) *ᵥ b)) := by
  obtain ⟨r, hπ, hr⟩ := christoffel_orthogonalPolynomial_filter_sub
    hA.isHermitian b θ hk hθ
  let B := A - θ • (1 : Matrix n n ℝ)
  let y := aeval A (X - C θ) *ᵥ b
  have hgrade : k ≤ krylovGrade A y := by
    rw [← hA.isHermitian.isMomentPosDef_spectralMeasure_iff]
    exact isMomentPosDef_spectralMeasure_filter_sub hA.isHermitian b θ hk
  have hk0 : 0 < k := by
    by_contra hn
    have hkz : k = 0 := by omega
    subst k
    simpa [orthogonalPolynomial_zero, Polynomial.IsRoot.def] using hθ
  have hj : k - 1 < krylovGrade A y := by
    have hlt : k - 1 < k := by omega
    exact hlt.trans_le hgrade
  have hpos := dotProduct_aeval_orthogonalPolynomial_exp_nonneg hA y
    (j := k - 1) hj hs
  rw [← hr] at hpos
  have hy : y = B *ᵥ b := by
    dsimp only [y, B]
    congr 1
    simp [Algebra.algebraMap_eq_smul_one]
  have hz : aeval A (orthogonalPolynomial (spectralMeasure A b) k) *ᵥ b =
      aeval A r *ᵥ y := by
    calc
      _ = aeval A ((X - C θ) * r) *ᵥ b := by rw [← hπ]
      _ = (aeval A (X - C θ) * aeval A r) *ᵥ b := by rw [map_mul]
      _ = (aeval A r * aeval A (X - C θ)) *ᵥ b := by
        rw [← map_mul, ← map_mul, mul_comm r]
      _ = aeval A r *ᵥ (aeval A (X - C θ) *ᵥ b) := (Matrix.mulVec_mulVec ..).symm
      _ = _ := rfl
  have hcomm : Commute B (exp (s • B)) :=
    Commute.exp_right ((Commute.refl B).smul_right s)
  have hBy : B *ᵥ (exp (s • B) *ᵥ b) = exp (s • B) *ᵥ y := by
    calc
      _ = (B * exp (s • B)) *ᵥ b := Matrix.mulVec_mulVec ..
      _ = (exp (s • B) * B) *ᵥ b := by rw [hcomm.eq]
      _ = exp (s • B) *ᵥ (B *ᵥ b) := (Matrix.mulVec_mulVec ..).symm
      _ = _ := by rw [← hy]
  have hscalar : s • B = s • A + (-(s * θ)) • (1 : Matrix n n ℝ) := by
    dsimp only [B]
    module
  have hfactor : exp (s • B) = Real.exp (-(s * θ)) • exp (s • A) := by
    rw [hscalar, exp_add_real_smul_one]
  change 0 ≤ (aeval A (orthogonalPolynomial (spectralMeasure A b) k) *ᵥ b) ⬝ᵥ
    (B *ᵥ (exp (s • B) *ᵥ b))
  rw [hBy, hz, hfactor, Matrix.smul_mulVec, dotProduct_smul]
  exact mul_nonneg (Real.exp_pos _).le hpos


/-- Derivative of a scalar coordinate of a vector-valued matrix exponential. -/
theorem hasDerivAt_dotProduct_exp_smul_mulVec
    {B : Matrix n n ℝ} (hB : B.IsHermitian) (z b : n → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => z ⬝ᵥ (exp (r • B) *ᵥ b))
      (z ⬝ᵥ (B *ᵥ (exp (s • B) *ᵥ b))) s := by
  have h := (hB.hasDerivAt_toLp_exp_smul_mulVec b s).inner ℝ
    (hasDerivAt_const s (WithLp.toLp 2 z))
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    star_trivial, Pi.star_apply, star_zero, WithLp.ofLp_zero, zero_dotProduct,
    dotProduct_zero, zero_add,
    dotProduct_comm] using h

/-- The shifted orthogonal-polynomial coordinate is nondecreasing on `[0,1]`.
In fact the same proof applies on every bounded interval in `Ici 0`. -/
theorem monotoneOn_dotProduct_orthogonalPolynomial_exp_sub
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (b : n → ℝ) (θ : ℝ)
    {k : ℕ} (hk : k + 1 ≤ krylovGrade A b)
    (hθ : (orthogonalPolynomial (spectralMeasure A b) k).IsRoot θ) :
    MonotoneOn
      (fun s : ℝ => (aeval A (orthogonalPolynomial (spectralMeasure A b) k) *ᵥ b) ⬝ᵥ
        (exp (s • (A - θ • (1 : Matrix n n ℝ))) *ᵥ b)) (Set.Icc 0 1) := by
  have hB : (A - θ • (1 : Matrix n n ℝ)).IsHermitian :=
    hA.isHermitian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all θ))
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro s _hs
    exact (hasDerivAt_dotProduct_exp_smul_mulVec hB _ b s).continuousAt.continuousWithinAt
  · intro s _hs
    exact (hasDerivAt_dotProduct_exp_smul_mulVec hB _ b s).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hasDerivAt_dotProduct_exp_smul_mulVec hB _ b s).deriv]
    exact dotProduct_orthogonalPolynomial_mul_exp_sub_nonneg hA b θ hk hθ
      (interior_subset hs).1

end NLAlib

open Filter MeasureTheory NormedSpace Polynomial
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

namespace NLAlib

open NLAlib

/-- Positivity of the extreme first-column power of an unreduced nonnegative
tridiagonal matrix. Only the direct walk is needed. -/
theorem IsTridiagonal.pow_apply_pos_of_val_eq {n : ℕ} [NeZero n]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsTridiagonal T)
    (hT0 : ∀ i j, 0 ≤ T i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < T i j)
    (d : ℕ) (i : Fin n) (hi : (i : ℕ) = d) : 0 < (T ^ d) i 0 := by
  induction d generalizing i with
  | zero =>
      have hi0 : i = 0 := Fin.ext hi
      subst i
      simp
  | succ d ih =>
      let ip : Fin n := ⟨d, by omega⟩
      have hip : (ip : ℕ) = d := rfl
      have hii : (i : ℕ) = (ip : ℕ) + 1 := by simp [ip, hi]
      have hterm : 0 < T i ip * (T ^ d) ip 0 := mul_pos (hsub i ip hii) (ih ip hip)
      rw [pow_succ', Matrix.mul_apply]
      refine hterm.trans_le ?_
      exact Finset.single_le_sum
        (fun l _ => mul_nonneg (hT0 i l) (matrix_pow_nonneg hT0 d l 0))
        (Finset.mem_univ ip)


/-- The diagonal entry of the `j`-th monic orthogonal-polynomial Krylov vector is
strictly positive. -/
theorem IsTridiagonal.aeval_orthogonalPolynomial_apply_pos {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJtr : IsTridiagonal J)
    (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    {e : Fin n → ℝ} (he : e = Pi.single 0 1)
    (j : ℕ) (i : Fin n) (hi : (i : ℕ) = j) :
    0 < aeval J (orthogonalPolynomial (spectralMeasure J e) j) i 0 := by
  let μ := spectralMeasure J e
  let π := orthogonalPolynomial μ j
  have hπdeg : π.degree = (j : WithBot ℕ) := degree_orthogonalPolynomial μ j
  have hXdeg : (X ^ j : ℝ[X]).degree = (j : WithBot ℕ) := degree_X_pow j
  have hlowdeg : (π - X ^ j).degree < (j : WithBot ℕ) := by
    rw [← hπdeg]
    exact degree_sub_lt_left (hπdeg.trans hXdeg.symm)
      (monic_orthogonalPolynomial μ j).ne_zero
      ((monic_orthogonalPolynomial μ j).leadingCoeff.trans (monic_X.pow j).leadingCoeff.symm)
  have hzero : aeval J (π - X ^ j) i 0 = 0 := by
    by_cases hd : π - X ^ j = 0
    · simp [hd]
    apply hJtr.aeval_apply_zero_eq_zero
    rw [hi]
    exact (natDegree_lt_iff_degree_lt hd).mpr hlowdeg
  have hdecomp : π = X ^ j + (π - X ^ j) := by abel
  change 0 < aeval J π i 0
  rw [hdecomp, map_add, Matrix.add_apply, map_pow, aeval_X, hzero, add_zero]
  exact pow_apply_pos_of_val_eq hJtr hJ0 hsub j i hi


/-- The monic orthogonal-polynomial Krylov vectors of an unreduced nonnegative
tridiagonal matrix are positive multiples of the coordinate vectors. -/
theorem IsTridiagonal.aeval_orthogonalPolynomial_mulVec_single {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (k : ℕ) (hk : k < n) :
    ∃ N : ℝ, 0 < N ∧
      aeval J (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k) *ᵥ
        Pi.single 0 1 = N • Pi.single ⟨k, hk⟩ 1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
      let ii : Fin n := ⟨k, hk⟩
      let z := aeval J (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k) *ᵥ
        Pi.single 0 1
      obtain ⟨a, b, hμmem⟩ := exists_ae_mem_Icc_spectralMeasure J (Pi.single 0 1)
      have hzlower : ∀ i : Fin n, (i : ℕ) < k → z i = 0 := by
        intro i hi
        obtain ⟨N, hN, hvec⟩ := ih (i : ℕ) hi (J := J) hJh hJtr hJ0 hsub i.isLt
        have horth := isOrthogonalPolynomial_orthogonalPolynomial hμmem k
          (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) (i : ℕ))
          (by rw [degree_orthogonalPolynomial]; exact_mod_cast hi)
        have hd := hJh.star_aeval_mulVec_dotProduct_aeval_mulVec (Pi.single 0 1)
          (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k)
          (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) (i : ℕ))
        rw [horth] at hd
        simp only [RCLike.ofReal_zero] at hd
        rw [hvec] at hd
        have hmul : N * z i = 0 := by
          simpa only [z, dotProduct_smul, Pi.smul_apply, star_trivial, Pi.star_apply,
            Fin.eta, single_dotProduct, dotProduct_single, one_mul, mul_one, smul_eq_mul] using hd
        exact (mul_eq_zero.mp hmul).resolve_left hN.ne'
      have hzupper : ∀ i : Fin n, k < (i : ℕ) → z i = 0 := by
        intro i hi
        dsimp only [z]
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
        exact hJtr.aeval_apply_zero_eq_zero (by rw [natDegree_orthogonalPolynomial]; exact hi)
      have hNpos : 0 < z ii := by
        simpa only [z, ii, Matrix.mulVec_single_one, Matrix.col_apply] using
          aeval_orthogonalPolynomial_apply_pos hJtr hJ0 hsub rfl k ii rfl
      refine ⟨z ii, hNpos, ?_⟩
      funext i
      change z i = (z ii • Pi.single ii 1) i
      by_cases hii : i = ii
      · subst i
        simp
      have hz : z i = 0 := by
        rcases lt_or_gt_of_ne (fun hv => hii (Fin.ext hv)) with hlo | hhi
        · exact hzlower i (by simpa [ii] using hlo)
        · exact hzupper i (by simpa [ii] using hhi)
      simp [Pi.single_apply, hii, hz]

end NLAlib

namespace NLAlib

open NLAlib

/-- A shifted tail coordinate of an unreduced nonnegative Jacobi exponential is
nonnegative and nondecreasing on `[0,1]`. -/
theorem jacobi_shifted_exp_entry_nonneg_and_monotoneOn {n k : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian) (hJpsd : J.PosSemidef)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hk : k < n) (hkgrade : k + 1 ≤ krylovGrade J (Pi.single 0 1))
    (θ : ℝ) (hθ : (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k).IsRoot θ) :
    let ii : Fin n := ⟨k, hk⟩
    let B := J - θ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let h := fun s : ℝ => (exp (s • B) *ᵥ Pi.single 0 1) ii
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) ∧ MonotoneOn h (Set.Icc 0 1) := by
  dsimp only
  let ii : Fin n := ⟨k, hk⟩
  let B := J - θ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let h := fun s : ℝ => (exp (s • B) *ᵥ Pi.single 0 1) ii
  obtain ⟨N, hN, hz⟩ := IsTridiagonal.aeval_orthogonalPolynomial_mulVec_single
    hJh hJtr hJ0 hsub k hk
  have hscale (s : ℝ) :
      (aeval J (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k) *ᵥ
          Pi.single 0 1) ⬝ᵥ (exp (s • B) *ᵥ Pi.single 0 1) = N * h s := by
    rw [hz, smul_dotProduct]
    simp only [h, ii, Pi.smul_apply, smul_eq_mul, single_dotProduct, one_mul]
  have hmonoF := monotoneOn_dotProduct_orthogonalPolynomial_exp_sub
    hJpsd (Pi.single 0 1) θ hkgrade hθ
  change MonotoneOn (fun s : ℝ =>
    (aeval J (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k) *ᵥ
      Pi.single 0 1) ⬝ᵥ (exp (s • B) *ᵥ Pi.single 0 1)) (Set.Icc 0 1) at hmonoF
  change (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) ∧ MonotoneOn h (Set.Icc 0 1)
  refine ⟨?_, ?_⟩
  · intro s hs
    have hscalar : s • B = s • J + (-(s * θ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      dsimp only [B]
      module
    have hfactor : exp (s • B) = Real.exp (-(s * θ)) • exp (s • J) := by
      rw [hscalar, exp_add_real_smul_one]
    dsimp only [h]
    rw [hfactor, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le (exp_smul_mulVec_single_nonneg hJ0 hs.1 0 ii)
  · change MonotoneOn h (Set.Icc 0 1)
    intro s hs u hu hsu
    have hle := hmonoF hs hu hsu
    dsimp only at hle
    rw [hscale s, hscale u] at hle
    exact le_of_mul_le_mul_left hle hN

end NLAlib

namespace NLAlib

open NLAlib

/-- The leading coordinate inclusion spans the corresponding Krylov space of an
unreduced tridiagonal matrix. -/
theorem range_finInclusion_eq_krylovSpace {n k : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hkn : k ≤ n) :
    LinearMap.range (finInclusion (𝕜 := ℝ) hkn).mulVecLin =
      krylovSpace J (Pi.single 0 1) k := by
  let Q := finInclusion (𝕜 := ℝ) hkn
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    refine Submodule.span_le.2 ?_
    rintro v ⟨j, rfl⟩
    change Q.col j ∈ krylovSpace J (Pi.single 0 1) k
    obtain ⟨N, hN, hvec⟩ := IsTridiagonal.aeval_orthogonalPolynomial_mulVec_single
      hJh hJtr hJ0 hsub (j : ℕ) (j.isLt.trans_le hkn)
    have hmem := aeval_mulVec_mem_krylovSpace J (Pi.single 0 1)
      (q := k) (p := orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) (j : ℕ)) (by
        rw [degree_orthogonalPolynomial]
        exact_mod_cast j.isLt)
    rw [hvec] at hmem
    have hs := Submodule.smul_mem (krylovSpace J (Pi.single 0 1) k) N⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at hs
    have hji : (⟨(j : ℕ), j.isLt.trans_le hkn⟩ : Fin n) = Fin.castLE hkn j := Fin.ext rfl
    simpa only [Q, finInclusion_col, hji] using hs
  · rw [krylovSpace_eq_span]
    refine Submodule.span_le.2 ?_
    rintro v ⟨j, rfl⟩
    have hv : IsSupportedOnFirst k (J ^ (j : ℕ) *ᵥ Pi.single 0 1) := by
      intro i hi
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact hJtr.pow_apply_eq_zero_of_add_lt (j : ℕ) (i := i) (j := 0) (by simp; omega)
    exact ⟨(finInclusion (𝕜 := ℝ) hkn)ᴴ *ᵥ (J ^ (j : ℕ) *ᵥ Pi.single 0 1),
      finInclusion_mulVec_conjTranspose_mulVec_of_supported hkn hv⟩

end NLAlib

namespace NLAlib

open NLAlib

/-- Every Ritz value of the leading `k` coordinates is a root of the degree-`k`
orthogonal polynomial. -/
theorem isRoot_orthogonalPolynomial_of_mem_spectrum_submatrix {n k : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hk : k < n) (hkgrade : k ≤ krylovGrade J (Pi.single 0 1))
    {θ : ℝ} (hθ : θ ∈ spectrum ℝ (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))) :
    (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k).IsRoot θ := by
  let Q := finInclusion (𝕜 := ℝ) hk.le
  let K := J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)
  let s := K.finite_real_spectrum.toFinset
  have hQ : HasOrthonormalCols Q := hasOrthonormalCols_finInclusion hk.le
  have hK : LinearMap.range Q.mulVecLin = krylovSpace J (Pi.single 0 1) k :=
    range_finInclusion_eq_krylovSpace hJh hJtr hJ0 hsub hk.le
  have hs : (s : Set ℝ) = spectrum ℝ (Qᴴ * J * Q) := by
    dsimp only [s, K, Q]
    rw [show (finInclusion (𝕜 := ℝ) hk.le)ᴴ * J * finInclusion (𝕜 := ℝ) hk.le =
      finCompression hk.le J from rfl, finCompression_eq_submatrix]
    exact K.finite_real_spectrum.coe_toFinset
  have hnodal : Lagrange.nodal s id = orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k :=
    hQ.nodal_eq_orthogonalPolynomial hJh hK hkgrade hs
  have hθs : θ ∈ s := by
    exact K.finite_real_spectrum.mem_toFinset.mpr hθ
  rw [← hnodal, Polynomial.IsRoot.def, Lagrange.eval_nodal]
  exact Finset.prod_eq_zero hθs (by simp)

/-- The spectral norm of a nonempty PSD leading block is a root of the same polynomial. -/
theorem isRoot_orthogonalPolynomial_specNorm_submatrix {n k : ℕ} [NeZero n] [NeZero k]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hk : k < n) (hkgrade : k ≤ krylovGrade J (Pi.single 0 1))
    (hK0 : (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).PosSemidef) :
    (orthogonalPolynomial (spectralMeasure J (Pi.single 0 1)) k).IsRoot
      (specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))) := by
  apply isRoot_orthogonalPolynomial_of_mem_spectrum_submatrix
    hJh hJtr hJ0 hsub hk hkgrade
  rw [hK0.specNorm_eq_eigenvalue_zero]
  exact hK0.isHermitian.eigenvalue_mem_spectrum Fintype.card_pos

end NLAlib

namespace NLAlib

open NLAlib

/-- Lemma M3.5.4 in the exact leading-Ritz-shift form used by M3.5.5. -/
theorem jacobi_leadingRitz_shifted_tail_nonneg_monotoneOn {n k : ℕ} [NeZero n] [NeZero k]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian) (hJpsd : J.PosSemidef)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hk : k < n) (hkgrade : k + 1 ≤ krylovGrade J (Pi.single 0 1))
    (hK0 : (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).PosSemidef) :
    let ii : Fin n := ⟨k, hk⟩
    let θ := specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
    let B := J - θ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let h := fun s : ℝ => (exp (s • B) *ᵥ Pi.single 0 1) ii
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) ∧ MonotoneOn h (Set.Icc 0 1) := by
  dsimp only
  exact jacobi_shifted_exp_entry_nonneg_and_monotoneOn hJh hJpsd hJtr hJ0 hsub hk hkgrade
    (specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)))
    (isRoot_orthogonalPolynomial_specNorm_submatrix hJh hJtr hJ0 hsub hk
      (by omega) hK0)

end NLAlib

namespace NLAlib

open NLAlib

/-- An unreduced nonnegative Hermitian tridiagonal matrix is cyclic on `e₀`. -/
theorem krylovGrade_eq_card_of_unreduced {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j) :
    krylovGrade J (Pi.single 0 1) = n := by
  apply Nat.le_antisymm (by simpa using krylovGrade_le_card J (Pi.single 0 1))
  by_contra hn
  have hg : krylovGrade J (Pi.single 0 1) < n := by omega
  obtain ⟨N, hN, hvec⟩ := IsTridiagonal.aeval_orthogonalPolynomial_mulVec_single
    hJh hJtr hJ0 hsub _ hg
  have hz := hJh.aeval_orthogonalPolynomial_mulVec_eq_zero_of_krylovGrade_le
    (b := Pi.single 0 1) (j := krylovGrade J (Pi.single 0 1)) le_rfl
  rw [hz] at hvec
  have hc := congrFun hvec ⟨krylovGrade J (Pi.single 0 1), hg⟩
  simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hc
  exact hN.ne' hc.symm

/-- Immediate subdiagonals of the full-grade Lanczos tridiagonal are strictly positive. -/
theorem lanczosTridiagonalReal_subdiag_pos_of_grade_eq
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {i j : Fin (q + 1)} (hij : (i : ℕ) = (j : ℕ) + 1) :
    0 < lanczosTridiagonalReal A b (q + 1) i j := by
  have hgrade : (j : ℕ) + 1 < krylovGrade A b := by
    rw [← hq, ← hij]
    exact i.isLt
  simp only [lanczosTridiagonalReal, Matrix.of_apply]
  rw [if_neg (by rintro rfl; omega), if_pos hij]
  simpa only [hij] using hA.lanczosState_beta_succ_pos b hgrade

end NLAlib

namespace NLAlib

open NLAlib

/-- M3.5.4 specialized to a full-grade Lanczos tridiagonal; no additional grade or
unreducedness hypotheses are needed. -/
theorem lanczos_leadingRitz_shifted_tail_nonneg_monotoneOn
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} [NeZero k] (hkq : k < q + 1) :
    let J := lanczosTridiagonalReal A b (q + 1)
    let ii : Fin (q + 1) := ⟨k, hkq⟩
    let θ := specNorm (J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le))
    let B := J - θ • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    let h := fun s : ℝ => (exp (s • B) *ᵥ Pi.single 0 1) ii
    (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) ∧ MonotoneOn h (Set.Icc 0 1) := by
  dsimp only
  let J := lanczosTridiagonalReal A b (q + 1)
  have hJh : J.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b (q + 1)
  have hJ0 : J.PosSemidef := hA.posSemidef_lanczosTridiagonalReal b (q + 1)
  have hJtr : IsTridiagonal J := isTridiagonal_lanczosTridiagonalReal A b (q + 1)
  have hJnonneg : ∀ i l, 0 ≤ J i l := hA.lanczosTridiagonalReal_nonneg b (q + 1)
  have hsub : ∀ i j : Fin (q + 1), (i : ℕ) = (j : ℕ) + 1 → 0 < J i j := by
    intro i j hij
    exact lanczosTridiagonalReal_subdiag_pos_of_grade_eq hA.1 b hq hij
  have hgrade : krylovGrade J (Pi.single 0 1) = q + 1 := by
    simpa only [Fintype.card_fin] using krylovGrade_eq_card_of_unreduced hJh hJtr hJnonneg hsub
  have hkgrade : k + 1 ≤ krylovGrade J (Pi.single 0 1) := by
    rw [hgrade]
    omega
  exact jacobi_leadingRitz_shifted_tail_nonneg_monotoneOn hJh hJ0 hJtr hJnonneg hsub hkq
    hkgrade (hJ0.submatrix _)

end NLAlib

namespace NLAlib

open NLAlib

/-- Integral consequences of the leading-Ritz shifted-tail monotonicity. -/
theorem jacobi_leadingRitz_shifted_tail_integrals {n k : ℕ} [NeZero n] [NeZero k]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian) (hJpsd : J.PosSemidef)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hk : k < n) (hkgrade : k + 1 ≤ krylovGrade J (Pi.single 0 1))
    (hK0 : (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).PosSemidef) :
    let ii : Fin n := ⟨k, hk⟩
    let θ := specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
    let B := J - θ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let h := fun s : ℝ => (exp (s • B) *ᵥ Pi.single 0 1) ii
    (∫ s : ℝ in (0 : ℝ)..1, h s) ≤ h 1 ∧
    (∫ s : ℝ in (0 : ℝ)..1, h s ^ 2) ≤ h 1 ^ 2 := by
  dsimp only
  let ii : Fin n := ⟨k, hk⟩
  let θ := specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
  let B := J - θ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let h := fun s : ℝ => (exp (s • B) *ᵥ Pi.single 0 1) ii
  have hBh : B.IsHermitian := hJh.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all θ))
  have hm := jacobi_leadingRitz_shifted_tail_nonneg_monotoneOn hJh hJpsd hJtr hJ0 hsub hk
    hkgrade hK0
  change (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) ∧ MonotoneOn h (Set.Icc 0 1) at hm
  have hcont : Continuous h := by
    dsimp only [h, dgkExpCurve]
    exact dgkExpCurve_continuous_apply hBh 0 ii
  have hend : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ h 1 := by
    intro s hs
    exact hm.2 hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hsq : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ^ 2 ≤ h 1 ^ 2 := by
    intro s hs
    exact pow_le_pow_left₀ (hm.1 s hs) (hend s hs) 2
  constructor
  · calc
      (∫ s : ℝ in (0 : ℝ)..1, h s) ≤ ∫ _s : ℝ in (0 : ℝ)..1, h 1 :=
        intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) hend
      _ = h 1 := by simp
  · calc
      (∫ s : ℝ in (0 : ℝ)..1, h s ^ 2) ≤ ∫ _s : ℝ in (0 : ℝ)..1, h 1 ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous (fun s => h s ^ 2)).intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1) hsq
      _ = h 1 ^ 2 := by simp

end NLAlib

namespace NLAlib

open NLAlib

/-- M3.5.4 in the exact square-integral form consumed by `m355_shifted_head_norm_sq_le`. -/
theorem jacobi_leadingRitz_shifted_tail_sq_integral_le {n k : ℕ} [NeZero n] [NeZero k]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian) (hJpsd : J.PosSemidef)
    (hJtr : IsTridiagonal J) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hsub : ∀ i j : Fin n, (i : ℕ) = (j : ℕ) + 1 → 0 < J i j)
    (hk : k < n) (hkgrade : k + 1 ≤ krylovGrade J (Pi.single 0 1))
    (hK0 : (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).PosSemidef) :
    let θ := specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
    let B := J - θ • (1 : Matrix (Fin n) (Fin n) ℝ)
    (∫ s : ℝ in (0 : ℝ)..1,
        dgkExpCurve B 0 s (dgkCutoff (NeZero.pos k) hk) ^ 2) ≤
      dgkExpCurve B 0 1 (dgkCutoff (NeZero.pos k) hk) ^ 2 := by
  dsimp only
  let θ := specNorm (J.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
  have hic : dgkCutoff (NeZero.pos k) hk = (⟨k, hk⟩ : Fin n) := by
    apply Fin.ext
    simp [dgkCutoff, dgkTailIndex, dgkTailFirst]
  rw [hic]
  have hsq := (jacobi_leadingRitz_shifted_tail_integrals hJh hJpsd hJtr hJ0 hsub hk
    hkgrade hK0).2
  simpa only [dgkExpCurve, one_smul] using hsq

end NLAlib

namespace NLAlib

open NLAlib

/-- The exact M3.5.4 square-integral input for a full-grade Lanczos tridiagonal. -/
theorem lanczos_leadingRitz_shifted_tail_sq_integral_le
    {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) {k : ℕ} [NeZero k] (hkq : k < q + 1) :
    let J := lanczosTridiagonalReal A b (q + 1)
    let θ := specNorm (J.submatrix (Fin.castLE hkq.le) (Fin.castLE hkq.le))
    let B := J - θ • (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (∫ s : ℝ in (0 : ℝ)..1,
        dgkExpCurve B 0 s (dgkCutoff (NeZero.pos k) hkq) ^ 2) ≤
      dgkExpCurve B 0 1 (dgkCutoff (NeZero.pos k) hkq) ^ 2 := by
  dsimp only
  let J := lanczosTridiagonalReal A b (q + 1)
  have hJh : J.IsHermitian := isHermitian_lanczosTridiagonalReal hA.1 b (q + 1)
  have hJ0 : J.PosSemidef := hA.posSemidef_lanczosTridiagonalReal b (q + 1)
  have hJtr : IsTridiagonal J := isTridiagonal_lanczosTridiagonalReal A b (q + 1)
  have hJnonneg : ∀ i l, 0 ≤ J i l := hA.lanczosTridiagonalReal_nonneg b (q + 1)
  have hsub : ∀ i j : Fin (q + 1), (i : ℕ) = (j : ℕ) + 1 → 0 < J i j := by
    intro i j hij
    exact lanczosTridiagonalReal_subdiag_pos_of_grade_eq hA.1 b hq hij
  have hgrade : krylovGrade J (Pi.single 0 1) = q + 1 := by
    simpa only [Fintype.card_fin] using krylovGrade_eq_card_of_unreduced hJh hJtr hJnonneg hsub
  have hkgrade : k + 1 ≤ krylovGrade J (Pi.single 0 1) := by
    rw [hgrade]
    omega
  exact jacobi_leadingRitz_shifted_tail_sq_integral_le hJh hJ0 hJtr hJnonneg hsub hkq
    hkgrade (hJ0.submatrix _)

end NLAlib
