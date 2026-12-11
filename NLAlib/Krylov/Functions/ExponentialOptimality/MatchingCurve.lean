/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.LanczosConnection
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamily
public import NLAlib.Krylov.Functions.ExponentialOptimality.PolyDefect
public import NLAlib.Krylov.Functions.ExponentialOptimality.TridiagonalSupport

/-!
# Matching curves and their defect operators

The matching family and its coefficient derivative give a residual with zero matched head and
with the tridiagonal tail identities needed by the matching-defect estimate. This file discharges
those support hypotheses and bounds the actual polynomial defect operator.

## Main results

* `matchingResidual`
* `matchingResidualDeriv`
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The residual between a target curve and its matching-polynomial Krylov curve. -/
noncomputable def matchingResidual {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜) (ρ : Fin m → n)
    (E : ℝ → n → 𝕜) (r : ℝ) : n → 𝕜 :=
  E r - Polynomial.aeval T (matchingFamily T e ρ E r) *ᵥ e

/-- The derivative residual obtained by differentiating the matching coefficients. -/
noncomputable def matchingResidualDeriv {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E' : ℝ → n → 𝕜) (r : ℝ) : n → 𝕜 :=
  E' r - krylovVandermonde T e m *ᵥ matchingFamilyDerivCoeff T e ρ E' r

/-- A natural-degree bound below a row implies the corresponding tridiagonal Krylov entry is
zero. -/
private theorem aeval_finPolynomial_mulVec_apply_eq_zero {N m : ℕ} [NeZero N]
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T)
    (c : Fin m → 𝕜) {i : Fin N} (hi : m ≤ (i : ℕ)) :
    (krylovVandermonde T (Pi.single 0 1) m *ᵥ c) i = 0 := by
  rw [← aeval_finPolynomial_mulVec]
  by_cases hp : finPolynomial c = 0
  · simp [hp]
  · rw [Matrix.mulVec_single_one, Matrix.col_apply]
    apply hT.aeval_apply_zero_eq_zero
    apply (Polynomial.natDegree_lt_iff_degree_lt hp).2
    exact (degree_finPolynomial_lt c).trans_le (by exact_mod_cast hi)

/-- The matching residual vanishes at every matched coordinate. -/
theorem matchingResidual_apply_of_lt {N m : ℕ} [NeZero N] (hmN : m ≤ N)
    {T : Matrix (Fin N) (Fin N) 𝕜} (hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1)
      (Fin.castLE hmN)).det) (E : ℝ → Fin N → 𝕜) (r : ℝ) (i : Fin N)
    (hi : ∃ j : Fin m, Fin.castLE hmN j = i) :
    matchingResidual T (Pi.single 0 1) (Fin.castLE hmN) E r i = 0 := by
  obtain ⟨j, rfl⟩ := hi
  simp only [matchingResidual, Pi.sub_apply]
  rw [aeval_matchingFamily_mulVec_apply _ _ _ E hV, sub_self]

/-- The matching residual agrees with the target from index `m` onward. -/
theorem matchingResidual_apply_of_ge {N m : ℕ} [NeZero N] (hmN : m ≤ N)
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T)
    (E : ℝ → Fin N → 𝕜) (r : ℝ) (i : Fin N) (hi : m ≤ (i : ℕ)) :
    matchingResidual T (Pi.single 0 1) (Fin.castLE hmN) E r i = E r i := by
  have hp0 := aeval_finPolynomial_mulVec_apply_eq_zero hT
    (matchingCoeff (krylovHeadMatrix T (Pi.single 0 1) (Fin.castLE hmN))
      (fun s j => E s (Fin.castLE hmN j)) r) hi
  rw [← aeval_finPolynomial_mulVec] at hp0
  simp only [matchingResidual, matchingFamily, Pi.sub_apply, Matrix.mulVec_single_one,
    Matrix.col_apply] at *
  rw [hp0, sub_zero]

/-- The derivative residual also vanishes at every matched coordinate. -/
theorem matchingResidualDeriv_apply_of_lt {N m : ℕ} [NeZero N] (hmN : m ≤ N)
    {T : Matrix (Fin N) (Fin N) 𝕜} (hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1)
      (Fin.castLE hmN)).det) (E' : ℝ → Fin N → 𝕜) (r : ℝ) (i : Fin N)
    (hi : ∃ j : Fin m, Fin.castLE hmN j = i) :
    matchingResidualDeriv T (Pi.single 0 1) (Fin.castLE hmN) E' r i = 0 := by
  obtain ⟨j, rfl⟩ := hi
  have hs := congrFun (mulVec_matchingCoeff_apply hV
    (fun s j => E' s (Fin.castLE hmN j)) r) j
  exact sub_eq_zero.mpr hs.symm

/-- If the target satisfies `E' = -T E`, its derivative residual agrees with `-T E` from index
`m` onward. -/
theorem matchingResidualDeriv_apply_of_ge {N m : ℕ} [NeZero N] (hmN : m ≤ N)
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T)
    (E E' : ℝ → Fin N → 𝕜) (hE' : ∀ r, E' r = -(T *ᵥ E r)) (r : ℝ)
    (i : Fin N) (hi : m ≤ (i : ℕ)) :
    matchingResidualDeriv T (Pi.single 0 1) (Fin.castLE hmN) E' r i = -(T *ᵥ E r) i := by
  have hp0 := aeval_finPolynomial_mulVec_apply_eq_zero hT
    (matchingFamilyDerivCoeff T (Pi.single 0 1) (Fin.castLE hmN) E' r) hi
  simp [matchingResidualDeriv, hE' r, hp0]

/-- The residual-defect operator is the negative of the actual matching-polynomial operator. -/
theorem matchingResidual_operator_eq_neg {N m : ℕ} [NeZero N] (hmN : m ≤ N)
    {T : Matrix (Fin N) (Fin N) 𝕜} (E E' : ℝ → Fin N → 𝕜)
    (hE' : ∀ r, E' r = -(T *ᵥ E r)) (r : ℝ) :
    T *ᵥ matchingResidual T (Pi.single 0 1) (Fin.castLE hmN) E r +
        matchingResidualDeriv T (Pi.single 0 1) (Fin.castLE hmN) E' r =
      -(T *ᵥ (Polynomial.aeval T
          (matchingFamily T (Pi.single 0 1) (Fin.castLE hmN) E r) *ᵥ Pi.single 0 1) +
        krylovVandermonde T (Pi.single 0 1) m *ᵥ
          matchingFamilyDerivCoeff T (Pi.single 0 1) (Fin.castLE hmN) E' r) := by
  rw [matchingResidual, matchingResidualDeriv, hE' r, Matrix.mulVec_sub]
  abel

private theorem norm_toLp_le_of_eq_tail_aux {N m : ℕ} (u v : Fin N → 𝕜)
    (hulow : ∀ i : Fin N, (i : ℕ) < m → u i = 0)
    (huvtail : ∀ i : Fin N, m ≤ (i : ℕ) → u i = v i) :
    ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v‖ := by
  apply EuclideanSpace.norm_toLp_le_norm_toLp
  intro i
  by_cases hi : (i : ℕ) < m
  · rw [hulow i hi, norm_zero]
    exact norm_nonneg _
  · rw [huvtail i (le_of_not_gt hi)]

private theorem cfc_sub_aeval_mulVec_single_apply_of_natDegree_lt_aux {N : ℕ} [NeZero N]
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T) (f : ℝ → ℝ)
    {p : ℝ[X]} {i : Fin N} (hi : p.natDegree < (i : ℕ)) :
    (cfc f T *ᵥ Pi.single 0 1 - aeval T p *ᵥ Pi.single 0 1) i =
      (cfc f T *ᵥ Pi.single 0 1) i := by
  simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    hT.aeval_apply_zero_eq_zero hi, sub_zero]

private theorem norm_cfc_mulVec_single_apply_succ_le_polyDefectNat_aux {N d : ℕ} [NeZero N]
    (hdN : d + 1 < N) {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T) (f : ℝ → ℝ) :
    ‖(cfc f T *ᵥ Pi.single 0 1) (⟨d + 1, hdN⟩ : Fin N)‖ ≤
      polyDefectNat T (Pi.single 0 1) f d := by
  rw [polyDefectNat_eq_polyDefect]
  refine norm_le_polyDefect_of_forall_apply_eq (⟨d + 1, hdN⟩ : Fin N) _ ?_
  intro p hp
  exact cfc_sub_aeval_mulVec_single_apply_of_natDegree_lt_aux hT f
    (lt_of_le_of_lt (Polynomial.natDegree_le_of_degree_le hp) (by simp))

private theorem norm_toLp_le_polyDefectNat_of_tridiagonal_support_aux {N d : ℕ} [NeZero N]
    {T : Matrix (Fin N) (Fin N) 𝕜} (hT : IsTridiagonal T) (f : ℝ → ℝ)
    (v : Fin N → 𝕜) (hvlow : ∀ i : Fin N, (i : ℕ) < d + 2 → v i = 0)
    (hvtail : ∀ i : Fin N, d + 2 ≤ (i : ℕ) → v i = (cfc f T *ᵥ Pi.single 0 1) i) :
    ‖WithLp.toLp 2 v‖ ≤ polyDefectNat T (Pi.single 0 1) f d := by
  rw [polyDefectNat_eq_polyDefect]
  apply le_polyDefect
  intro p hp
  apply norm_toLp_le_of_eq_tail_aux v _ hvlow
  intro i hi
  rw [hvtail i hi]
  exact (cfc_sub_aeval_mulVec_single_apply_of_natDegree_lt_aux hT f
    (lt_of_le_of_lt (Polynomial.natDegree_le_of_degree_le hp) (by omega))).symm

private theorem norm_toLp_mulVec_add_le_two_specNorm_add_boundary_aux
    {N d : ℕ} [NeZero N] (hdN : d + 2 < N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) (f : ℝ → ℝ) (v v' : Fin N → 𝕜)
    (hvlow : ∀ i : Fin N, (i : ℕ) < d + 2 → v i = 0)
    (hvtail : ∀ i : Fin N, d + 2 ≤ (i : ℕ) → v i = (cfc f T *ᵥ Pi.single 0 1) i)
    (hv'low : ∀ i : Fin N, (i : ℕ) < d + 2 → v' i = 0)
    (hv'tail : ∀ i : Fin N, d + 2 ≤ (i : ℕ) →
      v' i = -(T *ᵥ (cfc f T *ᵥ Pi.single 0 1)) i) :
    ‖WithLp.toLp 2 (T *ᵥ v + v')‖ ≤
      (2 * specNorm T + ‖T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N)‖) *
        polyDefectNat T (Pi.single 0 1) f d := by
  let E : Fin N → 𝕜 := cfc f T *ᵥ Pi.single 0 1
  let a : 𝕜 := T (⟨d + 2, hdN⟩ : Fin N) (⟨d + 1, by omega⟩ : Fin N)
  have hbase : ‖WithLp.toLp 2 (T *ᵥ v + v')‖ ≤
      2 * specNorm T * ‖WithLp.toLp 2 v‖ + ‖a * E (⟨d + 1, by omega⟩ : Fin N)‖ := by
    exact norm_toLp_mulVec_add_le_tridiagonal (m := d + 2) (by omega) hdN hT E v v'
      hvlow hvtail hv'low hv'tail
  have hv := norm_toLp_le_polyDefectNat_of_tridiagonal_support_aux hT f v hvlow hvtail
  have he := norm_cfc_mulVec_single_apply_succ_le_polyDefectNat_aux
    (d := d) (by omega : d + 1 < N) hT f
  have hmul : ‖a * E (⟨d + 1, by omega⟩ : Fin N)‖ ≤
      ‖a‖ * polyDefectNat T (Pi.single 0 1) f d := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg a)
  apply hbase.trans
  calc
    2 * specNorm T * ‖WithLp.toLp 2 v‖ + ‖a * E (⟨d + 1, by omega⟩ : Fin N)‖ ≤
        2 * specNorm T * polyDefectNat T (Pi.single 0 1) f d +
          ‖a‖ * polyDefectNat T (Pi.single 0 1) f d := by
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) hmul
    _ = (2 * specNorm T + ‖a‖) * polyDefectNat T (Pi.single 0 1) f d := by ring

/-- The actual matching-polynomial defect operator satisfies DGK's pointwise F7 bound. -/
theorem norm_toLp_matchingFamily_operator_le_polyDefectNat {N m : ℕ} [NeZero N]
    (hm : 1 < m) (hmN : m < N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T)
    (hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1) (Fin.castLE hmN.le)).det)
    (f : ℝ → ℝ → ℝ) (E E' : ℝ → Fin N → 𝕜)
    (hE : ∀ r, E r = cfc (f r) T *ᵥ Pi.single 0 1)
    (hE' : ∀ r, E' r = -(T *ᵥ E r)) (r : ℝ) :
    ‖WithLp.toLp 2
      (T *ᵥ (Polynomial.aeval T
          (matchingFamily T (Pi.single 0 1) (Fin.castLE hmN.le) E r) *ᵥ Pi.single 0 1) +
        krylovVandermonde T (Pi.single 0 1) m *ᵥ
          matchingFamilyDerivCoeff T (Pi.single 0 1) (Fin.castLE hmN.le) E' r)‖ ≤
      (2 * specNorm T + ‖T ⟨m, hmN⟩ ⟨m - 1, by omega⟩‖) *
        polyDefectNat T (Pi.single 0 1) (f r) (m - 2) := by
  have hbound := norm_toLp_mulVec_add_le_two_specNorm_add_boundary_aux
    (d := m - 2) (by omega : m - 2 + 2 < N) hT (f r)
    (matchingResidual T (Pi.single 0 1) (Fin.castLE hmN.le) E r)
    (matchingResidualDeriv T (Pi.single 0 1) (Fin.castLE hmN.le) E' r)
    (fun i hi => matchingResidual_apply_of_lt hmN.le hV E r i
      ⟨⟨(i : ℕ), by omega⟩, Fin.ext rfl⟩)
    (fun i hi => (matchingResidual_apply_of_ge hmN.le hT E r i (by omega)).trans
      (congrFun (hE r) i))
    (fun i hi => matchingResidualDeriv_apply_of_lt hmN.le hV E' r i
      ⟨⟨(i : ℕ), by omega⟩, Fin.ext rfl⟩)
    (fun i hi => by
      rw [matchingResidualDeriv_apply_of_ge hmN.le hT E E' hE' r i (by omega), hE r])
  calc
    _ = ‖WithLp.toLp 2
        (T *ᵥ matchingResidual T (Pi.single 0 1) (Fin.castLE hmN.le) E r +
          matchingResidualDeriv T (Pi.single 0 1) (Fin.castLE hmN.le) E' r)‖ := by
      rw [matchingResidual_operator_eq_neg hmN.le E E' hE' r, WithLp.toLp_neg, norm_neg]
    _ ≤ _ := by
      simpa only [Nat.sub_add_cancel (by omega : 2 ≤ m),
        show m - 2 + 1 = m - 1 by omega] using hbound

end NLAlib

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Before breakdown, the leading Krylov system of a Lanczos tridiagonal is invertible. -/
theorem isUnit_det_krylovHeadMatrix_lanczosTridiagonal_castLE {N m : ℕ} [NeZero N]
    (hmN : m ≤ N) {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜)
    (hN : N ≤ krylovGrade A b) :
    IsUnit (krylovHeadMatrix (lanczosTridiagonal A b N) (Pi.single 0 1)
      (Fin.castLE hmN)).det := by
  apply isUnit_det_krylovHeadMatrix_castLE hmN (isTridiagonal_lanczosTridiagonal A b N)
  · intro p i hi
    exact (isTridiagonal_lanczosTridiagonal A b N).pow_apply_eq_zero_of_add_lt p
      (by simpa using hi)
  · intro j hj
    have hb := hA.lanczosState_beta_succ_pos b (j := j) (by omega)
    simp only [lanczosTridiagonal, Matrix.of_apply]
    have hne : (⟨j + 1, hj⟩ : Fin N) ≠ ⟨j, by omega⟩ :=
      Fin.ne_of_val_ne (by simp)
    rw [if_neg hne]
    simp only [if_true, RCLike.ofReal_ne_zero]
    exact ne_of_gt hb

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The matching residual is differentiable, with derivative given by the triangular solve applied
to the target derivative. -/
theorem hasDerivAt_matchingResidual {m : ℕ} (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E E' : ℝ → n → 𝕜) (r : ℝ)
    (hE : HasDerivAt E (E' r) r) :
    HasDerivAt (matchingResidual T e ρ E) (matchingResidualDeriv T e ρ E' r) r := by
  have hp := hasDerivAt_aeval_matchingFamily_mulVec T e ρ E E' r
    (fun i => hasDerivAt_pi.1 hE (ρ i))
  change HasDerivAt (E - fun s => Polynomial.aeval T (matchingFamily T e ρ E s) *ᵥ e)
    (matchingResidualDeriv T e ρ E' r) r
  exact hE.sub hp

/-- If the target starts at `e`, the matching residual starts at zero. -/
theorem matchingResidual_zero {m : ℕ} (hm : 0 < m) (T : Matrix n n 𝕜) (e : n → 𝕜)
    (ρ : Fin m → n) (E : ℝ → n → 𝕜) (hE : E 0 = e)
    (hV : IsUnit (krylovHeadMatrix T e ρ).det) :
    matchingResidual T e ρ E 0 = 0 := by
  simp [matchingResidual, matchingFamily_zero hm T e ρ E hE hV, hE]

end NLAlib
