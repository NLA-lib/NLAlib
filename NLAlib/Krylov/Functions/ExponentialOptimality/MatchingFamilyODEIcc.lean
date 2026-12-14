/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingExponential

/-!
# Interval-local matching-family defect bounds

The matching machinery only needs lower-degree defect bounds on the Duhamel integration
interval. These variants make that locality explicit so that a peak on `[0,s]` can be used.

## Main results

* `norm_exp_last_le_mul_of_matching_residual_scalar_on_Icc`
* `norm_exp_last_le_mul_of_matchingFamily_on_Icc`
-/

@[expose] public section

open Polynomial NormedSpace
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 R : Type*} [RCLike 𝕜] [CommSemiring R] [Algebra R 𝕜]

/-- Full-block version of the last-coordinate defect estimate. The smaller block is the
leading `(m+1)` by `(m+1)` compression, and the full matching residual supplies the uniform
lower-degree defect bound. -/
theorem norm_exp_last_le_mul_of_matching_residual_scalar_on_Icc {N m : ℕ} [NeZero N]
    (hm2 : 2 ≤ m) (hmn : m + 1 ≤ N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T)
    (hS : (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).PosSemidef)
    (p q : ℝ → R[X])
    (hpdeg : ∀ r, (p r).degree < (m : WithBot ℕ))
    (hqdeg : ∀ r, (q r).degree < (m : WithBot ℕ))
    (hpderiv : ∀ r, HasDerivAt
      (fun u => WithLp.toLp 2
        (aeval (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) (p u) *ᵥ Pi.single 0 1))
      (WithLp.toLp 2
        (aeval (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) (q r) *ᵥ Pi.single 0 1)) r)
    (hp0 : p 0 = 1)
    (hgcont : Continuous fun r => WithLp.toLp 2
      (((T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) *
        aeval (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) (p r) +
        aeval (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) (q r)) *ᵥ Pi.single 0 1))
    (hmatch : ∀ (r : ℝ) (i : Fin N), (i : ℕ) < m →
      (cfc (fun x : ℝ => Real.exp (-r * x)) T *ᵥ Pi.single 0 1 -
        aeval T (p r) *ᵥ Pi.single 0 1) i = 0)
    (hqmatch : ∀ (r : ℝ) (i : Fin N), (i : ℕ) < m →
      (-(T *ᵥ (cfc (fun x : ℝ => Real.exp (-r * x)) T *ᵥ Pi.single 0 1)) -
        aeval T (q r) *ᵥ Pi.single 0 1) i = 0)
    {D s : ℝ} (hD : ∀ r ∈ Set.Icc 0 s, polyDefectNat T (Pi.single 0 1)
      (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤ D)
    (hs : 0 ≤ s) :
    ‖(cfc (fun x : ℝ => Real.exp (-s * x))
      (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) *ᵥ Pi.single 0 1) (Fin.last m)‖ ≤
      ((2 * specNorm T + ‖T (⟨m, by omega⟩ : Fin N) (⟨m - 1, by omega⟩ : Fin N)‖) * D) * s := by
  let S := T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)
  have hm : m < N := by omega
  have hStri : IsTridiagonal S := hT.submatrix_castLE hmn
  have hpNat (r : ℝ) : (p r).natDegree < m := by
    by_cases hzero : p r = 0
    · simp [hzero]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr (hpdeg r)
  have hqNat (r : ℝ) : (q r).natDegree < m := by
    by_cases hzero : q r = 0
    · simp [hzero]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr (hqdeg r)
  have hzero : Fin.castLE hmn (0 : Fin (m + 1)) = (0 : Fin N) := by
    apply Fin.ext
    simp
  apply norm_exp_last_le_mul_of_matching_ode_scalar hS hStri p q hpdeg hpderiv hp0 hgcont hs
  intro r hr
  have hpr := hpNat r
  have hqr := hqNat r
  have htransfer : ‖WithLp.toLp 2 ((S * aeval S (p r) + aeval S (q r)) *ᵥ
        Pi.single 0 1)‖ = ‖WithLp.toLp 2
        ((T * aeval T (p r) + aeval T (q r)) *ᵥ Pi.single 0 1)‖ := by
    simpa only [S, hzero] using
      (hT.norm_toLp_mul_aeval_add_aeval_mulVec_single_submatrix_castLE hmn
        (p := p r) (q := q r) (0 : Fin (m + 1)) (by simp; omega) (by simp; omega)).symm
  rw [htransfer]
  let E : Fin N → 𝕜 := cfc (fun x : ℝ => Real.exp (-r * x)) T *ᵥ Pi.single 0 1
  let v : Fin N → 𝕜 := E - aeval T (p r) *ᵥ Pi.single 0 1
  let v' : Fin N → 𝕜 := -(T *ᵥ E) - aeval T (q r) *ᵥ Pi.single 0 1
  have hdtail : ∀ i : Fin N, m ≤ (i : ℕ) → v' i = -(T *ᵥ E) i := by
    intro i hi
    have hq0 : (aeval T (q r) *ᵥ Pi.single 0 1) i = 0 := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact hT.aeval_apply_zero_eq_zero (by omega)
    change (-(T *ᵥ E) - aeval T (q r) *ᵥ Pi.single 0 1) i = -(T *ᵥ E) i
    rw [Pi.sub_apply, hq0, sub_zero]
    rfl
  have hop : (T * aeval T (p r) + aeval T (q r)) *ᵥ Pi.single 0 1 = -(T *ᵥ v + v') := by
    simp only [v, v', E, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  rw [hop, WithLp.toLp_neg, norm_neg]
  have hvlow : ∀ i : Fin N, (i : ℕ) < m - 2 + 2 → v i = 0 := by
    intro i hi
    exact hmatch r i (by omega)
  have hvtail : ∀ i : Fin N, m - 2 + 2 ≤ (i : ℕ) → v i = E i := by
    intro i hi
    have hp0 : (aeval T (p r) *ᵥ Pi.single 0 1) i = 0 := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact hT.aeval_apply_zero_eq_zero (by omega)
    change (E - aeval T (p r) *ᵥ Pi.single 0 1) i = E i
    rw [Pi.sub_apply, hp0, sub_zero]
  have hv'low : ∀ i : Fin N, (i : ℕ) < m - 2 + 2 → v' i = 0 := by
    intro i hi
    exact hqmatch r i (by omega)
  have hv'tail : ∀ i : Fin N, m - 2 + 2 ≤ (i : ℕ) → v' i = -(T *ᵥ E) i := by
    intro i hi
    exact hdtail i (by omega)
  have hmain := norm_toLp_mulVec_add_le_two_specNorm_add_boundary_mul_polyDefectNat
    (d := m - 2) (by omega) hT (fun x : ℝ => Real.exp (-r * x)) v v'
    hvlow hvtail hv'low hv'tail
  have hmain' : ‖WithLp.toLp 2 (T *ᵥ v + v')‖ ≤
      (2 * specNorm T + ‖T (⟨m, hm⟩ : Fin N) (⟨m - 1, by omega⟩ : Fin N)‖) *
        polyDefectNat T (Pi.single 0 1) (fun x : ℝ => Real.exp (-r * x)) (m - 2) := by
    simpa only [Nat.sub_add_cancel hm2, show m - 2 + 1 = m - 1 by omega] using hmain
  apply hmain'.trans
  exact mul_le_mul_of_nonneg_left (hD r hr) (by positivity)



/-- The concrete matching family gives the full-block final-coordinate
exponential bound, with the time factor on the right. -/
theorem norm_exp_last_le_mul_of_matchingFamily_on_Icc {N m : ℕ} [NeZero N]
    (hm2 : 2 ≤ m) (hmn : m + 1 ≤ N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) (hTherm : T.IsHermitian)
    (hS : (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).PosSemidef)
    (hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1) (Fin.castLE (Nat.le_of_succ_le hmn))).det)
    {D s : ℝ} (hD : ∀ r ∈ Set.Icc 0 s, polyDefectNat T (Pi.single 0 1)
      (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤ D)
    (hs : 0 ≤ s) :
    ‖(cfc (fun x : ℝ => Real.exp (-s * x))
      (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)) *ᵥ Pi.single 0 1) (Fin.last m)‖ ≤
      s * ((2 * specNorm T + ‖T (⟨m, by omega⟩ : Fin N)
        (⟨m - 1, by omega⟩ : Fin N)‖) * D) := by
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)
  let ρ : Fin m → Fin N := Fin.castLE (Nat.le_of_succ_le hmn)
  let E : ℝ → Fin N → 𝕜 := fun r =>
    cfc (fun x : ℝ => Real.exp (-r * x)) T *ᵥ Pi.single 0 1
  let E' : ℝ → Fin N → 𝕜 := fun r => -(T *ᵥ E r)
  let p : ℝ → 𝕜[X] := matchingFamily T (Pi.single 0 1) ρ E
  let q : ℝ → 𝕜[X] := matchingFamilyDerivative T (Pi.single 0 1) ρ E'
  let y : ℝ → Fin m → 𝕜 := fun r i => E r (ρ i)
  let y' : ℝ → Fin m → 𝕜 := fun r i => E' r (ρ i)
  have hEderiv (r : ℝ) : HasDerivAt E (E' r) r := by
    have h := hasDerivAt_ofLp_two
      (hTherm.hasDerivAt_toLp_cfc_exp_neg_mulVec (Pi.single 0 1) r)
    simpa only [E, E', Matrix.neg_mulVec, ← WithLp.toLp_neg,
      WithLp.ofLp_toLp, toEuclideanCLMReal_toLp] using h
  have hEcont : Continuous E :=
    continuous_iff_continuousAt.2 fun r => (hEderiv r).continuousAt
  have hE'cont : Continuous E' := by
    exact (continuous_fixed_mulVec T E hEcont).neg
  have hy (r : ℝ) (i : Fin m) : HasDerivAt (fun u => y u i) (y' r i) r := by
    exact hasDerivAt_pi.1 (hEderiv r) (ρ i)
  have hycont : Continuous y :=
    continuous_pi fun i => (continuous_apply (ρ i)).comp hEcont
  have hy'cont : Continuous y' :=
    continuous_pi fun i => (continuous_apply (ρ i)).comp hE'cont
  have hpderiv (r : ℝ) : HasDerivAt
      (fun u => WithLp.toLp 2 (aeval S (p u) *ᵥ Pi.single 0 1))
      (WithLp.toLp 2 (aeval S (q r) *ᵥ Pi.single 0 1)) r := by
    have h := hasDerivAt_toLp_two (hasDerivAt_aeval_finPolynomial_matchingCoeff
      (krylovHeadMatrix T (Pi.single 0 1) ρ) y y' r S (Pi.single 0 1) (hy r))
    simpa only [p, q, matchingFamily, matchingFamilyDerivative, y, y',
      matchingFamilyDerivCoeff] using h
  have hp0 : p 0 = 1 := by
    have hE0 : E 0 = Pi.single (0 : Fin N) (1 : 𝕜) := by
      exact hTherm.cfc_exp_neg_zero_mulVec (Pi.single 0 1)
    simpa only [p] using
      matchingFamily_zero (by omega : 0 < m) T (Pi.single 0 1) ρ E hE0 hV
  have hpdeg (r : ℝ) : (p r).degree < (m : WithBot ℕ) := by
    exact degree_matchingFamily_lt T (Pi.single 0 1) ρ E r
  have hqdeg (r : ℝ) : (q r).degree < (m : WithBot ℕ) := by
    exact degree_matchingFamilyDerivative_lt T (Pi.single 0 1) ρ E' r
  have hgcont : Continuous fun r => WithLp.toLp 2
      ((S * aeval S (p r) + aeval S (q r)) *ᵥ Pi.single 0 1) := by
    have hpcont : Continuous (fun r => aeval S (p r) *ᵥ Pi.single 0 1) := by
      simpa only [p, matchingFamily, y] using
        continuous_aeval_finPolynomial_matchingCoeff
          (krylovHeadMatrix T (Pi.single 0 1) ρ) y hycont S (Pi.single 0 1)
    have hqcont : Continuous (fun r => aeval S (q r) *ᵥ Pi.single 0 1) := by
      simpa only [q, matchingFamilyDerivative, y', matchingFamilyDerivCoeff] using
        continuous_aeval_finPolynomial_matchingCoeff
          (krylovHeadMatrix T (Pi.single 0 1) ρ) y' hy'cont S (Pi.single 0 1)
    have hcont := (PiLp.continuous_toLp 2 _).comp
      ((continuous_fixed_mulVec S _ hpcont).add hqcont)
    apply hcont.congr
    intro r
    simp only [Function.comp_apply, Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hmatch : ∀ (r : ℝ) (i : Fin N), (i : ℕ) < m →
      (E r - aeval T (p r) *ᵥ Pi.single 0 1) i = 0 := by
    intro r i hi
    let j : Fin m := ⟨i, hi⟩
    have hij : ρ j = i := Fin.ext rfl
    rw [← hij]
    simp only [p, E, Pi.sub_apply]
    rw [aeval_matchingFamily_mulVec_apply T (Pi.single 0 1) ρ E hV r j, sub_self]
  have hqmatch : ∀ (r : ℝ) (i : Fin N), (i : ℕ) < m →
      (E' r - aeval T (q r) *ᵥ Pi.single 0 1) i = 0 := by
    intro r i hi
    let j : Fin m := ⟨i, hi⟩
    have hij : ρ j = i := Fin.ext rfl
    have hzero := matchingResidualDeriv_apply_of_lt (Nat.le_of_succ_le hmn) hV E' r i
      ⟨j, hij⟩
    rw [← hij] at hzero ⊢
    simpa only [q, E', matchingResidualDeriv, aeval_matchingFamilyDerivative_mulVec] using hzero
  have hmain := norm_exp_last_le_mul_of_matching_residual_scalar_on_Icc
    (R := 𝕜) hm2 hmn hT hS p q hpdeg hqdeg hpderiv hp0 hgcont hmatch hqmatch hD hs
  exact hmain.trans_eq (by ring)



end NLAlib
