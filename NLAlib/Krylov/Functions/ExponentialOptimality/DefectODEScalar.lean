/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ExpCalculusCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.CfcBridge
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingDefect
public import NLAlib.Krylov.Functions.ExponentialOptimality.TridiagonalSupport

/-!
# Scalar-general tridiagonal defect ODE

This file turns the matching-polynomial ODE into a last-coordinate estimate.  The last
coordinate of the polynomial Krylov vector vanishes, so the exponential entry is an entry of
the residual.  Duhamel's contraction estimate bounds the residual by the uniform defect bound.

## Main results

* `norm_exp_last_le_mul_of_matching_ode_scalar`
* `norm_exp_last_le_mul_of_matching_residual_scalar`
-/

@[expose] public section

open Polynomial NormedSpace
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 R : Type*} [RCLike 𝕜] [CommSemiring R] [Algebra R 𝕜]

/-- **Last-coordinate estimate from the matching-polynomial defect ODE.** Here the block
has size `m+1`, so degree `<m` annihilates the last coordinate. -/
theorem norm_exp_last_le_mul_of_matching_ode_scalar {m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hS : S.PosSemidef)
    (hStri : IsTridiagonal S) (p q : ℝ → R[X])
    (hpdeg : ∀ r, (p r).degree < (m : WithBot ℕ))
    (hpderiv : ∀ r, HasDerivAt (fun u => WithLp.toLp 2 (aeval S (p u) *ᵥ Pi.single 0 1))
      (WithLp.toLp 2 (aeval S (q r) *ᵥ Pi.single 0 1)) r)
    (hp0 : p 0 = 1)
    (hgcont : Continuous fun r => WithLp.toLp 2
      ((S * aeval S (p r) + aeval S (q r)) *ᵥ Pi.single 0 1))
    {C s : ℝ} (hs : 0 ≤ s)
    (hC : ∀ r ∈ Set.Icc 0 s, ‖WithLp.toLp 2
      ((S * aeval S (p r) + aeval S (q r)) *ᵥ Pi.single 0 1)‖ ≤ C) :
    ‖(cfc (fun x : ℝ => Real.exp (-s * x)) S *ᵥ Pi.single 0 1) (Fin.last m)‖ ≤ C * s := by
  let L := toEuclideanCLMReal S
  let w : ℝ → EuclideanSpace 𝕜 (Fin (m + 1)) := fun r => WithLp.toLp 2
    (cfc (fun x : ℝ => Real.exp (-r * x)) S *ᵥ Pi.single 0 1 - aeval S (p r) *ᵥ Pi.single 0 1)
  let g : ℝ → EuclideanSpace 𝕜 (Fin (m + 1)) := fun r =>
    L (WithLp.toLp 2 (aeval S (p r) *ᵥ Pi.single 0 1)) +
      WithLp.toLp 2 (aeval S (q r) *ᵥ Pi.single 0 1)
  have hwderiv (r : ℝ) : HasDerivAt w (-L (w r) - g r) r := by
    have hexp := hS.isHermitian.hasDerivAt_toLp_cfc_exp_neg_mulVec
      (Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) r
    have hsub := hexp.sub (hpderiv r)
    have hwfun : w =
        (fun r => WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (-r * x)) S *ᵥ Pi.single 0 1)) -
          (fun u => WithLp.toLp 2 (aeval S (p u) *ᵥ Pi.single 0 1)) := by
      funext u
      exact WithLp.toLp_sub _ _ _
    rw [hwfun]
    refine hsub.congr_deriv ?_
    simp only [g, L, Pi.sub_apply, map_sub, toEuclideanCLMReal_toLp]
    abel
  have hg' : Continuous g := by
    have heq : g = fun r => WithLp.toLp 2
        ((S * aeval S (p r) + aeval S (q r)) *ᵥ Pi.single 0 1) := by
      funext r
      simp only [g, L, toEuclideanCLMReal_toLp, ← WithLp.toLp_add, Matrix.add_mulVec,
        Matrix.mulVec_mulVec]
    rw [heq]
    exact hgcont
  have hw0 : w 0 = 0 := by
    change WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (-(0 : ℝ) * x)) S *ᵥ Pi.single 0 1 -
      aeval S (p 0) *ᵥ Pi.single 0 1) = 0
    rw [hS.isHermitian.cfc_exp_neg_zero_mulVec, hp0, map_one, Matrix.one_mulVec, sub_self]
    exact WithLp.toLp_zero 2
  have hcontract : ∀ a : ℝ, a ≤ 0 → ‖exp (a • L)‖ ≤ 1 := by
    intro a ha
    exact hS.norm_exp_smul_toEuclideanCLMReal_le_one ha
  have hC' : ∀ r ∈ Set.Icc 0 s, ‖g r‖ ≤ C := by
    intro r hr
    have heq : g r = WithLp.toLp 2
        ((S * aeval S (p r) + aeval S (q r)) *ᵥ Pi.single 0 1) := by
      simp only [g, L, toEuclideanCLMReal_toLp, ← WithLp.toLp_add, Matrix.add_mulVec,
        Matrix.mulVec_mulVec]
    rw [heq]
    exact hC r hr
  have hw := norm_le_mul_of_hasDerivAt L w g hwderiv hg' hw0 hcontract hC' hs
  have hp0last (r : ℝ) : (aeval S (p r) *ᵥ Pi.single 0 1) (Fin.last m) = 0 := by
    by_cases hzero : p r = 0
    · simp [hzero]
    · apply hStri.aeval_last_mulVec_single_zero_eq_zero
      exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr (hpdeg r)
  have heq : (cfc (fun x : ℝ => Real.exp (-s * x)) S *ᵥ Pi.single 0 1) (Fin.last m) =
      (cfc (fun x : ℝ => Real.exp (-s * x)) S *ᵥ Pi.single 0 1 -
        aeval S (p s) *ᵥ Pi.single 0 1) (Fin.last m) := by
    rw [Pi.sub_apply, hp0last, sub_zero]
  rw [heq]
  calc
    ‖(cfc (fun x : ℝ => Real.exp (-s * x)) S *ᵥ Pi.single 0 1 -
        aeval S (p s) *ᵥ Pi.single 0 1) (Fin.last m)‖ ≤ ‖w s‖ := by
      exact PiLp.norm_apply_le (w s) (Fin.last m)
    _ ≤ C * s := hw

/-- Full-block version of the last-coordinate defect estimate. The smaller block is the
leading `(m+1)` by `(m+1)` compression, and the full matching residual supplies the uniform
lower-degree defect bound. -/
theorem norm_exp_last_le_mul_of_matching_residual_scalar {N m : ℕ} [NeZero N]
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
    {D : ℝ} (hD : ∀ r, polyDefectNat T (Pi.single 0 1)
      (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤ D)
    {s : ℝ} (hs : 0 ≤ s) :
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
  intro r _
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
  exact mul_le_mul_of_nonneg_left (hD r) (by positivity)

end NLAlib
