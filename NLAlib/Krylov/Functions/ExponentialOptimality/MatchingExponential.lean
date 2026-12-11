/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.DefectODEScalar
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamily
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingCurve

/-!
# Matching-family exponential defect estimate

The concrete matching family, evaluated on a leading tridiagonal block,
satisfies every analytic hypothesis of the defect ODE.  This file packages the
resulting final-coordinate bound in a form convenient for the DGK assembly.

## Main results

* `norm_exp_last_le_mul_of_matchingFamily`
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The concrete matching family gives the full-block final-coordinate
exponential bound, with the time factor on the right. -/
theorem norm_exp_last_le_mul_of_matchingFamily {N m : ℕ} [NeZero N]
    (hm2 : 2 ≤ m) (hmn : m + 1 ≤ N) {T : Matrix (Fin N) (Fin N) 𝕜}
    (hT : IsTridiagonal T) (hTherm : T.IsHermitian)
    (hS : (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).PosSemidef)
    (hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1) (Fin.castLE (Nat.le_of_succ_le hmn))).det)
    {D : ℝ} (hD : ∀ r, polyDefectNat T (Pi.single 0 1)
      (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤ D)
    {s : ℝ} (hs : 0 ≤ s) :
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
  have hmain := norm_exp_last_le_mul_of_matching_residual_scalar
    (R := 𝕜) hm2 hmn hT hS p q hpdeg hqdeg hpderiv hp0 hgcont hmatch hqmatch hD hs
  exact hmain.trans_eq (by ring)

end NLAlib
