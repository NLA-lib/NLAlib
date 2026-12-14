/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamilyODEIcc

/-!
# The Lanczos matching-family defect ODE

The Lanczos specialization of the matching-family last-entry estimate.

## Main results

* `Matrix.IsHermitian.norm_exp_last_lanczosTridiagonal_le_mul`
* `Matrix.IsHermitian.norm_exp_last_lanczosTridiagonal_le_mul_beta`
-/

@[expose] public section

open Polynomial NormedSpace
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Lanczos specialization of the last-entry estimate, before breakdown.  The full compression
has size `N`; the exponential on the left uses the leading block of size `m + 1`. -/
theorem _root_.Matrix.IsHermitian.norm_exp_last_lanczosTridiagonal_le_mul
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hA0 : A.PosSemidef) (b : n → 𝕜)
    {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hmn : m + 1 ≤ N) (hN : N ≤ krylovGrade A b)
    {D s : ℝ} (hD : ∀ r ∈ Set.Icc 0 s,
      polyDefectNat (lanczosTridiagonal A b N) (Pi.single 0 1)
        (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤ D)
    (hs : 0 ≤ s) :
    ‖(cfc (fun x : ℝ => Real.exp (-s * x)) (lanczosTridiagonal A b (m + 1)) *ᵥ
        Pi.single 0 1) (Fin.last m)‖ ≤
      ((2 * specNorm (lanczosTridiagonal A b N) +
        ‖lanczosTridiagonal A b N (⟨m, by omega⟩ : Fin N)
          (⟨m - 1, by omega⟩ : Fin N)‖) * D) * s := by
  let T := lanczosTridiagonal A b N
  have hblock : T.submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      lanczosTridiagonal A b (m + 1) := by
    exact lanczosTridiagonal_submatrix_castLE A b hmn
  have hS : (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).PosSemidef := by
    rw [hblock]
    exact hA0.posSemidef_lanczosTridiagonal b (m + 1)
  have hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1)
      (Fin.castLE (show m ≤ N by omega))).det := by
    exact isUnit_det_krylovHeadMatrix_lanczosTridiagonal_castLE
      (show m ≤ N by omega) hA b hN
  have hmain := norm_exp_last_le_mul_of_matchingFamily_on_Icc hm2 hmn
    (isTridiagonal_lanczosTridiagonal A b N) (hA.isHermitian_lanczosTridiagonal b N)
    hS hV hD hs
  rw [← hblock]
  exact hmain.trans_eq (by ring)

/-- The same Lanczos last-entry bound with the coupling written as `β_m` and the time factor
first, matching the final exponential-optimality assembly. -/
theorem _root_.Matrix.IsHermitian.norm_exp_last_lanczosTridiagonal_le_mul_beta
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hA0 : A.PosSemidef) (b : n → 𝕜)
    {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hmn : m + 1 ≤ N) (hN : N ≤ krylovGrade A b)
    {D s : ℝ} (hD : ∀ r ∈ Set.Icc 0 s,
      polyDefectNat (lanczosTridiagonal A b N) (Pi.single 0 1)
        (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤ D)
    (hs : 0 ≤ s) :
    ‖(cfc (fun x : ℝ => Real.exp (-s * x)) (lanczosTridiagonal A b (m + 1)) *ᵥ
        Pi.single 0 1) (Fin.last m)‖ ≤
      s * ((2 * specNorm (lanczosTridiagonal A b N) + (lanczosState A b m).beta) * D) := by
  have hmain := hA.norm_exp_last_lanczosTridiagonal_le_mul hA0 b hm2 hmn hN hD hs
  have hbeta := norm_lanczosTridiagonal_subdiagonal A b (show 0 < m by omega)
    (show m < N by omega)
  rw [← hbeta]
  exact hmain.trans_eq (by ring)

end NLAlib
