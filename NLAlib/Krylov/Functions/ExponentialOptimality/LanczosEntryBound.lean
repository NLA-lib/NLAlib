/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.AssemblyCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamilyODEIcc

/-!
# The Lanczos last-entry bound at the peak polynomial defect

This is the F6/F7 interface consumed directly by the final DGK assembly.

## Main results

* `lanczosLastEntryNorm_le_of_krylovGrade_le_analysis`
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Before the Krylov grade, the compressed final exponential coordinate is
bounded by the peak degree-`(k-3)` polynomial defect. -/
theorem lanczosLastEntryNorm_le_of_krylovGrade_le_analysis
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k q : ℕ} (hk : 3 ≤ k)
    (hkgrade : k ≤ krylovGrade A b) (hq : q + 1 = krylovGrade A b) :
    ∀ s : ↥(Set.Icc 0 t), lanczosLastEntryNorm A b (k - 1) s ≤ s *
      ((2 * specNorm (lanczosTridiagonal A b (q + 1)) +
        (lanczosState A b (k - 1)).beta) *
        peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t (k - 3)) := by
  intro s
  let m := k - 1
  let N := q + 1
  let T : Matrix (Fin N) (Fin N) 𝕜 := lanczosTridiagonal A b N
  have hm2 : 2 ≤ m := by omega
  have hmn : m + 1 ≤ N := by dsimp [m, N]; omega
  have hm : 0 < m := by omega
  have hmN : m < N := by dsimp [m, N]; omega
  have hN : N ≤ krylovGrade A b := by exact hq.le
  have hT0 : T.PosSemidef := hA0.posSemidef_lanczosTridiagonal b N
  have hblock : T.submatrix (Fin.castLE hmn) (Fin.castLE hmn) =
      lanczosTridiagonal A b (m + 1) :=
    lanczosTridiagonal_submatrix_castLE A b hmn
  have hS : (T.submatrix (Fin.castLE hmn) (Fin.castLE hmn)).PosSemidef := by
    rw [hblock]
    exact hA0.posSemidef_lanczosTridiagonal b (m + 1)
  have hV : IsUnit (krylovHeadMatrix T (Pi.single 0 1)
      (Fin.castLE (Nat.le_of_succ_le hmn))).det := by
    exact isUnit_det_krylovHeadMatrix_lanczosTridiagonal_castLE
      (Nat.le_of_succ_le hmn) hA b hN
  have hD : ∀ r ∈ Set.Icc (0 : ℝ) (s : ℝ), polyDefectNat T (Pi.single 0 1)
      (fun x : ℝ => Real.exp (-r * x)) (m - 2) ≤
        peakExpDefect T (Pi.single 0 1) t (k - 3) := by
    intro r hr
    have hrt : r ∈ Set.Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans s.property.2⟩
    rw [show m - 2 = k - 3 by dsimp [m]; omega,
      show peakExpDefect T (Pi.single 0 1) t (k - 3) =
        peakExpDefect (lanczosTridiagonal A b N) (Pi.single 0 1) t (k - 3) by rfl,
      ← expDefect_eq_polyDefectNat]
    exact expDefect_le_peakExpDefect hT0 ht (Pi.single 0 1) (k - 3) ⟨r, hrt⟩
  have hmain := norm_exp_last_le_mul_of_matchingFamily_on_Icc hm2 hmn
    (isTridiagonal_lanczosTridiagonal A b N)
    (hA.isHermitian_lanczosTridiagonal b N) hS hV hD s.property.1
  rw [hblock, norm_lanczosTridiagonal_subdiagonal A b hm hmN] at hmain
  have hk1 : k - 1 + 1 = k := by omega
  simpa only [lanczosLastEntryNorm, hk1] using hmain

end NLAlib
