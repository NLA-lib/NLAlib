/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.AssemblyCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamilyODE

/-!
# Exponential optimality of exact-arithmetic Lanczos-FA

The complete Druskin--Greenbaum--Knizhnerman equation (45).  The matching-family
last-entry estimate supplies the final comparison premise of the assembly layer.

## Main results

* `Matrix.IsHermitian.lanczosLastEntryNorm_le_peakExpDefect`
* `Matrix.IsHermitian.norm_exp_sub_lanczosFA_succ_le_of_krylovGrade_le`
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The last compressed-exponential entry is bounded by the peak polynomial defect. -/
theorem _root_.Matrix.IsHermitian.lanczosLastEntryNorm_le_peakExpDefect
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) (b : n → 𝕜)
    {q j : ℕ} (hq : q + 1 = krylovGrade A b) (hj : 3 ≤ j + 1)
    (hjN : j + 1 ≤ krylovGrade A b) {t : ℝ} (ht : 0 ≤ t) (s : ↥(Set.Icc 0 t)) :
    lanczosLastEntryNorm A b j s ≤ (s : ℝ) *
      ((2 * specNorm (lanczosTridiagonal A b (q + 1)) + (lanczosState A b j).beta) *
        peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t
          ((j + 1) - 3)) := by
  let _ : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
  have hdeg : j - 2 = (j + 1) - 3 := by omega
  have hmain := hA.norm_exp_last_lanczosTridiagonal_le_mul_beta hA0 b
    (N := q + 1) (m := j) (by omega) (by omega) (by omega)
    (D := peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t
      ((j + 1) - 3)) (s := (s : ℝ)) (by
      intro r hr
      have hrt : r ∈ Set.Icc 0 t := ⟨hr.1, hr.2.trans s.property.2⟩
      rw [← hdeg, ← expDefect_eq_polyDefectNat]
      exact expDefect_le_peakExpDefect
        (hA0.posSemidef_lanczosTridiagonal b (q + 1)) ht (Pi.single 0 1)
        ((j + 1) - 3) ⟨r, hrt⟩) s.property.1
  simpa only [lanczosLastEntryNorm, hdeg] using hmain

/-- The substantive before-breakdown case of equation (45), for a successor Lanczos index. -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_succ_le_of_krylovGrade_le
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (_hb : b ≠ 0) {j : ℕ} (hj : 3 ≤ j + 1) (hgrade : j + 1 ≤ krylovGrade A b)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b (j + 1))‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t ((j + 1) - 3) := by
  let q := krylovGrade A b - 1
  have hq : q + 1 = krylovGrade A b := by
    dsimp [q]
    omega
  apply norm_exp_sub_lanczosFA_succ_le_of_entry_bound hA hA0 b hq j ht
  intro s
  exact hA.lanczosLastEntryNorm_le_peakExpDefect hA0 b hq hj hgrade ht s

/-- **DGK98, equation (45): exponential optimality of exact-arithmetic Lanczos-FA.**
The polynomial infimum is indexed by its subtype to avoid the `sInf ∅ = 0` artifact of a
real-valued nested infimum over degree proofs. -/
theorem _root_.Matrix.IsHermitian.norm_exp_sub_lanczosFA_le
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) {b : n → 𝕜}
    (hb : b ≠ 0) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 3 ≤ k) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t (k - 3) := by
  apply norm_exp_sub_lanczosFA_le_peak_of_le_of_krylovGrade_le hA0 b ht k
  intro hgrade
  cases k with
  | zero => omega
  | succ j => exact hA.norm_exp_sub_lanczosFA_succ_le_of_krylovGrade_le hA0 hb hk hgrade ht

end NLAlib
