/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduleWork
public import NLAlib.Eigensolvers.SpectralSubdivision.Accuracy

/-!
# Accuracy budgets over the full subdivision depth

This calculation uses only the input dimension and rational requests. In particular it
also covers early completion and does not use measured backward errors to select a cap.

## Main results

* `NLAlib.SpectralSubdivision.conservativeSchedule_accuracy_budget` bounds accumulated
  errors for the two output factors, the root-label matching and the next grid cut.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

/-- At any reached depth the worst-case accumulated matrix error preserves the root
gap and grid margin and fits within a quarter of the requested original-input residual.
The accumulated basis error fits within an eighth of that tolerance.
[Colbrook2026, Sections 7–9], with conservative caps. -/
theorem conservativeSchedule_accuracy_budget {n : ℕ} (hn : 0 < n) {δ p : ℚ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) {j : ℕ}
    (hj : j ≤ (conservativeSchedule n δ p).depth) :
    let s : ℝ := 2 ^ schedule?.ceilLog (64 * n / (δ * p))
    let Δ := 34 * j * n / s ^ 150
    Δ ≤ (δ : ℝ) / 4 ∧ 6 * j / s ^ 2500 ≤ (δ : ℝ) / 8 ∧
      Δ ≤ (1 / s ^ 101) / (16 * n * s ^ 31) ∧ 16 * s ^ 31 * Δ ≤ 1 / s ^ 105 := by
  intro s Δ
  obtain ⟨hs, hnS, _, hδS, hL⟩ := conservativeSchedule_scale_bounds hn hδ hδ' hp hp'
  change 256 ≤ s at hs
  change (n : ℝ) ≤ s at hnS
  change 128 * (n : ℝ) ≤ s * δ at hδS
  change ((conservativeSchedule n δ p).depth : ℝ) ≤ s ^ 2 at hL
  have hjS : (j : ℝ) ≤ s ^ 2 := (Nat.cast_le.mpr hj).trans hL
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have δscale : 1 / s ≤ (δ : ℝ) / 8 := by
    rw [div_le_div_iff₀ hs0 (by norm_num)]
    linarith
  have hmono {x y : ℕ} (h : x ≤ y) : 1 / s ^ y ≤ 1 / s ^ x :=
    one_div_le_one_div_of_le (pow_pos hs0 _) (pow_le_pow_right₀ hs1 h)
  have Δbound : Δ ≤ 1 / s ^ 146 := by
    change 34 * (j : ℝ) * n / s ^ 150 ≤ _
    calc
      _ ≤ s * s ^ 2 * s / s ^ 150 := by gcongr; linarith
      _ = _ := by field_simp
  have ebound : 6 * (j : ℝ) / s ^ 2500 ≤ 1 / s ^ 2497 := by
    calc
      _ ≤ s * s ^ 2 / s ^ 2500 := by gcongr; linarith
      _ = _ := by field_simp
  have eroot : 1 / s ^ 146 ≤ 1 / s := by simpa using hmono (by decide : 1 ≤ 146)
  have eacc : 1 / s ^ 2497 ≤ 1 / s := by simpa using hmono (by decide : 1 ≤ 2497)
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast hδ
  refine ⟨(Δbound.trans eroot).trans (δscale.trans (by linarith)),
    ebound.trans (eacc.trans δscale), ?_, ?_⟩
  · apply Δbound.trans
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      s ^ 101 * (16 * n * s ^ 31) ≤ s ^ 101 * (s * s * s ^ 31) := by gcongr; linarith
      _ = s ^ 134 := by ring
      _ ≤ s ^ 146 := pow_le_pow_right₀ hs1 (by decide)
  · calc
      16 * s ^ 31 * Δ ≤ s * s ^ 31 * (1 / s ^ 146) := by gcongr; linarith
      _ = 1 / s ^ 114 := by field_simp
      _ ≤ 1 / s ^ 105 := hmono (by decide)

end NLAlib.SpectralSubdivision
