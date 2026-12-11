/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.RealJacobiMaxFree

/-!
# Integral bounds for monotone errors

Bound the integral of a monotone function or its square by its terminal value.

## Main results

* `m355_integral_le_of_monotoneOn`
* `m355_integral_sq_le_of_monotoneOn`
-/

set_option maxHeartbeats 400000

open Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public section

namespace NLAlib

/-- Monotonicity on the unit interval bounds the integral by the final value. -/
theorem m355_integral_le_of_monotoneOn {h : ℝ → ℝ} (hh : Continuous h)
    (hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1)) :
    (∫ s : ℝ in (0 : ℝ)..1, h s) ≤ h 1 := by
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ h 1 := by
    intro s hs
    exact hmono hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hint := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    zero_le_one (hh.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((by fun_prop : Continuous (fun _ : ℝ => h 1)).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1) hle
  simpa using hint

/-- Nonnegative monotonicity also bounds the square integral by the square of the
final value, with constant one. -/
theorem m355_integral_sq_le_of_monotoneOn {h : ℝ → ℝ} (hh : Continuous h)
    (hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1))
    (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s) :
    (∫ s : ℝ in (0 : ℝ)..1, h s ^ 2) ≤ h 1 ^ 2 := by
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ^ 2 ≤ h 1 ^ 2 := by
    intro s hs
    exact pow_le_pow_left₀ (hnonneg s hs) (hmono hs ⟨zero_le_one, le_rfl⟩ hs.2) 2
  have hint := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    zero_le_one ((hh.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((by fun_prop : Continuous (fun _ : ℝ => h 1 ^ 2)).intervalIntegrable
      (μ := MeasureTheory.volume) 0 1) hle
  simpa using hint

end NLAlib
