/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Schedule

/-!
# Scalar expressions for the automatic bisection schedule

## Main results

* `NLAlib.SpectralBisection.bisectionTolerance_eq_parameterWords` expresses the
  internal tolerance in terms of elementary operations on the two input scalars.
* `NLAlib.SpectralBisection.newtonSchulzSteps_eq_parameterWords` expresses
  the sign iteration budget at the admissible schedule parameters.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

/-- The parameter arithmetic computes the stored tolerance by flooring the real square
root of the order and applying the precision cap. [Shah2024, Section 4] -/
theorem bisectionTolerance_eq_parameterWords (n : ℕ) (δ : ℚ) :
    bisectionTolerance n δ =
      min (1 / 32768) ((δ : ℝ) / (64 * ((⌊√(n : ℝ)⌋₊ : ℝ) + 1))) := by
  rw [bisectionTolerance, FrobeniusScaling.tolerance, Real.nat_floor_real_sqrt_eq_nat_sqrt,
    min_comm]
  push_cast
  norm_num

/-- For positive failure probability at most one, positive order
and depth, the Newton–Schulz budget uses the two logarithmic ratios computed by the
parameter arithmetic. [Shah2024, Lemma 2.5] -/
theorem newtonSchulzSteps_eq_parameterWords {n L : ℕ} {p β : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hp : 0 < p) (hp1 : p ≤ 1) :
    newtonSchulzSteps (p / (12 * n * L * (L + 1))) (β / (16 * n)) =
      5 / 2 + 2 * Real.logb 2 (12 * n * L * (L + 1) / p) +
        Real.logb 2 (Real.logb 2 (16 * n / β)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : 0 < 12 * (n : ℝ) * L * (L + 1) := by positivity
  have hsmall : p / (12 * n * L * (L + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]
    calc
      p ≤ 1 := hp1
      _ ≤ 1 / 2 * (12 * (1 : ℝ) * 1 * (1 + 1)) := by norm_num
      _ ≤ _ := by gcongr
  rw [newtonSchulzSteps, abs_of_pos (div_pos hp hd), min_eq_left hsmall, inv_div, inv_div]

end NLAlib.SpectralBisection
