/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCertified

/-!
# Endpoint checks for the automatic parameter schedule

A box of possible rounded words is tested at its endpoints and the finitely many natural
depths it spans. No monotonicity of Shah's threshold in the integer depth is assumed.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.EndpointChecks.sound`
  transfers the endpoint tests to all words in the request enclosure.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

/-- Newton–Schulz steps required at a fixed integer depth and positive sign threshold. -/
noncomputable def requiredSteps (n L : ℕ) (p β : ℝ) : ℝ :=
  newtonSchulzSteps (p / (12 * n * (L : ℝ) * (L + 1))) (β / (16 * n))

private theorem steps_antitone {n L : ℕ} {p x y : ℝ} (hn : 2 ≤ n)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    requiredSteps n L p y ≤ requiredSteps n L p x := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (16 : ℝ) * n := by linarith
  have hsmall : y / (16 * n) < 1 := (div_lt_one hden).2 (by linarith)
  have hpos : 0 < y / (16 * n) := div_pos (hx.trans_le hxy) hden
  have hinv := inv_anti₀ (div_pos hx hden) (div_le_div_of_nonneg_right hxy hden.le)
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hpos) hinv
  have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.logb_pos (by norm_num : (1 : ℝ) < 2) ((one_lt_inv₀ hpos).2 hsmall)) h1
  unfold requiredSteps newtonSchulzSteps
  linarith

private theorem threshold_mono {n L : ℕ} {p x y : ℝ} (hL : 1 ≤ L) (hxy : x ≤ y) :
    signThresholdBound n L x p ≤ signThresholdBound n L y p := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hfac : 0 ≤ 2 * (L : ℝ) - 1 := by linarith
  unfold signThresholdBound
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr

/-- Finite endpoint tests for an enclosure of the four rounded parameter words. All depth
tests range from the floor of the lower endpoint to the floor of the upper endpoint. -/
structure EndpointChecks (n a b : ℕ) (δ p u bound cN : ℝ) (muM muQ : ℕ → ℝ)
    (εlo εhi βlo βhi llo lhi clo chi : ℝ) : Prop where
  /-- Dimension for the inner solver. -/
  dim : 2 ≤ n
  /-- Failure probability and precision are nonnegative. -/
  signs : 0 ≤ p ∧ 0 ≤ u ∧ 0 ≤ muM n
  /-- The depth and step words fit the machine's index conversions. -/
  limits : 0 ≤ llo ∧ ⌊lhi⌋₊ ≤ n + a + 32 ∧ 0 ≤ clo ∧ ⌊chi⌋₊ ≤ 16*a + 32*n + 8*b + 512
  /-- The inner tolerance is positive and small enough for both error bounds. -/
  tolerance : 0 < εlo ∧ εhi ≤ 2⁻¹ ^ 15 ∧ 2 * εhi ≤ δ / (20 * (√(n : ℝ) + 1))
  /-- The upper threshold is at most one, keeping the nested logarithm monotone. -/
  threshold : 0 < βlo ∧ βhi ≤ 1
  /-- The least stored depth covers the smallest inner tolerance. -/
  depth : bisectionDepth εlo ≤ ⌊llo⌋₊
  /-- All possible integer depths satisfy the threshold, iteration and precision bounds. -/
  atDepth : ∀ L : ℕ, ⌊llo⌋₊ ≤ L → L ≤ ⌊lhi⌋₊ →
    βhi ≤ signThresholdBound n L εlo p ∧ requiredSteps n L p βlo ≤ (⌊clo⌋₊ : ℝ) ∧
    (BisectionSchedule.mk L βlo (requiredSteps n L p βlo)).Precision n εlo p u 0 bound cN muM muQ

/-- Words in a checked box meet the driver's index, accuracy and precision contracts. -/
theorem EndpointChecks.sound {n a b : ℕ} {δ p u bound cN : ℝ} {muM muQ : ℕ → ℝ}
    {εlo εhi βlo βhi llo lhi clo chi ε β l c : ℝ}
    (h : EndpointChecks n a b δ p u bound cN muM muQ εlo εhi βlo βhi llo lhi clo chi)
    (he : εlo ≤ ε ∧ ε ≤ εhi) (hb : βlo ≤ β ∧ β ≤ βhi) (hl : llo ≤ l ∧ l ≤ lhi)
    (hc : clo ≤ c ∧ c ≤ chi) :
    LimitsFit n a b l c ∧ ScheduleAccuracy n δ p ε β l c ∧
      (BisectionSchedule.mk ⌊l⌋₊ β (requiredSteps n ⌊l⌋₊ p β)).Precision
        n ε p u 0 bound cN muM muQ := by
  obtain ⟨l0, lmax, c0, cmax⟩ := h.limits
  have lmin := Nat.floor_le_floor hl.1
  have ltop := Nat.floor_le_floor hl.2
  refine ⟨⟨l0.trans hl.1, ltop.trans lmax, c0.trans hc.1, (Nat.floor_le_floor hc.2).trans cmax⟩, ?_⟩
  obtain ⟨e0, emax, ereq⟩ := h.tolerance
  obtain ⟨b0, bmax⟩ := h.threshold
  obtain ⟨ps, us, mm⟩ := h.signs
  obtain ⟨th, fuel, precision⟩ := h.atDepth _ lmin ltop
  have steps := steps_antitone (L := ⌊l⌋₊) (p := p) h.dim b0 hb.1 (hb.2.trans bmax)
  have dep : bisectionDepth εlo ≤ ⌊l⌋₊ := h.depth.trans lmin
  have lev : 1 ≤ ⌊l⌋₊ := by unfold bisectionDepth at dep; omega
  have depthMono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (inv_pos.mpr (e0.trans_le he.1)) (inv_anti₀ e0 he.1)
  constructor
  · exact ⟨e0.trans_le he.1, he.2.trans emax, (by linarith [he.2]),
      (Nat.add_le_add_right (Nat.ceil_le_ceil depthMono) 5).trans dep,
      b0.trans_le hb.1, hb.2.trans (th.trans (threshold_mono lev he.1)),
      steps.trans (fuel.trans (by exact_mod_cast Nat.floor_le_floor hc.1))⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := precision
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left hb.1 ps), ?_, h3.trans hb.1, h4,
      h5.trans (min_le_min_left _ he.1), h6⟩
    apply le_trans _ (h2.trans hb.1)
    change 2048 * (n + requiredSteps n ⌊l⌋₊ p β + 1) * _ * u ≤
      2048 * (n + requiredSteps n ⌊l⌋₊ p βlo + 1) * _ * u
    gcongr

end NLAlib.SpectralBisection.RelativeAutomatic
