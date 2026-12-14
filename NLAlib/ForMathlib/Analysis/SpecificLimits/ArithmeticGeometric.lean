/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric

/-!
# Geometric bounds for perturbed contractions

An arithmetic-geometric recurrence with an inequality still admits a geometric upper bound.
For a geometrically decaying perturbation, splitting the iteration into two intervals
avoids a prefactor linear in the number of steps. Upstream candidate for
`Mathlib.Analysis.SpecificLimits.ArithmeticGeometric`.

## Main results

* `le_pow_mul_add_of_le_mul_add_const` bounds the contribution of a constant perturbation.
* `le_pow_mul_add_of_le_mul_add` treats a second sequence with geometric decay.
-/

@[expose] public section

/-- A real sequence whose step is a contraction up to an additive constant is bounded by the
geometric decay of its start plus the constant over the contraction rate. -/
theorem le_pow_mul_add_of_le_mul_add_const {e : ℕ → ℝ} {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 ≤ γ) (hstep : ∀ n, e (n + 1) ≤ α * e n + γ) (n : ℕ) :
    e n ≤ α ^ n * e 0 + γ * (1 - α)⁻¹ := by
  induction n with
  | zero =>
    have h : (0 : ℝ) ≤ γ * (1 - α)⁻¹ :=
      mul_nonneg hγ (inv_nonneg.mpr (by linarith))
    simpa using h
  | succ n ih =>
    have hne : (1 : ℝ) - α ≠ 0 := by linarith
    have key : α * (γ * (1 - α)⁻¹) + γ = γ * (1 - α)⁻¹ := by
      field_simp
      ring
    have h1 := mul_le_mul_of_nonneg_left ih hα0
    calc e (n + 1) ≤ α * e n + γ := hstep n
      _ ≤ α * (α ^ n * e 0 + γ * (1 - α)⁻¹) + γ := by linarith
      _ = α ^ (n + 1) * e 0 + (α * (γ * (1 - α)⁻¹) + γ) := by ring
      _ = α ^ (n + 1) * e 0 + γ * (1 - α)⁻¹ := by rw [key]

/-- **The two-part bound**: a sequence whose step is a contraction up to the current value of a
geometrically decaying sequence obeys the geometric decay of the sum. Splitting at $\lfloor q/2
\rfloor$ keeps the bound free of a factor of $q$: over the first half the driving term is bounded by
its initial value alone, and over the second half by the decay already accumulated.
[ZouziasFreris2013, proof of Theorem 8]. -/
theorem le_pow_mul_add_of_le_mul_add {F Z : ℕ → ℝ} {α p c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hc : 0 < c) (hp : (1 - α) * p = 1) (hF0 : 0 ≤ F 0) (hZ0 : 0 ≤ Z 0)
    (hstep : ∀ n, F (n + 1) ≤ α * F n + Z n / c)
    (hZ : ∀ n, Z n ≤ α ^ n * Z 0) (q : ℕ) :
    F q ≤ α ^ (q / 2) * (F 0 + 2 * (Z 0 / c) * p) := by
  have hαle : α ≤ 1 := le_of_lt hα1
  have hinv : (1 - α)⁻¹ = p := inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact hp)
  have hp0 : 0 ≤ p := by
    have h : 0 < 1 - α := by linarith
    nlinarith [hp]
  have hpow1 : ∀ n, α ^ n ≤ 1 := fun n => pow_le_one₀ hα0 hαle
  -- the driving term is bounded by its start
  have hZle : ∀ n, Z n ≤ Z 0 := fun n => by
    have h := hZ n
    have h1 : α ^ n * Z 0 ≤ 1 * Z 0 := mul_le_mul_of_nonneg_right (hpow1 n) hZ0
    linarith
  -- first half: crude driving term
  have hA1 : F (q / 2) ≤ α ^ (q / 2) * F 0 + (Z 0 / c) * p := by
    have h := le_pow_mul_add_of_le_mul_add_const hα0 hα1 (e := F) (γ := Z 0 / c)
      (div_nonneg hZ0 hc.le) (fun n => by
      have h1 := hstep n
      have h2 := hZle n
      have h3 : Z n / c ≤ Z 0 / c := by gcongr
      linarith) (q / 2)
    rwa [hinv] at h
  -- second half: the driving term times the decay already accumulated
  set k := q - q / 2 with hk
  have hq : q / 2 + k = q := by omega
  have hk1 : q / 2 ≤ k := by omega
  have h2k : α ^ k ≤ α ^ (q / 2) := by
    have hsum : q / 2 + (k - q / 2) = k := by omega
    calc α ^ k = α ^ (q / 2 + (k - q / 2)) := by rw [hsum]
      _ = α ^ (q / 2) * α ^ (k - q / 2) := pow_add ..
      _ ≤ α ^ (q / 2) * 1 :=
          mul_le_mul_of_nonneg_left (hpow1 (k - q / 2)) (pow_nonneg hα0 (q / 2))
      _ = α ^ (q / 2) := mul_one _
  have hB : F (q / 2 + k) ≤ α ^ k * F (q / 2) + (α ^ (q / 2) * Z 0 / c) * p := by
    have h := le_pow_mul_add_of_le_mul_add_const (e := fun j => F (q / 2 + j)) hα0 hα1
      (γ := α ^ (q / 2) * Z 0 / c)
      (div_nonneg (mul_nonneg (pow_nonneg hα0 _) hZ0) hc.le) (fun j => by
        have hs : F ((q / 2 + j) + 1) ≤ α * F (q / 2 + j) + Z (q / 2 + j) / c :=
          hstep (q / 2 + j)
        rw [Nat.add_assoc] at hs
        have hz := hZ (q / 2 + j)
        have hsplit : α ^ (q / 2 + j) = α ^ (q / 2) * α ^ j := pow_add ..
        have hj := hpow1 j
        have hz' : Z (q / 2 + j) ≤ α ^ (q / 2) * Z 0 := by
          rw [hsplit] at hz
          have h1 : α ^ (q / 2) * α ^ j ≤ α ^ (q / 2) * 1 :=
            mul_le_mul_of_nonneg_left hj (pow_nonneg hα0 (q / 2))
          have h2 : α ^ (q / 2) * α ^ j * Z 0 ≤ α ^ (q / 2) * 1 * Z 0 :=
            mul_le_mul_of_nonneg_right h1 hZ0
          linarith
        have hz'' : Z (q / 2 + j) / c ≤ (α ^ (q / 2) * Z 0) / c :=
          div_le_div_of_nonneg_right hz' hc.le
        linarith) k
    rwa [hinv] at h
  have hstep1 : α ^ k * F (q / 2) ≤ α ^ (q / 2) * F 0 + α ^ (q / 2) * ((Z 0 / c) * p) := by
    have h := mul_le_mul_of_nonneg_left hA1 (pow_nonneg hα0 k)
    have e1 : α ^ k * (α ^ (q / 2) * F 0 + (Z 0 / c) * p) =
        α ^ k * α ^ (q / 2) * F 0 + α ^ k * ((Z 0 / c) * p) := by ring
    rw [e1] at h
    have h2 : α ^ k * α ^ (q / 2) * F 0 ≤ α ^ (q / 2) * F 0 := by
      have h3 : α ^ k * α ^ (q / 2) ≤ α ^ (q / 2) := by
        rw [mul_comm]
        exact mul_le_of_le_one_right (pow_nonneg hα0 (q / 2)) (hpow1 k)
      exact mul_le_mul_of_nonneg_right h3 hF0
    have h4 : α ^ k * ((Z 0 / c) * p) ≤ α ^ (q / 2) * ((Z 0 / c) * p) :=
      mul_le_mul_of_nonneg_right h2k (mul_nonneg (div_nonneg hZ0 hc.le) hp0)
    linarith
  have hlast : (α ^ (q / 2) * Z 0 / c) * p = α ^ (q / 2) * ((Z 0 / c) * p) := by ring
  rw [hlast] at hB
  have := hB.trans (by linarith [hstep1] : α ^ k * F (q / 2) + α ^ (q / 2) * ((Z 0 / c) * p) ≤
    α ^ (q / 2) * (F 0 + 2 * (Z 0 / c) * p))
  rwa [hq] at this
