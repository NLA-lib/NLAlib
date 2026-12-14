/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import NLAlib.ForMathlib.Topology.UniformSpace.UniformApproximation
public import NLAlib.Polynomial.Approximation.Markov

/-!
# Finite mesh certificates for uniform polynomial bounds

Let $p$ have degree at most $n$. A finite mesh controls the maximum of $\lvert p\rvert$
on $[a,b]$ because Markov's inequality bounds the variation between a maximizer and
a nearby sample. With both endpoints included, the distance to the nearest point is
at most half the spacing. For $n>0$, checking $2n^2+1$ equally spaced points suffices
to bound the maximum by twice the largest sampled absolute value.

## Main results

* `NLAlib.abs_eval_le_div_of_mesh` gives the bound for a general finite mesh.
* `NLAlib.abs_eval_le_two_mul_of_meshPoints` specializes to equally spaced samples.
* `NLAlib.isUniformApproxOn_of_meshPoints` certifies a polynomial error on the full
  interval from the explicit finite set, including degree zero and degenerate intervals.
-/

@[expose] public section

open Polynomial Set

namespace NLAlib

/-- The finite grid of points $a+ih$ for $i=0,\ldots,N$. -/
noncomputable def meshPoints (a h : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image (fun i : ℕ => a + (i : ℝ) * h)

/-- With nonzero spacing the grid has exactly $N+1$ points. -/
theorem card_meshPoints {a h : ℝ} (hh : h ≠ 0) (N : ℕ) : (meshPoints a h N).card = N + 1 := by
  rw [meshPoints, Finset.card_image_of_injOn]
  · exact Finset.card_range (N + 1)
  · intro i _ j _ hij
    exact_mod_cast mul_right_cancel₀ hh (add_left_cancel hij : (i : ℝ) * h = (j : ℝ) * h)

/-- When the grid runs from $a$ to $b$, every point of $[a,b]$ is within half a step
of a grid point in the interval. Round to the nearest index, breaking ties upward. -/
theorem exists_mem_meshPoints_abs_sub_le_half {a b h x : ℝ} {N : ℕ} (hh : 0 < h)
    (hN : (N : ℝ) * h = b - a) (hx : x ∈ Icc a b) :
    ∃ y ∈ meshPoints a h N, y ∈ Icc a b ∧ |x - y| ≤ h / 2 := by
  let u := (x - a) / h + 1 / 2
  have hu : 0 ≤ u := add_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hh.le) (by norm_num)
  have hle : (x - a) / h ≤ N := (div_le_iff₀ hh).mpr (by linarith [hx.2])
  have hi : ⌊u⌋₊ < N + 1 := by
    rw [Nat.floor_lt hu, Nat.cast_add, Nat.cast_one]
    dsimp [u]
    linarith
  refine ⟨a + (⌊u⌋₊ : ℝ) * h,
    Finset.mem_image.mpr ⟨⌊u⌋₊, Finset.mem_range.mpr hi, rfl⟩, ?_, ?_⟩
  · have hi' : (⌊u⌋₊ : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hi
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith [mul_le_mul_of_nonneg_right hi' hh.le]⟩
  · have hlo : (⌊u⌋₊ : ℝ) - 1 / 2 ≤ (x - a) / h := by
      linarith [show (⌊u⌋₊ : ℝ) ≤ (x - a) / h + 1 / 2 from Nat.floor_le hu]
    have hhi : (x - a) / h ≤ (⌊u⌋₊ : ℝ) + 1 / 2 := by
      linarith [show (x - a) / h + 1 / 2 < (⌊u⌋₊ : ℝ) + 1 from Nat.lt_floor_add_one u]
    rw [le_div_iff₀ hh] at hlo
    rw [div_le_iff₀ hh] at hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A polynomial attains its maximum absolute value on a nonempty closed interval. -/
theorem exists_abs_eval_le_on_Icc (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x₀ ∈ Icc a b, ∀ x ∈ Icc a b, |p.eval x| ≤ |p.eval x₀| := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (p.continuous.continuousOn.abs)
  exact ⟨x₀, hx₀, fun x hx => hmax hx⟩

/-- Suppose $\deg p\le n$, $a<b$ and each point of $[a,b]$ lies within distance $r\ge0$
of a sample in the interval. If $\lvert p\rvert\le\varepsilon$ at all samples
and <!-- value polynomialDerivativeFactor n -->$\theta=2n^2r/(b-a)<1$, then
$\lvert p\rvert\le\varepsilon/(1-\theta)$ throughout the interval. -/
theorem abs_eval_le_div_of_mesh {p : ℝ[X]} {n : ℕ} {a b r ε : ℝ} {s : Finset ℝ}
    (hp : p.degree ≤ n) (hab : a < b)
    (hcover : ∀ x ∈ Icc a b, ∃ y ∈ s, y ∈ Icc a b ∧ |x - y| ≤ r)
    (hθ : polynomialDerivativeFactor n * r / (b - a) < 1)
    (hmesh : ∀ y ∈ s, |p.eval y| ≤ ε) :
    ∀ x ∈ Icc a b, |p.eval x| ≤ ε / (1 - polynomialDerivativeFactor n * r / (b - a)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_abs_eval_le_on_Icc p hab.le
  obtain ⟨y, hy, hy', hdist⟩ := hcover x₀ hx₀
  have hdiff := abs_eval_sub_eval_le_of_forall_abs_eval_le hp hab (abs_nonneg _) hmax hx₀ hy'
  have hL := div_nonneg (mul_nonneg (polynomialDerivativeFactor_nonneg n)
    (abs_nonneg (p.eval x₀))) (sub_pos.mpr hab).le
  have hstep := hdiff.trans (mul_le_mul_of_nonneg_left hdist hL)
  intro x hx
  refine (hmax x hx).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hθ)]
  have hsplit : |p.eval x₀| ≤ |p.eval x₀ - p.eval y| + |p.eval y| := by
    simpa using abs_add_le (p.eval x₀ - p.eval y) (p.eval y)
  simp only [div_eq_mul_inv] at hstep ⊢
  linarith [hmesh y hy]

/-- A polynomial of degree at most $n$ bounded by $\varepsilon\ge0$ at the $N+1$ points
of a uniform mesh from $a$ to $b$ is bounded by $2\varepsilon$ throughout $[a,b]$
when the spacing $h>0$ satisfies <!-- value polynomialDerivativeFactor n -->
$2n^2h\le b-a$ and $a<b$. -/
theorem abs_eval_le_two_mul_of_meshPoints {p : ℝ[X]} {n N : ℕ} {a b h ε : ℝ}
    (hp : p.degree ≤ n) (hab : a < b) (hε : 0 ≤ ε) (hh : 0 < h)
    (hN : (N : ℝ) * h = b - a) (hspacing : polynomialDerivativeFactor n * h ≤ b - a)
    (hmesh : ∀ m ∈ meshPoints a h N, |p.eval m| ≤ ε) :
    ∀ x ∈ Icc a b, |p.eval x| ≤ 2 * ε := by
  have hθ : polynomialDerivativeFactor n * (h / 2) / (b - a) ≤ 1 / 2 := by
    rw [div_le_iff₀ (sub_pos.mpr hab)]
    linarith
  have hcert := abs_eval_le_div_of_mesh hp hab
    (fun _ hx => exists_mem_meshPoints_abs_sub_le_half hh hN hx) (by linarith) hmesh
  intro x hx
  refine (hcert x hx).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- For positive $n$ the spacing is <!-- value polynomialDerivativeFactor n -->
$(b-a)/(2n^2)$. At $n=0$ the spacing is zero and
the single sample is the left endpoint. -/
noncomputable def meshSpacing (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / polynomialDerivativeFactor n

/-- The spacing is positive when $n>0$ and $a<b$. -/
theorem meshSpacing_pos {a b : ℝ} {n : ℕ} (hn : 0 < n) (hab : a < b) :
    0 < meshSpacing a b n := by
  have hC : 0 < polynomialDerivativeFactor n := by
    rw [polynomialDerivativeFactor_def]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [meshSpacing]
  positivity

/-- At positive degree, $2n^2$ steps span the interval. -/
theorem two_mul_sq_mul_meshSpacing {a b : ℝ} {n : ℕ} (hn : 0 < n) :
    ((2 * n ^ 2 : ℕ) : ℝ) * meshSpacing a b n = b - a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [meshSpacing, polynomialDerivativeFactor_def]
  push_cast
  field_simp

/-- For degree zero or $b\le a$, one sample at $a$ suffices with no loss. -/
theorem abs_eval_le_of_degree_zero_or_le {p : ℝ[X]} {a b ε : ℝ}
    (h : p.degree ≤ 0 ∨ b ≤ a) (ha : |p.eval a| ≤ ε) :
    ∀ x ∈ Icc a b, |p.eval x| ≤ ε := by
  intro x hx
  rcases h with hp | hba
  · rw [eq_C_of_degree_le_zero hp, eval_C] at ha ⊢
    exact ha
  · rwa [show x = a from le_antisymm (hx.2.trans hba) hx.1]

/-- For a real polynomial of degree at most $n$, bounds by $\varepsilon\ge0$ on the
explicit grid give a bound by $2\varepsilon$ throughout $[a,b]$. Constants and singleton
intervals need only the value at $a$. The conclusion on an empty interval is vacuous. -/
theorem abs_eval_le_two_mul_of_meshSpacing {p : ℝ[X]} {n : ℕ} {a b ε : ℝ}
    (hp : p.degree ≤ n) (hε : 0 ≤ ε)
    (hmesh : ∀ m ∈ meshPoints a (meshSpacing a b n) (2 * n ^ 2), |p.eval m| ≤ ε) :
    ∀ x ∈ Icc a b, |p.eval x| ≤ 2 * ε := by
  have ha : |p.eval a| ≤ ε := by
    apply hmesh
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  by_cases h : p.degree ≤ 0 ∨ b ≤ a
  · exact abs_eval_le_of_degree_zero_or_le h (ha.trans (by linarith))
  push Not at h
  have hn : 0 < n := by
    by_contra! hn
    have : n = 0 := by omega
    exact h.1.not_ge (by simpa only [this, Nat.cast_zero] using hp)
  have hN := two_mul_sq_mul_meshSpacing (a := a) (b := b) hn
  have hspacing : polynomialDerivativeFactor n * meshSpacing a b n ≤ b - a := by
    rw [polynomialDerivativeFactor_def]
    push_cast at hN
    exact hN.le
  exact abs_eval_le_two_mul_of_meshPoints hp h.2 hε (meshSpacing_pos hn h.2) hN hspacing hmesh

/-- A polynomial error of degree at most $n$ is bounded by $2\varepsilon$ on $[a,b]$
if the errors at the grid points are at most $\varepsilon\ge0$. For $a<b$ and $n>0$
the grid consists of $2n^2+1$ points including both endpoints. -/
theorem isUniformApproxOn_of_meshPoints {f q : ℝ[X]} {n : ℕ} {a b ε : ℝ}
    (hdeg : (f - q).degree ≤ n) (hε : 0 ≤ ε)
    (hmesh : ∀ m ∈ meshPoints a (meshSpacing a b n) (2 * n ^ 2), |f.eval m - q.eval m| ≤ ε) :
    Metric.IsUniformApproxOn q.eval f.eval (Icc a b) (2 * ε) := by
  intro x hx
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [eval_sub] using abs_eval_le_two_mul_of_meshSpacing hdeg hε
    (fun m hm => by rw [eval_sub]; exact hmesh m hm) x hx

end NLAlib
