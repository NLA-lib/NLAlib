/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticPublic

/-!
# Computing a request capacity by relative-arithmetic doubling

Starting with the stored request, double its value until it reaches one. Twice the number
of executed additions is a safe capacity, even if every rounded addition overestimates.
The least crossing index below describes the observable loop count.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.request_search_stops` bounds the first crossing.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- Stored value after the given number of doublings from the original request. -/
def requestPower (M : Machine ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => M.add (requestPower M x j) (requestPower M x j)

private theorem request_power_interval {M : Machine ℝ} {u x : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (hx : 0 ≤ x) (j : ℕ) :
    (3 / 2 : ℝ) ^ j * x ≤ requestPower M x j ∧ requestPower M x j ≤ (4 : ℝ) ^ j * x := by
  induction j with
  | zero => simp [requestPower]
  | succ j ih =>
    let y := requestPower M x j
    have hpos : 0 ≤ y := (mul_nonneg (by positivity) hx).trans ih.1
    have err := hM.add y y
    change |M.add y y - (y + y)| ≤ u * |y + y| at err
    rw [abs_of_nonneg (add_nonneg hpos hpos), abs_le] at err
    have step : (3 / 2 : ℝ) * y ≤ M.add y y ∧ M.add y y ≤ 4 * y := by
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hu hpos]
    change _ ≤ M.add y y ∧ M.add y y ≤ _
    rw [pow_succ, pow_succ]
    constructor
    · linarith [mul_le_mul_of_nonneg_left ih.1 (by norm_num : 0 ≤ (3 / 2 : ℝ))]
    · linarith [mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 4)]

private theorem request_power_reaches {M : Machine ℝ} {u x : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (hx : 0 < x) (a : ℕ) (ha : ((2 : ℝ) ^ a)⁻¹ ≤ x) :
    1 ≤ requestPower M x (2 * a) := by
  have hpow : (2 : ℝ) ^ a ≤ (3 / 2 : ℝ) ^ (2 * a) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply LE.le.trans _ ((mul_le_mul_of_nonneg_right hpow hx.le).trans
    (request_power_interval hM hu hx.le _).1)
  rw [mul_comm]
  exact ((inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < 2 ^ a)).mp ha)

/-- The search exits after $j$ additions and $j+1$ comparisons. Its exit index gives a
safe capacity $2j$ for the original positive request, with $j$ at most twice the
nonnegative ceiling of its reciprocal's base-two logarithm. -/
theorem request_search_stops {M : Machine ℝ} {u x : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (hx : 0 < x) :
    ∃ j ≤ 2 * ⌈Real.logb 2 x⁻¹⌉₊, (∀ i < j, requestPower M x i < 1) ∧
      1 ≤ requestPower M x j ∧ ((2 : ℝ) ^ (2 * j))⁻¹ ≤ x := by
  classical
  let a := ⌈Real.logb 2 x⁻¹⌉₊
  have reach := request_power_reaches hM hu hx a (request_dyadic_capacity hx)
  have existsCross : ∃ i, 1 ≤ requestPower M x i := ⟨2 * a, reach⟩
  let j := Nat.find existsCross
  have cross : 1 ≤ requestPower M x j := Nat.find_spec existsCross
  refine ⟨j, Nat.find_min' existsCross reach, fun i hi => lt_of_not_ge (Nat.find_min _ hi),
    cross, ?_⟩
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  rw [pow_mul]
  norm_num
  rw [mul_comm]
  exact cross.trans (request_power_interval hM hu hx.le _).2

end NLAlib.SpectralBisection.RelativeAutomatic
