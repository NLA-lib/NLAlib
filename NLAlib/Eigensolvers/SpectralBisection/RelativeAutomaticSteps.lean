/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCapacity
public import NLAlib.Eigensolvers.SpectralBisection.Schedule

/-!
# Iteration capacity of the relative-error parameter program

The two logarithms controlling the sign tolerance are computed by bounded doubling.
Their rounded words and the shift logarithm bound the Newton–Schulz iteration count.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.steps_capacity` certifies the stored
  Newton–Schulz iteration count.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- A computed logarithm also covers an exact target mildly larger than its rounded input. -/
theorem stepLog_lower {M : Machine ℝ} {u x y v : ℝ} {N : ℕ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hprec : ((N : ℝ) + 2) * u ≤ 1 / 16)
    (hx : 0 < x) (hxy : x ≤ (3 / 2) * y) (hv : logValue M N y = some v) :
    Real.logb 2 x ≤ v := by
  classical
  unfold logValue at hv
  split_ifs at hv with h
  · obtain rfl := Option.some.inj hv
    let j := Nat.find h
    have ⟨hj, hy⟩ := Nat.find_spec h
    change j ≤ N at hj
    change y ≤ doubled M j at hy
    have hju : ((j : ℝ) + 2) * u ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 2 :
        (j : ℝ) + 2 ≤ N + 2) hu).trans hprec
    have hju0 : 0 ≤ (j : ℝ) * u := by positivity
    have h1 : (↑(j + 1) : ℝ) * u ≤ 1 := by push_cast; nlinarith
    have hpow := one_add_pow_sub_one_le hu h1
    have sq : ((↑(j + 1) : ℝ) * u) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      gcongr
      push_cast
      nlinarith
    have mild : (1 + u) ^ (j + 1) ≤ 4 / 3 := by push_cast at hpow sq; nlinarith
    have du : doubled M j ≤ (2 : ℝ) ^ j * (4 / 3) := calc
      doubled M j ≤ (1 + u) * (2 * (1 + u)) ^ j := (doubled_bounds hM hu (by nlinarith) j).2
      _ = (2 : ℝ) ^ j * (1 + u) ^ (j + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := by gcongr
    have xle : x ≤ (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; linarith
    have xl := Real.logb_le_logb_of_le one_lt_two hx xle
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at xl
    push_cast at xl
    exact xl.trans (logBudget_margin hM hu j (by linarith))

private def Lower (k : ℕ) (x y : ℝ) : Prop := 0 ≤ x ∧ (99 / 100 : ℝ) ^ k * x ≤ y

private theorem round_lower {u x y : ℝ} (hu : u ≤ 1 / 100) (hx : 0 ≤ x)
    (h : |y - x| ≤ u * |x|) : 99 / 100 * x ≤ y := by
  rw [abs_of_nonneg hx, abs_le] at h
  linarith [mul_le_mul_of_nonneg_right hu hx]

private theorem lower_lit {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 100) (q : ℚ) (hq : 0 ≤ q) : Lower 1 q (M.lit q) := by
  refine ⟨by exact_mod_cast hq, ?_⟩
  simpa only [pow_one, id_eq] using round_lower hu (by exact_mod_cast hq : 0 ≤ (q : ℝ)) (hM.lit q)

private theorem lower_self {x : ℝ} (hx : 0 ≤ x) : Lower 0 x x := ⟨hx, by simp⟩

private theorem lower_mul {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : u ≤ 1 / 100)
    {i j : ℕ} {x y x' y' : ℝ} (hx : Lower i x x') (hy : Lower j y y') :
    Lower (i + j + 1) (x * y) (M.mul x' y') := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  have hxx := le_trans (mul_nonneg (by positivity) hx) hx'
  have hyy := le_trans (mul_nonneg (by positivity) hy) hy'
  refine ⟨mul_nonneg hx hy, ?_⟩
  calc
    _ = (99 / 100) * (((99 / 100 : ℝ) ^ i * x) * ((99 / 100 : ℝ) ^ j * y)) := by
      rw [pow_succ, pow_add]; ring
    _ ≤ (99 / 100) * (x' * y') := by gcongr
    _ ≤ _ := round_lower hu (mul_nonneg hxx hyy) (hM.mul x' y')

private theorem lower_div {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : u ≤ 1 / 100)
    {i : ℕ} {x x' y : ℝ} (hx : Lower i x x') (hy : 0 < y) :
    Lower (i + 1) (x / y) (M.div x' y) := by
  obtain ⟨hx, hx'⟩ := hx
  refine ⟨div_nonneg hx hy.le, ?_⟩
  calc
    _ = (99 / 100) * (((99 / 100 : ℝ) ^ i * x) / y) := by rw [pow_succ]; ring
    _ ≤ (99 / 100) * (x' / y) := by gcongr
    _ ≤ _ := round_lower hu (div_nonneg (le_trans (mul_nonneg (by positivity) hx) hx') hy.le)
      (hM.div x' y hy.ne')

private theorem shift_target {M : Machine ℝ} {u l p : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 100) (n : ℕ) (hl : 0 ≤ l) (hp : 0 < p) :
    let t := M.mul (M.mul (M.lit 12) (M.lit n)) l
    12 * (n : ℝ) * l * (l + 1) / p ≤ (3 / 2) * M.div (M.mul t (M.add l (M.lit 1))) p := by
  have h1 := lower_lit hM hu 1 (by decide)
  have h12 := lower_lit hM hu 12 (by decide)
  have hn := lower_lit hM hu n (by positivity)
  norm_num [Lower] at h1
  have hl1 : Lower 2 (l + 1) (M.add l (M.lit 1)) := by
    have ha := round_lower hu (by linarith : 0 ≤ l + M.lit 1) (hM.add l (M.lit 1))
    simp only [id_eq] at ha
    exact ⟨by linarith, by norm_num at *; linarith⟩
  have res := (lower_div hM hu (lower_mul hM hu
    (lower_mul hM hu (lower_mul hM hu h12 hn) (lower_self hl)) hl1) hp).2
  push_cast at res
  norm_num at res
  dsimp only
  have hx : 0 ≤ 12 * (n : ℝ) * l * (l + 1) / p := by positivity
  linarith

private theorem tolerance_target {M : Machine ℝ} {u β : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 100) (n : ℕ) (hβ : 0 < β) :
    16 * (n : ℝ) / β ≤ (3 / 2) * M.div (M.mul (M.lit 16) (M.lit n)) β := by
  have ht := (lower_div hM hu (lower_mul hM hu (lower_lit hM hu 16 (by decide))
    (lower_lit hM hu n (by positivity))) hβ).2
  push_cast at ht
  norm_num at ht
  have hx : 0 ≤ 16 * (n : ℝ) / β := by positivity
  linarith

private theorem round_wide {u x y : ℝ} (hu : u ≤ 1) (hx : 0 ≤ x)
    (h : |y - x| ≤ u * |x|) : 0 ≤ y ∧ y ≤ 2 * x := by
  rw [abs_of_nonneg hx, abs_le] at h
  have hux := mul_le_mul_of_nonneg_right hu hx
  constructor <;> linarith

/-- Both searches used for the requested sign tolerance succeed within their shared fuel. -/
theorem nested_log_capacity {M : Machine ℝ} {u β : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) {n m : ℕ} (hn : n ≤ m) (hm : 16 ≤ m)
    (hβ : ((2 : ℝ) ^ (16 * m))⁻¹ ≤ β) (prec : (32 * (m : ℝ) + 10) * u ≤ 1 / 64) :
    let x := M.div (M.mul (M.lit 16) (M.lit n)) β
    ∃ v w, logValue M (32 * m) x = some v ∧ logValue M (32 * m) v = some w ∧
      1 ≤ v ∧ 1 ≤ w ∧ w ≤ (m : ℝ) + 10 := by
  have hm0 : 0 ≤ (m : ℝ) * u := by positivity
  have hu1 : u ≤ 1 := by nlinarith
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβi : β⁻¹ ≤ (2 : ℝ) ^ (16 * m) := by
    simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < ((2 : ℝ) ^ (16 * m))⁻¹) hβ
  have c16 := round_wide hu1 (by norm_num : 0 ≤ ((16 : ℚ) : ℝ)) (hM.lit 16)
  have cn := round_wide hu1 (by positivity : 0 ≤ ((n : ℚ) : ℝ)) (hM.lit n)
  norm_num at c16 cn
  have cm := round_wide hu1 (mul_nonneg c16.1 cn.1) (hM.mul (M.lit 16) (M.lit n))
  have cd := round_wide hu1 (div_nonneg cm.1 hβ0.le) (hM.div _ _ hβ0.ne')
  simp only [id_eq] at cm cd
  have hnp : (n : ℝ) ≤ 2 ^ m := by
    have h := le_of_lt (n.lt_two_pow_self)
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hx : M.div (M.mul (M.lit 16) (M.lit n)) β ≤ 2 ^ (17 * m + 8) := calc
    _ ≤ 2 * (2 * (32 * (2 * 2 ^ m)) * ((2 : ℝ) ^ (16 * m))) := by
      rw [div_eq_mul_inv] at cd
      exact cd.2.trans (by
        gcongr
        exact cm.2.trans (by gcongr <;> linarith))
    _ = _ := by
      rw [show 17 * m + 8 = m + 16 * m + 8 by omega, pow_add, pow_add]
      ring
  obtain ⟨v, rv, vlow, vhi⟩ := exists_logValue_eq_some_and_le hM hu hx
    (show 17 * m + 8 + 1 ≤ 32 * m by omega) (by push_cast; nlinarith)
  have hmp : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast m.lt_two_pow_self
  have hv : v ≤ 2 ^ (m + 6) := by
    rw [pow_add]
    push_cast at vhi
    norm_num
    linarith
  obtain ⟨w, rw', wlow, whi⟩ := exists_logValue_eq_some_and_le hM hu hv
    (show m + 6 + 1 ≤ 32 * m by omega) (by push_cast; nlinarith)
  exact ⟨v, w, rv, rw', vlow, wlow, by push_cast at whi; linarith⟩

/-- Final arithmetic on the shift logarithm and twice-nested tolerance logarithm. -/
noncomputable def stepWord (M : Machine ℝ) (v w : ℝ) : ℝ :=
  M.add (M.add (M.add (M.lit (5 / 2)) (M.mul (M.lit 2) v)) w) (M.lit 2)

/-- The final two extra steps absorb rounding of the sum and the floor to an index. -/
theorem stepWord_bounds_at_logs {M : Machine ℝ} {u v w : ℝ} {m : ℕ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hm : 16 ≤ m) (hv : 1 ≤ v) (hv' : v ≤ 3 * m)
    (hw : 1 ≤ w) (hw' : w ≤ (m : ℝ) + 10) (prec : (32 * (m : ℝ) + 10) * u ≤ 1 / 64) :
    5 / 2 + 2 * v + w ≤ (⌊stepWord M v w⌋₊ : ℝ) ∧ stepWord M v w ≤ 2 * v + w + 6 := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hmu : 0 ≤ (m : ℝ) * u := by positivity
  have rnd {x z : ℝ} (h : |z - x| ≤ u * |x|) (hx : 0 ≤ x) (hx' : x ≤ 32 * m + 10) :
      x - 1 / 16 ≤ z ∧ z ≤ x + 1 / 16 := by
    rw [abs_le, abs_of_nonneg hx] at h
    have hsmall := mul_le_mul_of_nonneg_left hx' hu
    constructor <;> nlinarith
  have c := hM.lit 2
  have f := hM.lit (5 / 2)
  norm_num [abs_le] at c f
  have hl : 0 ≤ M.lit 2 := by nlinarith
  have hh : M.lit 2 ≤ 3 := by nlinarith
  have hvu : v * u ≤ 3 * (m * u) := by nlinarith [mul_le_mul_of_nonneg_right hv' hu]
  have lower := mul_le_mul_of_nonneg_right c.1 (by linarith : 0 ≤ v)
  have upper := mul_le_mul_of_nonneg_right c.2 (by linarith : 0 ≤ v)
  have mixed : M.lit 2 * v ≤ 32 * m + 10 := by
    nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ v)]
  have t := rnd (hM.mul (M.lit 2) v) (mul_nonneg hl (show 0 ≤ v by linarith)) mixed
  have tlo : 2 * v - 1 / 8 ≤ M.mul (M.lit 2) v := by simp only [id_eq] at t; nlinarith
  have thi : M.mul (M.lit 2) v ≤ 2 * v + 1 / 8 := by simp only [id_eq] at t; nlinarith
  have z := rnd (hM.add (M.lit (5 / 2)) (M.mul (M.lit 2) v))
    (by simp; nlinarith) (by simp; nlinarith)
  simp only [id_eq] at z
  have s := rnd (hM.add (M.add (M.lit (5 / 2)) (M.mul (M.lit 2) v)) w)
    (by simp; nlinarith) (by simp; nlinarith)
  simp only [id_eq] at s
  have r := rnd (hM.add (M.add (M.add (M.lit (5 / 2)) (M.mul (M.lit 2) v)) w) (M.lit 2))
    (by simp; nlinarith) (by simp; nlinarith)
  change _ ≤ stepWord M v w ∧ stepWord M v w ≤ _ at r
  simp only [id_eq] at r
  have := Nat.lt_floor_add_one (stepWord M v w)
  constructor <;> nlinarith [z.1, z.2, s.1, s.2, r.1, r.2]

/-- A bound on the final rounded word using the declared search budget. -/
theorem stepWord_bounds {M : Machine ℝ} {u v w : ℝ} {m : ℕ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hm : 16 ≤ m) (hv : 1 ≤ v) (hv' : v ≤ 3 * m)
    (hw : 1 ≤ w) (hw' : w ≤ (m : ℝ) + 10) (prec : (32 * (m : ℝ) + 10) * u ≤ 1 / 64) :
    5 / 2 + 2 * v + w ≤ (⌊stepWord M v w⌋₊ : ℝ) ∧ stepWord M v w ≤ 8 * (m : ℝ) + 20 := by
  have h := stepWord_bounds_at_logs hM hu hm hv hv' hw hw' prec
  exact ⟨h.1, by linarith [h.2]⟩

/-- The three final logarithms terminate, the final index passes the public guard, and
the rounded iteration word covers the exact Newton–Schulz count for the floored depth. -/
theorem steps_capacity {M : Machine ℝ} {u l p β : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) {n a b : ℕ} (hn : 2 ≤ n) (hl : 5 ≤ l) (hl' : l ≤ (n : ℝ) + a + 33)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp' : p ≤ 1)
    (hβ : ((2 : ℝ) ^ (16 * (n + a + b + 16)))⁻¹ ≤ β) (hβ' : β ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64) :
    let fuel := 32 * (n + a + b + 16)
    let x := M.div (M.mul (M.mul (M.mul (M.lit 12) (M.lit n)) l) (M.add l (M.lit 1))) p
    let y := M.div (M.mul (M.lit 16) (M.lit n)) β
    ∃ v t w, logValue M fuel x = some v ∧ logValue M fuel y = some t ∧
      logValue M fuel t = some w ∧ 0 ≤ stepWord M v w ∧
      ⌊stepWord M v w⌋₊ ≤ 16 * a + 32 * n + 8 * b + 512 ∧
      newtonSchulzSteps (p / (12 * n * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1))) (β / (16 * n)) ≤
        (⌊stepWord M v w⌋₊ : ℝ) := by
  dsimp only
  let m := n + a + b + 16
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 16 ≤ m := by dsimp [m]; omega
  have hau : 0 ≤ (a : ℝ) * u := by positivity
  have hbu : 0 ≤ (b : ℝ) * u := by positivity
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  have prec' := prec
  push_cast at prec'
  have hsmall : u ≤ 1 / 100 := by nlinarith
  have precLog : (((32 * m : ℕ) : ℝ) + 2) * u ≤ 1 / 16 := by dsimp [m]; push_cast; nlinarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨v, r1, vlo, vhi⟩ := shift_log_capacity (a := a) hM hu (by linarith) hl' hp
    (by nlinarith)
  obtain ⟨t, w, r2, r3, tlo, wlo, whi⟩ := nested_log_capacity hM hu
    (show n ≤ m by dsimp [m]; omega) hm hβ prec
  have vmax : v ≤ 3 * (m : ℝ) := by dsimp [m]; push_cast; linarith
  have br := stepWord_bounds hM hu hm vlo vmax wlo whi prec
  have Lpos : (5 : ℝ) ≤ ⌊l⌋₊ := by exact_mod_cast (Nat.le_floor hl : 5 ≤ ⌊l⌋₊)
  have Llim := Nat.floor_le (by linarith : 0 ≤ l)
  let d := 12 * (n : ℝ) * (⌊l⌋₊ : ℝ) * (⌊l⌋₊ + 1)
  have dp : 2 ≤ d := calc
    (2 : ℝ) ≤ 12 * 2 * 5 * (5 + 1) := by norm_num
    _ ≤ d := by dsimp [d]; gcongr
  have d0 : 0 < d := by linarith
  have rate : 0 < p / d := by positivity
  have half : p / d ≤ 1 / 2 := by rw [div_le_iff₀ d0]; linarith
  have first := stepLog_lower hM hu precLog (show 0 < d / p by positivity)
    (le_trans (show d / p ≤ 12 * (n : ℝ) * l * (l + 1) / p by dsimp [d]; gcongr)
      (shift_target hM hsmall n (by linarith) hp0)) r1
  have second := stepLog_lower hM hu precLog (show 0 < 16 * (n : ℝ) / β by positivity)
    (tolerance_target hM hsmall n hβ0) r2
  have gt : 1 < 16 * (n : ℝ) / β := by rw [lt_div_iff₀ hβ0]; linarith
  have third := stepLog_lower hM hu precLog (Real.logb_pos one_lt_two gt)
    (show Real.logb 2 (16 * (n : ℝ) / β) ≤ 3 / 2 * t by linarith) r3
  refine ⟨v, t, w, r1, r2, r3, ?_, ?_, ?_⟩
  · by_contra! hneg
    rw [Nat.floor_of_nonpos hneg.le, Nat.cast_zero] at br
    linarith [br.1]
  · apply Nat.floor_le_of_le
    dsimp [m] at br
    push_cast at br ⊢
    linarith [br.2]
  · change newtonSchulzSteps (p / d) (β / (16 * n)) ≤ _
    rw [newtonSchulzSteps, abs_of_pos rate, min_eq_left half, inv_div, inv_div]
    linarith [br.1]

end NLAlib.SpectralBisection.RelativeAutomatic
