/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Schedule

/-!
# Bounds on the size of the automatic bisection schedule

Positive dyadic lower bounds on the two requests give upper bounds on the two natural
indices the driver computes. These bounds can be used for index queries and storage checks
while using the actual selected depth and iteration cap in the bisection itself.
[Shah2024, Section 4]

## Main results

* `NLAlib.SpectralBisection.relativeBisectionSchedule_dims_le` bounds the two computed indices.
* `NLAlib.SpectralBisection.relativeBisectionSchedule_log_dims_le` bounds the schedule
  in the requests.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open FrobeniusScaling

private theorem cast_succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  exact_mod_cast n.lt_two_pow_self

private theorem cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n :=
  (le_add_of_nonneg_right zero_le_one).trans (cast_succ_le_two_pow n)

private theorem logb_le_of_le_two_pow {y : ℝ} {k : ℕ} (hy : 0 < y) (h : y ≤ 2 ^ k) :
    Real.logb 2 y ≤ k := by
  have hlog := Real.logb_le_logb_of_le one_lt_two hy h
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog

private theorem inv_min_le {x y z : ℝ} (hx : x⁻¹ ≤ z) (hy : y⁻¹ ≤ z) :
    (min x y)⁻¹ ≤ z := by
  rcases le_total x y with h | h
  · simpa only [min_eq_left h] using hx
  · simpa only [min_eq_right h] using hy

private theorem tolerance_inv_le {n q a : ℕ} {δ : ℚ} (hnq : (n : ℝ) + 1 ≤ 2 ^ q)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) :
    (bisectionTolerance n δ)⁻¹ ≤ 2 ^ (a + q + 15) := by
  have hden : 64 * ((n.sqrt : ℝ) + 1) ≤ 2 ^ (q + 15) := by
    have hs : (n.sqrt : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
    rw [pow_add]
    calc
      _ ≤ 64 * (n + 1 : ℝ) := by linarith
      _ ≤ (2 ^ q : ℝ) * 64 := by linarith
      _ ≤ _ := by gcongr; norm_num
  refine inv_min_le ?_ ?_
  · change (((δ / (64 * ((n.sqrt : ℚ) + 1)) : ℚ) : ℝ))⁻¹ ≤ _
    push_cast
    rw [inv_div, div_eq_mul_inv, show a + q + 15 = (q + 15) + a by omega, pow_add]
    have hδ0 : 0 < (δ : ℝ) := lt_of_lt_of_le (by positivity) hδ
    exact mul_le_mul hden (inv_le_of_inv_le₀ (by positivity) hδ) (inv_nonneg.mpr hδ0.le)
      (by positivity)
  · rw [inv_pow, inv_inv]
    exact pow_le_pow_right₀ one_le_two (by omega)

private theorem depth_le {n q a : ℕ} {δ : ℚ} (hnq : (n : ℝ) + 1 ≤ 2 ^ q)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) :
    bisectionDepth (bisectionTolerance n δ) ≤ q + a + 20 := by
  have hp : 0 < (δ : ℝ) := lt_of_lt_of_le (by positivity) hδ
  have he : 0 < bisectionTolerance n δ := by
    refine lt_min ?_ (by positivity)
    exact_mod_cast tolerance_pos n (show 0 < δ by exact_mod_cast hp)
  have hc := Nat.ceil_le.mpr (logb_le_of_le_two_pow (inv_pos.mpr he) (tolerance_inv_le hnq hδ))
  unfold bisectionDepth
  omega

private theorem log_factor_le {n m q b : ℕ} {p : ℝ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hnq : (n : ℝ) ≤ 2 ^ q) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1) :
    2 * √2 * √(n : ℝ) + √(Real.log (96 * n * m / p)) ≤ 2 ^ (8 + 2 * q + b) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ 96 * (n : ℝ) * m / p := by
    rw [le_div_iff₀ hp0]
    calc
      _ ≤ 96 * ((1 : ℝ) * 1) := by linarith
      _ ≤ _ := by gcongr <;> nlinarith
  have hlog : √(Real.log (96 * (n : ℝ) * m / p)) ≤ 96 * (n : ℝ) * m / p := by
    have h₁ := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hX : 96 * (n : ℝ) * m / p ≤ 2 ^ (7 + 2 * q + b) := by
    rw [div_eq_mul_inv, pow_add, pow_add, mul_comm 2 q, pow_mul]
    have hm' : (m : ℝ) ≤ 2 ^ q :=
      (by exact_mod_cast hmn : (m : ℝ) ≤ n).trans hnq
    have hpb := inv_le_of_inv_le₀ (show 0 < (2 : ℝ) ^ b by positivity) hp
    calc
      _ ≤ 128 * (2 ^ q : ℝ) * 2 ^ q * 2 ^ b := by
        gcongr; norm_num
      _ = _ := by ring
  have hs : 2 * √2 * √(n : ℝ) ≤ 2 ^ (7 + 2 * q + b) := by
    have hs₂ : √(2 : ℝ) ≤ 2 := Real.sqrt_le_self_iff.mpr (Or.inr (by norm_num))
    have hsn : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hn1)
    calc
      _ ≤ 4 * (n : ℝ) := by gcongr; linarith
      _ ≤ 4 * 2 ^ q := by gcongr
      _ = 2 ^ (2 + q) := by rw [pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
  calc
    _ ≤ 2 ^ (7 + 2 * q + b) + 2 ^ (7 + 2 * q + b) := add_le_add hs (hlog.trans hX)
    _ = _ := by rw [show 8 + 2 * q + b = 1 + (7 + 2 * q + b) by omega, pow_add]; ring

private theorem sqrt_product_le {n m q : ℕ} (hn : 0 < n) (hm : m ≤ n) (hnq : (n : ℝ) ≤ 2 ^ q) :
    √((n : ℝ) * m * min (n : ℝ) (Real.exp 1)) ≤ (2 : ℝ) ^ (2 * q) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  calc
    _ ≤ (n : ℝ) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc
        _ ≤ n * (n : ℝ) * n := by gcongr; exact min_le_left _ _
        _ = (n : ℝ) ^ 3 := by ring
        _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hn1 (by decide)
    _ ≤ _ := by
      rw [mul_comm 2 q, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hnq _

private theorem threshold_lower {n L q a b : ℕ} {ε p : ℝ}
    (hn : 0 < n) (hnq : (n : ℝ) ≤ 2 ^ q) (hL : 5 ≤ L) (hε : ((2 : ℝ) ^ (a + q + 15))⁻¹ ≤ ε)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1) :
    ((2 : ℝ) ^ (a + 5 * q + 3 * L + 2 * b + 30))⁻¹ ≤ signThresholdBound n L ε p := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL5 : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  let m := min n (L + 1)
  have hm : 0 < m := lt_min hn (Nat.succ_pos _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hden : 0 < 52 * (L : ℝ) ^ 2 * (2 * L - 1) *
        √(n * m * min (n : ℝ) (Real.exp 1)) *
        (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * m / p))) := by
    have hprod : 0 < (n : ℝ) * m * min (n : ℝ) (Real.exp 1) := by positivity
    have hL2 : 0 < 2 * (L : ℝ) - 1 := by linarith
    positivity
  have hd : 52 * (L : ℝ) ^ 2 * (2 * L - 1) *
        √(n * m * min (n : ℝ) (Real.exp 1)) *
        (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * m / p))) ≤
        2 ^ (15 + 3 * L + 4 * q + b) := by
    have hLsq : (L : ℝ) ^ 2 ≤ 2 ^ (2 * L) := by
      rw [mul_comm 2 L, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (cast_le_two_pow L) _
    have h2L : 2 * (L : ℝ) - 1 ≤ 2 ^ (L + 1) := by
      rw [pow_succ]
      linarith [cast_le_two_pow L]
    have h52 : (52 : ℝ) ≤ 2 ^ 6 := by norm_num
    have h2Lpos : 1 ≤ 2 * (L : ℝ) := by linarith
    calc
      _ ≤ (2 : ℝ) ^ 6 * 2 ^ (2 * L) * 2 ^ (L + 1) * 2 ^ (2 * q) *
          2 ^ (8 + 2 * q + b) := by
        gcongr
        · exact sqrt_product_le hn (min_le_left _ _) hnq
        · exact log_factor_le hn hm (min_le_left _ _) hnq hp hp1
      _ = _ := by
        simp only [← pow_add]
        congr 1
        omega
  have hnum : ((2 : ℝ) ^ (a + q + 15 + b))⁻¹ ≤ ((L : ℝ) - 1) ^ 2 * ε * √p := by
    have h₁ : 1 ≤ ((L : ℝ) - 1) ^ 2 := by nlinarith
    have hs : p ≤ √p := by
      nlinarith [Real.sq_sqrt hp0.le, Real.sqrt_nonneg p]
    simp only [← inv_pow]
    calc
      _ = 1 * (2 : ℝ)⁻¹ ^ (a + q + 15) * (2 : ℝ)⁻¹ ^ b := by ring
      _ ≤ _ := by
        rw [inv_pow, inv_pow]
        exact mul_le_mul (mul_le_mul h₁ hε (by positivity) (by positivity))
          (hp.trans hs) (by positivity) (by positivity)
  unfold signThresholdBound
  have hmcast : (m : ℝ) = min (n : ℝ) (L + 1) := by simp [m, Nat.cast_min]
  rw [← hmcast]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hd).trans_eq' ?_
  rw [div_eq_mul_inv]
  simp only [← inv_pow, ← pow_add]
  congr 1
  omega

private theorem threshold_le_one {n L : ℕ} {ε p : ℝ}
    (hn : 0 < n) (hL : 5 ≤ L) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hp1 : p ≤ 1) :
    signThresholdBound n L ε p ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL5 : (5 : ℝ) ≤ L := by exact_mod_cast hL
  have hLsq : ((L : ℝ) - 1) ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith
  have hs : √p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp1
  have hm : (1 : ℝ) ≤ min (n : ℝ) (L + 1) := le_min hn1 (by linarith)
  have he : (1 : ℝ) ≤ min (n : ℝ) (Real.exp 1) :=
    le_min hn1 (Real.one_le_exp (by norm_num))
  have hroot : 1 ≤ √((n : ℝ) * min (n : ℝ) (L + 1) * min (n : ℝ) (Real.exp 1)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    calc
      (1 : ℝ) ^ 2 = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hs₁ : 1 ≤ 2 * √2 * √(n : ℝ) := by
    have hs₂ : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hs₃ : 1 ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hn1
    calc
      (1 : ℝ) ≤ 2 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hterm : 1 ≤ 2 * √2 * √(n : ℝ) +
      √(Real.log (96 * n * min (n : ℝ) (L + 1) / p)) :=
    hs₁.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hfactor : 0 < 2 * (L : ℝ) - 1 := by linarith
  have hroot0 := zero_lt_one.trans_le hroot
  have hterm0 := zero_lt_one.trans_le hterm
  unfold signThresholdBound
  rw [div_le_iff₀ (by positivity : 0 < 52 * (L : ℝ) ^ 2 * (2 * L - 1) *
    √(n * min (n : ℝ) (L + 1) * min (n : ℝ) (Real.exp 1)) *
    (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * min (n : ℝ) (L + 1) / p))))]
  calc
    _ ≤ (L : ℝ) ^ 2 * 1 * 1 := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      calc
        _ = 1 * (L : ℝ) ^ 2 * 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr <;> first | positivity | linarith

private theorem steps_le {n L q b k : ℕ} {p β : ℝ}
    (hn : 0 < n) (hnq : (n : ℝ) ≤ 2 ^ q) (hL : 5 ≤ L) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p)
    (hβ : ((2 : ℝ) ^ k)⁻¹ ≤ β) (hβ1 : β ≤ 1) :
    ⌈newtonSchulzSteps (p / (12 * n * L * (L + 1))) (β / (16 * n))⌉₊ ≤
      17 + 3 * q + 4 * L + 2 * b + k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have ha : (p / (12 * (n : ℝ) * L * (L + 1)))⁻¹ ≤ 2 ^ (5 + q + 2 * L + b) := by
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ (2 : ℝ) ^ 4 * 2 ^ q * 2 ^ L * 2 ^ L * 2 ^ b := by
        gcongr
        · norm_num
        · exact cast_le_two_pow L
        · exact cast_succ_le_two_pow L
        · exact inv_le_of_inv_le₀ (by positivity) hp
      _ ≤ _ := by
        simp only [← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)
  have hb : (β / (16 * (n : ℝ)))⁻¹ ≤ 2 ^ (4 + q + k) := by
    rw [inv_div, div_eq_mul_inv, pow_add, pow_add]
    gcongr
    · norm_num
    · exact inv_le_of_inv_le₀ (by positivity) hβ
  have hb₁ : 1 ≤ (β / (16 * (n : ℝ)))⁻¹ := by
    rw [inv_div, le_div_iff₀ hβ0]
    linarith
  have hlog := logb_le_of_le_two_pow (inv_pos.mpr (by positivity)) hb
  have hlog₀ := Real.logb_nonneg one_lt_two hb₁
  have hloglog : Real.logb 2 (Real.logb 2 (β / (16 * (n : ℝ)))⁻¹) ≤
      (4 + q + k : ℕ) := by
    rcases hlog₀.eq_or_lt with hz | hpos
    · rw [← hz, Real.logb_zero]; positivity
    · exact logb_le_of_le_two_pow hpos (hlog.trans (cast_le_two_pow _))
  have hx : 0 < p / (12 * (n : ℝ) * L * (L + 1)) := by positivity
  have hmin : (min (p / (12 * (n : ℝ) * L * (L + 1))) (1 / 2))⁻¹ ≤
      2 ^ (5 + q + 2 * L + b) := by
    refine inv_min_le ha ?_
    rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2)
      (show 1 ≤ 5 + q + 2 * L + b by omega)
  have hfirst := logb_le_of_le_two_pow (inv_pos.mpr (lt_min hx (by norm_num))) hmin
  rw [Nat.ceil_le, newtonSchulzSteps, abs_of_pos hx]
  push_cast at hfirst hloglog ⊢
  linarith

private theorem schedule_dims_le {n q a b : ℕ} {δ : ℚ} {p u : ℝ} {round : ℝ → ℝ}
    (hn : 2 ≤ n) (hnq : (n : ℝ) + 1 ≤ 2 ^ q) (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1) (hu : u ≤ 1 / 4)
    (err : ∀ y, |round y - y| ≤ u * |y|) :
    let d := (relativeBisectionSchedule n δ p round).dims n
    d 1 ≤ q + a + 20 ∧ d 2 ≤ 8 * a + 16 * q + 4 * b + 200 := by
  have hq : (n : ℝ) ≤ 2 ^ q := (le_add_of_nonneg_right zero_le_one).trans hnq
  let ε := bisectionTolerance n δ
  let L := bisectionDepth ε
  let β := (relativeBisectionSchedule n δ p round).beta
  have hδ0 : 0 < δ := by exact_mod_cast (lt_of_lt_of_le (by positivity) hδ : 0 < (δ : ℝ))
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hL : 5 ≤ L := Nat.le_add_left 5 _
  have hLmax : L ≤ q + a + 20 := depth_le hnq hδ
  have hε0 : 0 < ε := lt_min (by exact_mod_cast tolerance_pos n hδ0) (by positivity)
  have hε : ((2 : ℝ) ^ (a + q + 15))⁻¹ ≤ ε :=
    (inv_le_comm₀ (by positivity) hε0).mpr (tolerance_inv_le hnq hδ)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨hbLo, hbHi⟩ := relativeBisectionSchedule_beta_mem (n := n) (by omega) hδ0 hp0 hu err
  have lower := threshold_lower (L := L) (by omega : 0 < n) hq hL hε hp hp1
  have hb : ((2 : ℝ) ^ (a + 5 * q + 3 * L + 2 * b + 31))⁻¹ ≤ β := by
    calc
      _ = ((2 : ℝ) ^ (a + 5 * q + 3 * L + 2 * b + 30))⁻¹ / 2 := by
        rw [show a + 5 * q + 3 * L + 2 * b + 31 = (a + 5 * q + 3 * L + 2 * b + 30) + 1
          by omega, pow_succ]
        field_simp
      _ ≤ _ := (div_le_div_of_nonneg_right lower (by norm_num)).trans hbLo.le
  have hb1 : β ≤ 1 := hbHi.trans (threshold_le_one (by omega) hL hε0.le hε1 hp1)
  have hc := steps_le (n := n) (L := L) (by omega) hq hL hp hb hb1
  change L ≤ _ ∧ ⌈newtonSchulzSteps (p / (12 * n * L * (L + 1))) (β / (16 * n))⌉₊ ≤ _
  exact ⟨hLmax, hc.trans (by omega)⟩

/-- For an order at least two, positive requests no smaller than the two inverse powers
of two, and rounding with relative error at most one quarter, the schedule's depth is
at most $n+a+20$ and its sign cap is at most $8a+16n+4b+200$.
The two exponents bound input representations and do not set the actual schedule.
[Shah2024, Section 4] -/
theorem relativeBisectionSchedule_dims_le {n a b : ℕ} {δ : ℚ} {p u : ℝ} {round : ℝ → ℝ}
    (hn : 2 ≤ n) (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1) (hu : u ≤ 1 / 4)
    (err : ∀ y, |round y - y| ≤ u * |y|) :
    let d := (relativeBisectionSchedule n δ p round).dims n
    d 1 ≤ n + a + 20 ∧ d 2 ≤ 8 * a + 16 * n + 4 * b + 200 :=
  schedule_dims_le hn (cast_succ_le_two_pow n) hδ hp hp1 hu err

/-- Logarithmic depth and Newton–Schulz cap for order at least two, positive requests,
failure probability at most one and relative rounding error at most one quarter.
The integer logs are ceilings of base-two logarithms, clipped below at zero.
[Shah2024, Section 4] -/
theorem relativeBisectionSchedule_log_dims_le {n : ℕ} {δ : ℚ} {p u : ℝ} {round : ℝ → ℝ}
    (hn : 2 ≤ n) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : u ≤ 1 / 4)
    (err : ∀ y, |round y - y| ≤ u * |y|) :
    let q := Nat.clog 2 (n + 1)
    let a := ⌈Real.logb 2 (δ : ℝ)⁻¹⌉₊
    let b := ⌈Real.logb 2 p⁻¹⌉₊
    let d := (relativeBisectionSchedule n δ p round).dims n
    d 1 ≤ q + a + 20 ∧ d 2 ≤ 8 * a + 16 * q + 4 * b + 200 := by
  have dyadic {t : ℝ} (ht : 0 < t) : ((2 : ℝ) ^ ⌈Real.logb 2 t⁻¹⌉₊)⁻¹ ≤ t := by
    apply (inv_le_comm₀ (by positivity) ht).mpr
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow one_lt_two (inv_pos.mpr ht)).mp (Nat.le_ceil _)
  exact schedule_dims_le hn (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (n + 1))
    (dyadic (by exact_mod_cast hδ)) (dyadic hp) hp1 hu err

end NLAlib.SpectralBisection
