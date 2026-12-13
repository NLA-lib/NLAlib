/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticLog

/-!
# Request bounds for automatically selecting the bisection depth

The scalar requests remain stored real numbers. A lower bound on the requested tolerance
gives a sufficient capacity for the doubling loop and the subsequent bounded index read.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.depth_capacity` certifies the stored recursion depth.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- Factor-two envelope for a rounded nonnegative result at unit roundoff at most one quarter. -/
theorem relative_interval {u x z : ℝ} (h : |z - x| ≤ u * |x|) (hx : 0 ≤ x)
    (hu : u ≤ 1 / 4) : x / 2 ≤ z ∧ z ≤ 2 * x := by
  rw [abs_of_nonneg hx, abs_le] at h
  have := mul_le_mul_of_nonneg_right hu hx
  constructor <;> nlinarith

/-- Factor-two envelope for a nonnegative machine literal. -/
theorem lit_interval {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) (q : ℚ) (hq : 0 ≤ q) :
    (q : ℝ) / 2 ≤ M.lit q ∧ M.lit q ≤ 2 * (q : ℝ) :=
  relative_interval (hM.lit q) (by exact_mod_cast hq) hu

/-- The rounding sequence computing the tolerance in the automatic schedule. -/
noncomputable def toleranceWord (M : Machine ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  min (M.lit (1 / 65536))
    (M.div δ (M.mul (M.lit 64) (M.add (M.sqrt (M.lit n)) (M.lit 1))))

/-- A lower bound for the stored tolerance and an upper bound for its rounded reciprocal.
The dyadic input range alone controls the exponential scale of the first logarithm target. -/
theorem toleranceWord_bounds_of_order {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) {n a e : ℕ} {δ : ℝ} (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ)
    (heOrder : n + 1 ≤ 2 ^ e) :
    0 < toleranceWord M n δ ∧ toleranceWord M n δ ≤ (2 : ℝ)⁻¹ ^ 15 ∧
    M.div (M.lit 1) (toleranceWord M n δ) ≤ 2 ^ (a + e + 19) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  let den := M.mul (M.lit 64) (M.add (M.sqrt (M.lit n)) (M.lit 1))
  have one := lit_interval hM hu 1 (by norm_num)
  have sixty := lit_interval hM hu 64 (by norm_num)
  have clamp := lit_interval hM hu (1 / 65536) (by norm_num)
  have order := lit_interval hM hu n (by positivity)
  norm_num at one sixty clamp
  push_cast at order
  have hn : 0 ≤ M.lit n := le_trans (by positivity) order.1
  have root := relative_interval (x := Real.sqrt (M.lit n)) (z := M.sqrt (M.lit n))
    (by simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt (M.lit n) hn)
    (Real.sqrt_nonneg _) hu
  have hroot : Real.sqrt (M.lit n) ≤ (n : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [order.2, sq_nonneg (n : ℝ)]⟩
  have hroot0 : 0 ≤ M.sqrt (M.lit n) := le_trans (by positivity) root.1
  have hsum := relative_interval (hM.add (M.sqrt (M.lit n)) (M.lit 1))
    (show 0 ≤ M.sqrt (M.lit n) + M.lit 1 by linarith) hu
  simp only [id_eq] at hsum
  have hsum0 : 0 < M.add (M.sqrt (M.lit n)) (M.lit 1) := by linarith [hsum.1, one.1]
  have hden := relative_interval (hM.mul (M.lit 64) (M.add (M.sqrt (M.lit n)) (M.lit 1)))
    (mul_nonneg (by linarith : 0 ≤ M.lit 64) hsum0.le) hu
  simp only [id_eq] at hden
  have hden0 : 0 < den := lt_of_lt_of_le (by
    exact div_pos (mul_pos (by linarith : 0 < M.lit 64) hsum0) (by norm_num)) hden.1
  have hdmax : den ≤ 4096 * ((n : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_right sixty.2 hsum0.le
    dsimp [den]
    linarith [hden.2, hsum.2, root.2, one.2]
  have htol := relative_interval (hM.div δ den hden0.ne') (div_nonneg hδ0.le hden0.le) hu
  simp only [id_eq] at htol
  have htolPos : 0 < M.div δ den := lt_of_lt_of_le (by positivity) htol.1
  have he : 0 < toleranceWord M n δ := lt_min (by linarith [clamp.1]) htolPos
  refine ⟨he, (min_le_left _ _).trans (by norm_num at clamp ⊢; linarith), ?_⟩
  have hrec := relative_interval (x := M.lit 1 / toleranceWord M n δ)
    (hM.div (M.lit 1) _ he.ne') (div_nonneg (by linarith [one.1]) he.le) hu
  refine hrec.2.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ he]
  have hpow : (n : ℝ) + 1 ≤ 2 ^ e := by exact_mod_cast heOrder
  have hδpow := (inv_le_iff_one_le_mul₀ (by positivity : 0 < (2 : ℝ) ^ a)).mp hδ
  suffices 4 ≤ (2 : ℝ) ^ (a + e + 19) * toleranceWord M n δ by linarith [one.2]
  unfold toleranceWord
  rcases le_total (M.lit (1 / 65536)) (M.div δ den) with hc | hc
  · rw [min_eq_left hc]
    have hp : (2 : ℝ) ^ 19 ≤ 2 ^ (a + e + 19) := pow_le_pow_right₀ one_le_two (by omega)
    have hb := mul_le_mul hp clamp.1 (by norm_num) (by positivity)
    norm_num at hb
    linarith
  · rw [min_eq_right hc, pow_add, pow_add]
    have h4 : (4 * den) ≤ ((2 : ℝ) ^ e * (2 : ℝ) ^ 19) / 2 := by
      norm_num
      nlinarith [hdmax, hpow]
    have hmain := mul_le_mul_of_nonneg_left (by
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1) hden0).mpr
      linarith [h4] : (4 : ℝ) / 1 ≤ ((2 : ℝ) ^ e * 2 ^ 19 / 2) / den)
      (show 0 ≤ (2 : ℝ) ^ a * δ by positivity)
    have ht : (2 : ℝ) ^ a * 2 ^ e * 2 ^ 19 * (δ / den / 2) ≥ 4 := by
      rw [div_one] at hmain
      calc
        (4 : ℝ) ≤ 4 * ((2 : ℝ) ^ a * δ) := by linarith
        _ = ((2 : ℝ) ^ a * δ) * 4 := mul_comm _ _
        _ ≤ ((2 : ℝ) ^ a * δ) * (2 ^ e * 2 ^ 19 / 2 / den) := hmain
        _ = _ := by ring
    exact ht.trans (mul_le_mul_of_nonneg_left htol.1 (by positivity))

/-- A lower bound for the stored tolerance and an upper bound for its rounded reciprocal.
The dyadic input range alone controls the exponential scale of the first logarithm target. -/
theorem toleranceWord_bounds {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 4) {n a : ℕ} {δ : ℝ} (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) :
    0 < toleranceWord M n δ ∧ toleranceWord M n δ ≤ (2 : ℝ)⁻¹ ^ 15 ∧
    M.div (M.lit 1) (toleranceWord M n δ) ≤ 2 ^ (a + n + 19) :=
  toleranceWord_bounds_of_order hM hu hδ n.lt_two_pow_self

private theorem tight_interval {u z x : ℝ} (hu : u ≤ 1 / 64)
    (h : |z - x| ≤ u * |x|) (hx : 0 ≤ x) :
    63 / 64 * x ≤ z ∧ z ≤ 65 / 64 * x := by
  rw [abs_of_nonneg hx, abs_le] at h
  have := mul_le_mul_of_nonneg_right hu hx
  constructor <;> nlinarith

/-- The tolerance selected with relative scalar arithmetic leaves the residual margin
needed after restoring the eigenvalues to their original scale. -/
theorem toleranceWord_request {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : u ≤ 1 / 64) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * toleranceWord M n δ ≤ δ / (20 * (√(n : ℝ) + 1)) := by
  have order := tight_interval hu (hM.lit (n : ℚ)) (show 0 ≤ ((n : ℚ) : ℝ) by positivity)
  simp only [id_eq, Rat.cast_natCast] at order
  have h0 : 0 ≤ M.lit n := le_trans (by positivity) order.1
  have hs := (Real.le_sqrt (by positivity : 0 ≤ 15 / 16 * √(n : ℝ)) h0).2
    (show (15 / 16 * √(n : ℝ)) ^ 2 ≤ M.lit n by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [order.1, Nat.cast_nonneg n (α := ℝ)])
  have root := tight_interval (x := √(M.lit n)) (z := M.sqrt (M.lit n)) hu
    (by simpa only [id_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.sqrt (M.lit n) h0)
    (Real.sqrt_nonneg _)
  have hroot0 := le_trans (by positivity) root.1
  have one := tight_interval hu (hM.lit 1) (by norm_num)
  have sixty := tight_interval hu (hM.lit 64) (by norm_num)
  norm_num at one sixty
  have add := tight_interval hu (hM.add (M.sqrt (M.lit n)) (M.lit 1))
    (by simp only [id_eq]; linarith [one.1])
  simp only [id_eq] at add
  have hsum : 7 / 8 * (√(n : ℝ) + 1) ≤ M.add (M.sqrt (M.lit n)) (M.lit 1) := by
    linarith [add.1, root.1, one.1, Real.sqrt_nonneg (n : ℝ)]
  let den := M.mul (M.lit 64) (M.add (M.sqrt (M.lit n)) (M.lit 1))
  have sumpos : 0 ≤ M.add (M.sqrt (M.lit n)) (M.lit 1) := le_trans (by positivity) hsum
  have mul := tight_interval hu (hM.mul (M.lit 64) (M.add (M.sqrt (M.lit n)) (M.lit 1)))
    (mul_nonneg (by simp only [id_eq]; linarith [sixty.1]) sumpos)
  simp only [id_eq] at mul
  have hlo : 48 * (√(n : ℝ) + 1) ≤ den := by
    have hm := mul_le_mul_of_nonneg_right sixty.1 sumpos
    dsimp [den]
    linarith [mul.1, Real.sqrt_nonneg (n : ℝ)]
  have hden : 0 < den := lt_of_lt_of_le (by positivity) hlo
  have div := tight_interval (x := δ / den) hu (hM.div δ den hden.ne') (div_nonneg hδ hden.le)
  calc
    2 * toleranceWord M n δ ≤ 2 * M.div δ den :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ ≤ 2 * (65 / 64 * (δ / den)) := mul_le_mul_of_nonneg_left div.2 (by norm_num)
    _ = ((2 * (65 / 64)) * δ) / den := by ring
    _ ≤ δ / (20 * (√(n : ℝ) + 1)) := by
      apply (div_le_div_iff₀ hden (by positivity)).mpr
      have hscale : 2 * (65 / 64) * (20 * (√(n : ℝ) + 1)) ≤ den := by
        linarith [Real.sqrt_nonneg (n : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_left hscale hδ]

private theorem sharp_fuel {u : ℝ} (hu : 0 ≤ u) (k : ℕ)
    (hp : ((k : ℝ) + 2) * u ≤ 1 / 2) :
    (2 : ℝ) ^ k ≤ (1 - u) * (2 * (1 - u)) ^ (k + 1) := by
  have hku : 0 ≤ (k : ℝ) * u := by positivity
  have hb := one_add_le_pow_of_two_add_nonneg (a := -u) (by nlinarith) (k + 2)
  simp only [← sub_eq_add_neg, Nat.cast_add, Nat.cast_ofNat, mul_neg] at hb
  have hhalf : (1 / 2 : ℝ) ≤ (1 - u) ^ (k + 2) := by linarith
  calc
    (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) * (1 / 2) := by rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ (k + 1) * (1 - u) ^ (k + 2) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ (1 - u) (k + 1)]; ring

private theorem lit_abs {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (k : ℕ) :
    |M.lit k - (k : ℝ)| ≤ u * k := by
  simpa only [id_eq, Rat.cast_natCast, Nat.abs_cast] using hM.lit k

/-- The two rounded additions taking a doubling count to the stored depth remain
within one unit of $j+7$ at a precision proportional to the count. -/
theorem depthWord_interval {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    (j : ℕ) (hp : ((j : ℝ) + 8) * u ≤ 1 / 16) :
    let b := M.add (M.lit j) (M.lit 2)
    let d := M.add b (M.lit 5)
    (j : ℝ) + 6 ≤ d ∧ d ≤ (j : ℝ) + 8 := by
  have hju : 0 ≤ (j : ℝ) * u := by positivity
  have hj := abs_le.mp (lit_abs hM j)
  have h2 := abs_le.mp (lit_abs hM 2)
  have h5 := abs_le.mp (lit_abs hM 5)
  norm_num at h2 h5
  let v := M.lit j + M.lit 2
  have hv : (j : ℝ) + 2 - 1 / 16 ≤ v ∧ v ≤ (j : ℝ) + 2 + 1 / 16 := by
    dsimp [v]; constructor <;> nlinarith
  have hv0 : 0 ≤ v := by linarith [Nat.cast_nonneg j (α := ℝ), hv.1]
  have hvu : u * v ≤ 1 / 16 := by
    have hm := mul_le_mul_of_nonneg_left hv.2 hu
    nlinarith
  have hadd := hM.add (M.lit j) (M.lit 2)
  change |M.add (M.lit j) (M.lit 2) - v| ≤ u * |v| at hadd
  rw [abs_of_nonneg hv0, abs_le] at hadd
  let s := M.add (M.lit j) (M.lit 2) + M.lit 5
  have hs : (j : ℝ) + 7 - 1 / 4 ≤ s ∧ s ≤ (j : ℝ) + 7 + 1 / 4 := by
    dsimp [s]; constructor <;> nlinarith
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg j (α := ℝ), hs.1]
  have hsu : u * s ≤ 1 / 16 := by
    have hm := mul_le_mul_of_nonneg_left hs.2 hu
    nlinarith
  have h := hM.add (M.add (M.lit j) (M.lit 2)) (M.lit 5)
  change |M.add (M.add (M.lit j) (M.lit 2)) (M.lit 5) - s| ≤ u * |s| at h
  rw [abs_of_nonneg hs0, abs_le] at h
  dsimp only
  constructor <;> linarith [hs.1, hs.2]

/-- Relative error in the reciprocal and every doubling still leaves one full exponent of
slack when estimating the reciprocal of the stored tolerance. -/
private theorem reciprocal_le_next {M : Machine ℝ} {u ε : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hε : 0 < ε) (j : ℕ) (hprec : ((j : ℝ) + 8) * u ≤ 1 / 16)
    (hc : M.div (M.lit 1) ε ≤ doubled M j) : ε⁻¹ ≤ (2 : ℝ) ^ (j + 1) := by
  have hju : 0 ≤ (j : ℝ) * u := by positivity
  have hu16 : u ≤ 1 / 16 := by nlinarith
  have hlit := abs_le.mp (lit_abs hM 1)
  norm_num at hlit
  have h1 : 0 < M.lit 1 := by linarith [hlit.1]
  have hr := hM.div (M.lit 1) ε hε.ne'
  simp only [id_eq, abs_of_nonneg (div_nonneg h1.le hε.le), abs_le] at hr
  have hl : (1 - u) * M.lit 1 / ε ≤ M.div (M.lit 1) ε := by
    rw [mul_div_assoc]
    nlinarith [hr.1]
  have h3 : 3 / 4 ≤ (1 - u) * M.lit 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith [hlit.1] : 15 / 16 ≤ M.lit 1)
      (show 0 ≤ 1 - u by linarith)
    nlinarith
  have hinv : 3 / 4 * ε⁻¹ ≤ M.div (M.lit 1) ε := by
    simpa only [div_eq_mul_inv] using (div_le_div_of_nonneg_right h3 hε.le).trans hl
  have hpow := one_add_pow_sub_one_le (n := j + 1) hu (by push_cast; nlinarith)
  have hs : (((j + 1 : ℕ) : ℝ) * u) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    gcongr
    push_cast
    nlinarith
  have hfrac : (1 + u) ^ (j + 1) ≤ 3 / 2 := by push_cast at hs hpow; nlinarith
  have hupper := (doubled_bounds hM hu (by linarith) j).2
  rw [mul_pow] at hupper
  have hlim := mul_le_mul_of_nonneg_left hfrac (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)
  rw [pow_succ] at hlim ⊢
  nlinarith [hinv.trans hc]

/-- The first doubling search and the subsequent depth conversion both fit the driver's
configured limits. The hypotheses involve only the input request, matrix order and precision. -/
theorem depth_capacity {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    {n a b : ℕ} {δ : ℝ} (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ)
    (hprec : ((n : ℝ) + a + 32) * u ≤ 1 / 16) :
    let ε := toleranceWord M n δ
    let x := M.div (M.lit 1) ε
    ∃ v, logValue M (32 * (n + a + b + 16)) x = some v ∧
      0 ≤ M.add v (M.lit 5) ∧
      ⌈Real.logb 2 ε⁻¹⌉₊ + 5 ≤ ⌊M.add v (M.lit 5)⌋₊ ∧ ⌊M.add v (M.lit 5)⌋₊ ≤ n + a + 32 := by
  classical
  let k := a + n + 19
  let fuel := 32 * (n + a + b + 16)
  let x := M.div (M.lit 1) (toleranceWord M n δ)
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  have hau : 0 ≤ (a : ℝ) * u := by positivity
  have hquarter : u ≤ 1 / 4 := by nlinarith
  have hclose : ((k : ℝ) + 2) * u ≤ 1 / 2 := by dsimp [k]; push_cast; nlinarith
  have htarget : x ≤ 2 ^ k := (toleranceWord_bounds hM hquarter hδ).2.2
  have hreach : x ≤ doubled M (k + 1) :=
    (htarget.trans (sharp_fuel hu k hclose)).trans (doubled_bounds hM hu (by linarith) _).1
  have hfits : k + 1 ≤ fuel := by dsimp [k, fuel]; omega
  have h : ∃ j ≤ fuel, x ≤ doubled M j := ⟨_, hfits, hreach⟩
  let j := Nat.find h
  have hj : j ≤ k + 1 := Nat.find_min' h ⟨hfits, hreach⟩
  have hj' : (j : ℝ) ≤ n + a + 20 := by
    have hk : (k : ℝ) = a + n + 19 := by simp [k]
    have : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hj
    linarith
  have hp : ((j : ℝ) + 8) * u ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right (by linarith) hu).trans hprec
  have hd := depthWord_interval hM hu j hp
  dsimp only at hd
  have hd0 : 0 ≤ M.add (M.add (M.lit j) (M.lit 2)) (M.lit 5) := by linarith [hd.1]
  have hε := (toleranceWord_bounds (n := n) hM hquarter hδ).1
  have hnext := reciprocal_le_next hM hu hε j hp (Nat.find_spec h).2
  have hlog := Real.logb_le_logb_of_le one_lt_two (inv_pos.mpr hε) hnext
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  have hceil := Nat.ceil_le.mpr hlog
  refine ⟨_, dif_pos h, hd0, ?_, ?_⟩
  · apply Nat.le_floor
    push_cast
    have hcast : (⌈Real.logb 2 (toleranceWord M n δ)⁻¹⌉₊ : ℝ) ≤ (j : ℝ) + 1 := by
      exact_mod_cast hceil
    linarith [hd.1]
  · apply Nat.floor_le_of_le
    push_cast
    linarith [hd.2]

/-- A sharp bound on each successful logarithm word, with one extra doubling beyond
the dyadic exponent of the target. -/
theorem exists_logValue_eq_some_and_le {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : 0 ≤ u)
    {k fuel : ℕ} {x : ℝ} (hx : x ≤ 2 ^ k) (hf : k + 1 ≤ fuel)
    (hprec : ((k : ℝ) + 10) * u ≤ 1 / 16) :
    ∃ v, logValue M fuel x = some v ∧ 1 ≤ v ∧ v ≤ (k : ℝ) + 4 := by
  classical
  have hku : 0 ≤ (k : ℝ) * u := by positivity
  have hreach : x ≤ doubled M (k + 1) := (hx.trans
    (sharp_fuel hu k (by nlinarith))).trans (doubled_bounds hM hu (by nlinarith) _).1
  have h : ∃ j ≤ fuel, x ≤ doubled M j := ⟨_, hf, hreach⟩
  let j := Nat.find h
  have hj : j ≤ k + 1 := Nat.find_min' h ⟨hf, hreach⟩
  have hcast : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj
  have hsmall : ((j : ℝ) + 2) * u ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) + 2 ≤ k + 10) hu).trans (by linarith)
  exact ⟨_, dif_pos h, by linarith [logBudget_margin hM hu j hsmall, Nat.cast_nonneg j (α := ℝ)],
    by linarith [logBudget_upper hM hu j hsmall]⟩

/-- A coarse power-of-two upper bound on a nonnegative intermediate schedule value. -/
def Below (k : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ (2 : ℝ) ^ k

/-- Multiplication combines dyadic exponents with one additional bit of headroom. -/
theorem below_mul {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : u ≤ 1 / 4)
    {x y : ℝ} {i j : ℕ} (hx : Below i x) (hy : Below j y) :
    Below (i + j + 1) (M.mul x y) := by
  have h := relative_interval (hM.mul x y) (mul_nonneg hx.1 hy.1) hu
  refine ⟨le_trans (div_nonneg (mul_nonneg hx.1 hy.1) (by norm_num)) h.1, ?_⟩
  calc
    M.mul x y ≤ 2 * (x * y) := h.2
    _ ≤ 2 * (2 ^ i * 2 ^ j) := mul_le_mul_of_nonneg_left
      (mul_le_mul hx.2 hy.2 hy.1 (by positivity)) (by norm_num)
    _ = (2 : ℝ) ^ (i + j + 1) := by rw [pow_succ, pow_add]; ring

/-- Division by a positive request bounded below by a reciprocal power of two. -/
theorem below_div {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : u ≤ 1 / 4)
    {x p : ℝ} {i b : ℕ} (hx : Below i x) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) :
    Below (i + b + 1) (M.div x p) := by
  have hp0 := lt_of_lt_of_le (by positivity) hp
  have h := relative_interval (hM.div x p hp0.ne') (div_nonneg hx.1 hp0.le) hu
  refine ⟨le_trans (div_nonneg (div_nonneg hx.1 hp0.le) (by norm_num)) h.1, ?_⟩
  have hpinv : p⁻¹ ≤ (2 : ℝ) ^ b := by
    simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < ((2 : ℝ) ^ b)⁻¹) hp
  calc
    M.div x p ≤ 2 * (x / p) := h.2
    _ ≤ 2 * (2 ^ i * 2 ^ b) := by
      rw [div_eq_mul_inv]
      gcongr
      exact hx.2
    _ = (2 : ℝ) ^ (i + b + 1) := by rw [pow_succ, pow_add]; ring

/-- The rounded order fits in a dyadic envelope depending only on the exact order. -/
theorem below_n {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M) (hu : u ≤ 1 / 4)
    (n : ℕ) : Below (n + 1) (M.lit n) := by
  have h := lit_interval hM hu n (by positivity)
  push_cast at h
  have hn : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self
  exact ⟨le_trans (by positivity) h.1, by rw [pow_succ]; linarith [h.2]⟩

/-- The second logarithm, used in the sign threshold, fits the same shared fuel.
Its target is at most $2^{2n+b+14}$ for all nonnegative stored depths. -/
theorem threshold_log_capacity {M : Machine ℝ} {u l p : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) {n a b : ℕ} (hl : 0 ≤ l) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p)
    (hprec : (2 * (n : ℝ) + b + 24) * u ≤ 1 / 16) :
    let N := M.lit n
    let m := min N (M.add l (M.lit 1))
    let x := M.div (M.mul (M.lit 96) (M.mul N m)) p
    ∃ v, logValue M (32 * (n + a + b + 16)) x = some v ∧ 1 ≤ v ∧
      v ≤ 2 * (n : ℝ) + b + 18 := by
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  have hbu : 0 ≤ (b : ℝ) * u := by positivity
  have hu4 : u ≤ 1 / 4 := by nlinarith
  have hn := below_n hM hu4 n
  have h1 := lit_interval hM hu4 1 (by norm_num)
  have h96 := lit_interval hM hu4 96 (by norm_num)
  norm_num at h1 h96
  have hm0 := (relative_interval (hM.add l (M.lit 1))
    (show 0 ≤ l + M.lit 1 by linarith [h1.1]) hu4).1
  have hm : Below (n + 1) (min (M.lit n) (M.add l (M.lit 1))) :=
    ⟨le_min hn.1 (le_trans (by simp only [id_eq]; linarith [h1.1]) hm0),
      (min_le_left _ _).trans hn.2⟩
  have hC : Below 8 (M.lit 96) := ⟨by linarith [h96.1], by norm_num; linarith [h96.2]⟩
  have hx := (below_div hM hu4 (below_mul hM hu4 hC (below_mul hM hu4 hn hm)) hp).2
  have hx' := hx.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show 8 + (n + 1 + (n + 1) + 1) + 1 + b + 1 ≤ 2 * n + b + 14 by omega))
  obtain ⟨v, hv, hlo, hhi⟩ := exists_logValue_eq_some_and_le hM hu hx'
    (show 2 * n + b + 14 + 1 ≤ 32 * (n + a + b + 16) by omega) (by push_cast; linarith)
  exact ⟨v, hv, hlo, by push_cast at hhi; linarith⟩

/-- The logarithm of the shift probability term fits once the depth guard succeeds. -/
theorem shift_log_capacity {M : Machine ℝ} {u l p : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) {n a b : ℕ} (hl : 0 ≤ l) (hd : l ≤ (n : ℝ) + a + 33)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hprec : (3 * (n : ℝ) + 2 * a + b + 35) * u ≤ 1 / 16) :
    let t := M.mul (M.mul (M.lit 12) (M.lit n)) l
    let x := M.div (M.mul t (M.add l (M.lit 1))) p
    ∃ v, logValue M (32 * (n + a + b + 16)) x = some v ∧ 1 ≤ v ∧
      v ≤ 3 * (n : ℝ) + 2 * a + b + 29 := by
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  have hau : 0 ≤ (a : ℝ) * u := by positivity
  have hbu : 0 ≤ (b : ℝ) * u := by positivity
  have hu4 : u ≤ 1 / 4 := by nlinarith
  have h1 := lit_interval hM hu4 1 (by norm_num)
  have h12 := lit_interval hM hu4 12 (by norm_num)
  norm_num at h1 h12
  have hbase : ((n + a : ℕ) : ℝ) + 1 ≤ 2 ^ (n + a) := by exact_mod_cast (n + a).lt_two_pow_self
  push_cast at hbase
  have hL : Below (n + a + 6) l := by
    refine ⟨hl, ?_⟩
    rw [pow_add]
    norm_num
    linarith
  have hadd := relative_interval (hM.add l (M.lit 1)) (show 0 ≤ l + M.lit 1 by linarith) hu4
  simp only [id_eq] at hadd
  have hL1 : Below (n + a + 8) (M.add l (M.lit 1)) := by
    refine ⟨by linarith [hadd.1], ?_⟩
    rw [pow_add]
    norm_num
    linarith [hadd.2]
  have hC : Below 5 (M.lit 12) := ⟨by linarith [h12.1], by norm_num; linarith [h12.2]⟩
  have hx := (below_div hM hu4 (below_mul hM hu4
    (below_mul hM hu4 (below_mul hM hu4 hC (below_n hM hu4 n)) hL) hL1) hp).2
  have hx' := hx.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show 5 + (n + 1) + 1 + (n + a + 6) + 1 + (n + a + 8) + 1 + b + 1 ≤
      3 * n + 2 * a + b + 25 by omega))
  obtain ⟨v, hv, hlo, hhi⟩ := exists_logValue_eq_some_and_le hM hu hx'
    (show 3 * n + 2 * a + b + 25 + 1 ≤ 32 * (n + a + b + 16) by omega) (by push_cast; linarith)
  exact ⟨v, hv, hlo, by push_cast at hhi; linarith⟩

end NLAlib.SpectralBisection.RelativeAutomatic
