/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Relative
public import NLAlib.Matrix.FinitePrecision.ScalarWordFormat

/-!
# Exponent prescaling of a stored Hermitian matrix

Scaling rounds the magnitude first and restores the sign exactly. For a nonzero matrix,
the exponent of the largest real or imaginary component brings that component into
the interval from one to two and bounds all other components by two in magnitude.

## Main results

* `NLAlib.SpectralBisection.prescaled_frobNorm_bounds` bounds the Frobenius norm
  of the rounded matrix on which the driver performs its sum of squares.
* `NLAlib.SpectralBisection.prescaled_isHermitian` proves exact conjugate symmetry.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops.ScalarArithmetic
open scoped Matrix

/-- Decoded value of rounding a magnitude and restoring the sign. Arithmetic rejection
on a target outside the finite format range remains an execution precondition. -/
noncomputable def signedNearest {K : Type} (F : WordFormat K) (x : ℝ) : ℝ :=
  if x < 0 then - F.decode (F.nearest |x|) else F.decode (F.nearest |x|)

private theorem nearest_between {K : Type} (F : WordFormat K) {x lo hi : ℝ}
    (hl : lo ∈ Set.range F.decode) (hh : hi ∈ Set.range F.decode)
    (hlo : lo ≤ x) (hhi : x ≤ hi) : lo ≤ F.decode (F.nearest x) ∧ F.decode (F.nearest x) ≤ hi := by
  obtain ⟨a, rfl⟩ := hl
  obtain ⟨b, rfl⟩ := hh
  have h₁ := F.nearest_le x a
  have h₂ := F.nearest_le x b
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hhi)] at h₂
  constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

private theorem nearest_zero {K : Type} (F : WordFormat K) : F.decode (F.nearest 0) = 0 := by
  have h := F.nearest_le 0 F.zero
  simpa only [F.decode_zero, sub_zero, abs_zero, abs_nonpos_iff] using h

/-- Sign restoration gives exact oddness for every nearest tie policy. -/
theorem signedNearest_odd {K : Type} (F : WordFormat K) (x : ℝ) :
    signedNearest F (-x) = -signedNearest F x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedNearest, hx, hx.not_gt]
  · simp [signedNearest, nearest_zero]
  · simp [signedNearest, hx, hx.not_gt]

/-- Entrywise scaled matrix with the real and imaginary components rounded separately. -/
noncomputable def prescaled {K : Type} (F : WordFormat K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (e : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  FrobeniusScaling.load (fun x => signedNearest F (x / (2 : ℝ) ^ e)) A

/-- Sign restoration preserves the exact Hermitian property through normalization. -/
theorem prescaled_isHermitian {K : Type} (F : WordFormat K) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (e : ℤ) :
    (prescaled F A e).IsHermitian := by
  apply load_hermitian hA
  intro x
  rw [neg_div, signedNearest_odd]

private theorem signedMagnitude_bounds {K : Type} (F : WordFormat K) {x lo hi : ℝ}
    (hlo : 0 ≤ lo) (hl : lo ∈ Set.range F.decode) (hh : hi ∈ Set.range F.decode)
    (lower : lo ≤ |x|) (upper : |x| ≤ hi) :
    lo ≤ |signedNearest F x| ∧ |signedNearest F x| ≤ hi := by
  have hb := nearest_between F hl hh lower upper
  simp only [signedNearest]
  split <;> simpa only [abs_neg, abs_of_nonneg (hlo.trans hb.1)] using hb

/-- First exponent shift puts every component in magnitude at most two, with any
component attaining the original maximum in magnitude at least one, even with
underflow of other components. Neither binary power is stored. -/
theorem prescaled_component_bounds {K : Type} (F : WordFormat K)
    (one : 1 ∈ Set.range F.decode) (two : 2 ∈ Set.range F.decode)
    {x m : ℝ} (hm : 0 < m) (hx : |x| ≤ m) :
    let y := signedNearest F (x / (2 : ℝ) ^ Int.log 2 m)
    |y| ≤ 2 ∧ (|x| = m → 1 ≤ |y|) := by
  dsimp only
  let t := (2 : ℝ) ^ Int.log 2 m
  have ht : 0 < t := zpow_pos two_pos _
  have low : t ≤ m := by exact_mod_cast Int.zpow_log_le_self one_lt_two hm
  have high : m < t * 2 := by
    have h : m < (2 : ℝ) ^ (Int.log 2 m + 1) := by
      exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two m
    rwa [zpow_add_one₀ two_ne_zero] at h
  have hn : |x / t| ≤ 2 := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  refine ⟨(signedMagnitude_bounds F le_rfl ⟨F.zero, F.decode_zero⟩ two (abs_nonneg _) hn).2, ?_⟩
  intro heq
  apply (signedMagnitude_bounds F zero_le_one one two ?_ hn).1
  rw [abs_div, abs_of_pos ht, heq, le_div_iff₀ ht, one_mul]
  exact low

/-- The rounded matrix in the first norm pass has norm at least one and at most $4n$.
The bound depends on the matrix order and holds at every supported input magnitude. -/
theorem prescaled_frobNorm_bounds {K : Type} (F : WordFormat K)
    (one : 1 ∈ Set.range F.decode) (two : 2 ∈ Set.range F.decode) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {m : ℝ} (hm : 0 < m)
    (hmax : ∀ i j, |(A i j).re| ≤ m ∧ |(A i j).im| ≤ m)
    (attains : ∃ i j, |(A i j).re| = m ∨ |(A i j).im| = m) :
    let C := prescaled F A (Int.log 2 m)
    1 ≤ frobNorm C ∧ frobNorm C ≤ 4 * n := by
  let C := prescaled F A (Int.log 2 m)
  have hr i j := prescaled_component_bounds F one two hm (hmax i j).1
  have hi i j := prescaled_component_bounds F one two hm (hmax i j).2
  change 1 ≤ frobNorm C ∧ frobNorm C ≤ 4 * n
  constructor
  · obtain ⟨i, j, hj⟩ := attains
    apply le_trans _ (norm_apply_le_frobNorm C i j)
    rcases hj with hj | hj
    · exact ((hr i j).2 hj).trans (Complex.abs_re_le_norm (C i j))
    · exact ((hi i j).2 hj).trans (Complex.abs_im_le_norm (C i j))
  · have bound (i j) : ‖C i j‖ ≤ 4 := calc
      _ ≤ |(C i j).re| + |(C i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 + 2 := add_le_add (hr i j).1 (hi i j).1
      _ = 4 := by norm_num
    apply (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp
    rw [frobNorm_sq_eq_sum]
    calc ∑ i, ∑ j, ‖C i j‖ ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, (4 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (bound i j) 2
      _ = (4 * (n : ℝ)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Signed magnitude rounding on a bounded binary layout has the usual mixed error
even at subnormal targets and independently of midpoint ties. -/
theorem signedNearest_binary_error (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    {x : ℝ} (hx : |x| ≤ fmt.maxFinite) :
    |signedNearest (Ops.BinaryFinite.wordFormat fmt he) x - x| ≤
      (2 : ℝ)⁻¹ ^ fmt.mantissaBits * |x| + (2 : ℝ) ^ fmt.minExponent / 2 := by
  let F := Ops.BinaryFinite.wordFormat fmt he
  have h := Ops.BinaryFinite.nearest_error fmt he (x := |x|) (by rwa [abs_abs])
  change |(|x|) - F.decode (F.nearest |x|)| ≤ _ at h
  rw [abs_abs] at h
  change |signedNearest F x - x| ≤ _
  by_cases hn : x < 0
  · rw [signedNearest, if_pos hn]
    have hEq : -F.decode (F.nearest |x|) - x = |x| - F.decode (F.nearest |x|) := by
      rw [abs_of_neg hn]
      ring
    rwa [hEq]
  · rw [signedNearest, if_neg hn, abs_sub_comm]
    simpa only [abs_of_nonneg (le_of_not_gt hn)] using h

/-- A uniform absolute error per real component gives a Frobenius error for the full
shifted complex matrix. The component bound permits tiny inputs to round to zero. -/
theorem prescaled_error_le {K : Type} (F : WordFormat K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (e : ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ i j, let x := (A i j).re / (2 : ℝ) ^ e; |signedNearest F x - x| ≤ c)
    (hi : ∀ i j, let x := (A i j).im / (2 : ℝ) ^ e; |signedNearest F x - x| ≤ c) :
    frobNorm (prescaled F A e - FrobeniusScaling.normalized ((2 : ℝ) ^ e) A) ≤ 2 * n * c := by
  let D := prescaled F A e - FrobeniusScaling.normalized ((2 : ℝ) ^ e) A
  have hd (i j) : ‖D i j‖ ≤ 2 * c := by
    have H := Complex.norm_le_abs_re_add_abs_im (D i j)
    have h₁ := hr i j
    have h₂ := hi i j
    change |signedNearest F _ - (A i j).re / (2 : ℝ) ^ e| ≤ _ at h₁
    change |signedNearest F _ - (A i j).im / (2 : ℝ) ^ e| ≤ _ at h₂
    have eqr : (D i j).re = signedNearest F ((A i j).re / (2 : ℝ) ^ e) -
        (A i j).re / (2 : ℝ) ^ e := by
      dsimp only [D, FrobeniusScaling.normalized, Matrix.sub_apply, Matrix.smul_apply]
      rw [← Complex.ofReal_inv, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, div_eq_inv_mul]
      simp [prescaled, FrobeniusScaling.load, div_eq_inv_mul]
    have eqi : (D i j).im = signedNearest F ((A i j).im / (2 : ℝ) ^ e) -
        (A i j).im / (2 : ℝ) ^ e := by
      dsimp only [D, FrobeniusScaling.normalized, Matrix.sub_apply, Matrix.smul_apply]
      rw [← Complex.ofReal_inv, Complex.sub_im, smul_eq_mul, Complex.im_ofReal_mul, div_eq_inv_mul]
      simp [prescaled, FrobeniusScaling.load, div_eq_inv_mul]
    rw [eqr, eqi] at H
    linarith
  change frobNorm D ≤ _
  apply (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp
  rw [frobNorm_sq_eq_sum]
  calc ∑ i, ∑ j, ‖D i j‖ ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * c) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hd i j) 2
    _ = (2 * (n : ℝ) * c) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The second binary shift puts the rounded inner matrix in the unit ball. Its
combined scale costs at most six times the Frobenius-to-spectral norm dimension factor.
The first rounding error is in first-shift units, and the second in final-shift units. -/
theorem prescaled_radius_bounds {n : ℕ} (A C B : Matrix (Fin n) (Fin n) ℂ)
    {e : ℤ} {z : ℝ} (hC : 1 ≤ frobNorm C)
    (normLow : 3 / 4 * frobNorm C ≤ z) (normHigh : z ≤ 5 / 4 * frobNorm C)
    (first : frobNorm (C - FrobeniusScaling.normalized ((2 : ℝ) ^ e) A) ≤ 1 / 8)
    (second : specNorm (B - FrobeniusScaling.normalized ((2 : ℝ) ^ (e + (Int.log 2 z + 2))) A)
      ≤ 1 / 4) :
    specNorm B ≤ 1 ∧ (2 : ℝ) ^ (e + (Int.log 2 z + 2)) ≤ 6 * √(n : ℝ) * specNorm A := by
  let s := (2 : ℝ) ^ e
  let t := (2 : ℝ) ^ (Int.log 2 z + 2)
  let X := FrobeniusScaling.normalized s A
  have hs : 0 < s := zpow_pos two_pos _
  have ht : 0 < t := zpow_pos two_pos _
  have hz : 0 < z := by linarith
  have high : t ≤ 4 * z := by
    have h : (2 : ℝ) ^ Int.log 2 z ≤ z := by exact_mod_cast Int.zpow_log_le_self one_lt_two hz
    dsimp [t]
    rw [zpow_add₀ two_ne_zero]
    norm_num
    linarith
  have low : 2 * z < t := by
    have h : z < (2 : ℝ) ^ (Int.log 2 z + 1) := by
      exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two z
    rw [zpow_add_one₀ two_ne_zero] at h
    dsimp [t]
    rw [zpow_add₀ two_ne_zero]
    norm_num
    linarith
  have near : frobNorm X ≤ frobNorm C + 1 / 8 := by
    have h := frobNorm_sub_le C (C - X)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl first)
  have cNear : frobNorm C ≤ frobNorm X + 1 / 8 := by
    have h := frobNorm_add_le (C - X) X
    rw [sub_add_cancel] at h
    linarith
  have hnorm : specNorm (FrobeniusScaling.normalized (s * t) A) = specNorm X / t := by
    simp only [X, FrobeniusScaling.normalized, specNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (mul_pos hs ht)]
    ring
  have hX : frobNorm X = frobNorm A / s := by
    simp only [X, FrobeniusScaling.normalized, frobNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs, div_eq_inv_mul]
  rw [zpow_add₀ two_ne_zero] at second ⊢
  change specNorm (B - FrobeniusScaling.normalized (s * t) A) ≤ 1 / 4 at second
  change specNorm B ≤ 1 ∧ s * t ≤ _
  constructor
  · have h := specNorm_add_le (B - FrobeniusScaling.normalized (s * t) A)
        (FrobeniusScaling.normalized (s * t) A)
    rw [sub_add_cancel, hnorm] at h
    have hxt : specNorm X / t ≤ 3 / 4 := (div_le_iff₀ ht).2 (by
      linarith [specNorm_le_frobNorm X])
    linarith
  · have htc : t ≤ 6 * frobNorm X := by linarith
    rw [hX] at htc
    have hst := mul_le_mul_of_nonneg_left htc hs.le
    have halg : s * (6 * (frobNorm A / s)) = 6 * frobNorm A := by field_simp
    rw [halg] at hst
    have hdim := frobNorm_le_sqrt_card_mul_specNorm A
    rw [Fintype.card_fin] at hdim
    exact hst.trans (by linarith)

/-- For either normalization shift, a divisor at least the first power of two
puts all exact component targets inside the format and gives an explicit matrix error. -/
theorem prescaled_binary_error (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    (room : 2 ≤ fmt.maxFinite) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {m : ℝ}
    (hmax : ∀ i j, |(A i j).re| ≤ m ∧ |(A i j).im| ≤ m)
    (e : ℤ) (shift : (2 : ℝ) ^ Int.log 2 m ≤ 2 ^ e) :
    frobNorm (prescaled (Ops.BinaryFinite.wordFormat fmt he) A e -
      FrobeniusScaling.normalized ((2 : ℝ) ^ e) A) ≤
      2 * n * (2 * (2 : ℝ)⁻¹ ^ fmt.mantissaBits + (2 : ℝ) ^ fmt.minExponent / 2) := by
  have hlt : m < (2 : ℝ) ^ (Int.log 2 m + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two m
  rw [zpow_add_one₀ two_ne_zero] at hlt
  have err (x : ℝ) (hx : |x| ≤ m) :
      |signedNearest (Ops.BinaryFinite.wordFormat fmt he) (x / (2 : ℝ) ^ e) -
        x / (2 : ℝ) ^ e| ≤ 2 * (2 : ℝ)⁻¹ ^ fmt.mantissaBits + (2 : ℝ) ^ fmt.minExponent / 2 := by
    have h : |x / (2 : ℝ) ^ e| ≤ 2 := by
      rw [abs_div, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) e),
        div_le_iff₀ (zpow_pos two_pos _)]
      linarith
    refine (signedNearest_binary_error fmt he (h.trans room)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ fmt.mantissaBits)]
  exact prescaled_error_le _ A e (by positivity) (fun i j => err _ (hmax i j).1)
    (fun i j => err _ (hmax i j).2)

/-- The checked Shah norm pass selects a unit-radius inner problem under input-only
component precision and format range bounds. The returned second shift's Frobenius
perturbation also bounds the reconstruction error in normalized units. -/
theorem prescaled_binary_radius (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    (room : 2 ≤ fmt.maxFinite) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {m : ℝ}
    (hmax : ∀ i j, |(A i j).re| ≤ m ∧ |(A i j).im| ≤ m)
    (small : 2 * n * (2 * (2 : ℝ)⁻¹ ^ fmt.mantissaBits + (2 : ℝ) ^ fmt.minExponent / 2)
      ≤ 1 / 8)
    {z : ℝ} (norms : let C := prescaled (Ops.BinaryFinite.wordFormat fmt he) A (Int.log 2 m)
      1 ≤ frobNorm C ∧ 3 / 4 * frobNorm C ≤ z ∧ z ≤ 5 / 4 * frobNorm C) :
    let e := Int.log 2 m + (Int.log 2 z + 2)
    let B := prescaled (Ops.BinaryFinite.wordFormat fmt he) A e
    specNorm B ≤ 1 ∧ (2 : ℝ) ^ e ≤ 6 * √(n : ℝ) * specNorm A ∧
      specNorm (B - FrobeniusScaling.normalized ((2 : ℝ) ^ e) A) ≤
        2 * n * (2 * (2 : ℝ)⁻¹ ^ fmt.mantissaBits + (2 : ℝ) ^ fmt.minExponent / 2) := by
  obtain ⟨hc, hl, hh⟩ := norms
  have hz : 3 / 4 ≤ z := by linarith
  have ht : z < (2 : ℝ) ^ (Int.log 2 z + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two z
  have one : 1 ≤ (2 : ℝ) ^ (Int.log 2 z + 2) := by
    rw [show Int.log 2 z + 2 = (Int.log 2 z + 1) + 1 by ring, zpow_add_one₀ two_ne_zero]
    linarith
  have shift : (2 : ℝ) ^ Int.log 2 m ≤ 2 ^ (Int.log 2 m + (Int.log 2 z + 2)) := by
    rw [zpow_add₀ two_ne_zero]
    exact le_mul_of_one_le_right (zpow_pos two_pos _).le one
  have fir := prescaled_binary_error fmt he room A hmax _ le_rfl
  have sec := (specNorm_le_frobNorm _).trans (prescaled_binary_error fmt he room A hmax _ shift)
  have hr := prescaled_radius_bounds A _ _ hc hl hh (fir.trans small)
    (sec.trans (small.trans (by norm_num)))
  exact ⟨hr.1, hr.2, sec⟩

end NLAlib.SpectralBisection
