/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPrescaling
public import NLAlib.Ops.Profiles.ScalarArithmetic
public import NLAlib.Matrix.FinitePrecision.SpectralBisection.Assembly

/-!
# Normalization and output rescaling on stored binary words

A power-of-two scale can leave the finite exponent range. When the division and
multiplication targets are represented, these operations are exact. Otherwise the normalized
matrix and output eigenvalues incur separate perturbations.

## Main results

* `NLAlib.SpectralBisection.binaryRescale_approx` propagates both perturbations.
* `NLAlib.SpectralBisection.binaryRescale_exact` specializes to represented targets.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops.ScalarArithmetic
open scoped Matrix MatrixOrder

/-- Transfer the actual normalized solver's output to physical units. The bound accounts
for the normalization of the matrix, the inner residual, and the final rounding of each
eigenvalue. The basis is untouched by the outer program. -/
theorem binaryRescale_approx {n : ℕ} {A B Q : Matrix (Fin n) (Fin n) ℂ}
    {v w : Fin n → ℝ} {α η κ inputError outputError : ℝ}
    (ha : 0 ≤ α) (h : IsApproxDiagonalization B Q v η κ)
    (hin : specNorm (A - (α : ℂ) • B) ≤ inputError) (he : 0 ≤ outputError)
    (hout : ∀ i, |α * v i - w i| ≤ outputError) :
    IsApproxDiagonalization A Q w
      (inputError + α * η + specNorm Q ^ 2 * outputError) κ := by
  let V := Matrix.diagonal (fun i => (v i : ℂ))
  let W := Matrix.diagonal (fun i => (w i : ℂ))
  let E := Matrix.diagonal (fun i => ((α * v i - w i : ℝ) : ℂ))
  have hD : E = (α : ℂ) • V - W := by
    ext i j : 1
    by_cases hij : i = j <;> simp [E, V, W, Matrix.smul_apply, hij]
  have hE : specNorm E ≤ outputError := specNorm_diagonal_le he (fun i => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hout i)
  have hQ : specNorm (Q * E * Qᴴ) ≤ specNorm Q ^ 2 * outputError := calc
    _ ≤ specNorm (Q * E) * specNorm Qᴴ := specNorm_mul_le _ _
    _ ≤ (specNorm Q * outputError) * specNorm Q := by
      rw [specNorm_conjTranspose]
      gcongr
      exact (specNorm_mul_le _ _).trans (by gcongr)
    _ = _ := by ring
  have hscaled : specNorm ((α : ℂ) • (B - Q * V * Qᴴ)) ≤ α * η := by
    rw [specNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left h.specNorm_sub_le ha
  refine ⟨?_, h.smul_one_le, h.le_smul_one⟩
  change specNorm (A - Q * W * Qᴴ) ≤ _
  have decomp : A - Q * W * Qᴴ =
      (A - (α : ℂ) • B) + (α : ℂ) • (B - Q * V * Qᴴ) + Q * E * Qᴴ := by
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  rw [decomp]
  exact (specNorm_add_le _ _).trans (add_le_add
    ((specNorm_add_le _ _).trans (add_le_add hin hscaled)) hQ)

/-- If the exact target is represented, magnitude rounding and sign restoration return
that value, for every nearest tie policy. -/
theorem signedNearest_of_represented {K : Type} (F : WordFormat K) {x : ℝ}
    (hx : x ∈ Set.range F.decode) : signedNearest F x = x := by
  obtain ⟨w, rfl⟩ := hx
  by_cases hw : F.decode w < 0
  · have hn := F.nearest_le (-(F.decode w)) (F.neg w)
    rw [F.decode_neg, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at hn
    simp [signedNearest, hw, abs_of_neg hw, hn]
  · have hn := F.nearest_le (F.decode w) w
    rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at hn
    simp [signedNearest, hw, abs_of_nonneg (le_of_not_gt hw), hn]

/-- On representable shifted components, the matrix sent to the inner program equals
the original stored matrix in normalized units. -/
theorem binaryNormalized_eq {K : Type} (F : WordFormat K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (e : ℤ)
    (hr : ∀ i j, (A i j).re / (2 : ℝ) ^ e ∈ Set.range F.decode)
    (hi : ∀ i j, (A i j).im / (2 : ℝ) ^ e ∈ Set.range F.decode) :
    prescaled F A e = FrobeniusScaling.normalized ((2 : ℝ) ^ e) A := by
  unfold FrobeniusScaling.normalized
  rw [← Complex.ofReal_inv]
  ext i j : 1
  apply Complex.ext
  · change signedNearest F _ = ((↑((2 : ℝ) ^ e)⁻¹ : ℂ) * A i j).re
    rw [Complex.re_ofReal_mul, signedNearest_of_represented F (hr i j), div_eq_inv_mul]
  · change signedNearest F _ = ((↑((2 : ℝ) ^ e)⁻¹ : ℂ) * A i j).im
    rw [Complex.im_ofReal_mul, signedNearest_of_represented F (hi i j), div_eq_inv_mul]

/-- When each output rescaling is exact, a residual bound in normalized units is
multiplied by the scale. -/
theorem binaryRescale_exact {K : Type} (F : WordFormat K) {n : ℕ}
    {A Q : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℝ} {α η κ : ℝ} (ha : 0 < α)
    (h : IsApproxDiagonalization (FrobeniusScaling.normalized α A) Q v η κ)
    (hrep : ∀ i, α * v i ∈ Set.range F.decode) :
    IsApproxDiagonalization A Q (fun i => signedNearest F (α * v i)) (α * η) κ := by
  have hin : specNorm (A - (α : ℂ) • FrobeniusScaling.normalized α A) ≤ 0 := by
    simp [FrobeniusScaling.scaled_normalized ha]
  have hout : ∀ i, |α * v i - signedNearest F (α * v i)| ≤ 0 := by
    intro i
    rw [signedNearest_of_represented F (hrep i), sub_self, abs_zero]
  simpa only [zero_add, mul_zero, add_zero] using
    binaryRescale_approx ha.le h hin le_rfl hout

/-- In a unit-radius good solve with residual at most one and basis distortion at
most one quarter, every returned eigenvalue has magnitude at most four. -/
theorem binary_inner_value_bound {n : ℕ} {B Q : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℝ} {η κ : ℝ} (h : IsApproxDiagonalization B Q v η κ)
    (radius : specNorm B ≤ 1) (residual : η ≤ 1) (distortion : κ ≤ 1 / 4) (i : Fin n) :
    |v i| ≤ 4 := by
  let V := Q * Matrix.diagonal (fun j => (v j : ℂ)) * Qᴴ
  have hx := abs_le_specNorm_mul_diagonal_mul_div (d := v) (by linarith : κ < 1) h.smul_one_le i
  change |v i| ≤ specNorm V / (1 - κ) ^ 2 at hx
  have hV : specNorm V ≤ 2 := by
    have ht := (abs_le.mp (abs_specNorm_sub_specNorm_le B V)).1
    have hr : specNorm (B - V) ≤ η := h.specNorm_sub_le
    linarith
  have ht : (3 / 4 : ℝ) ^ 2 ≤ (1 - κ) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num) _ 2
    linarith
  exact hx.trans ((div_le_iff₀ (sq_pos_of_pos (by linarith))).2 (by linarith))

/-- A finite binary layout returns relative accuracy in the original matrix units.
The format's maximum must cover the output scale; its subnormal floor is charged in
original units. The arithmetic budget otherwise depends only on normalized errors. -/
theorem binaryRescale_relative (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    {n : ℕ} {A B Q : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℝ}
    {α η κ ε δ : ℝ} (ha : 0 < α) (h : IsApproxDiagonalization B Q v η κ)
    (radius : specNorm B ≤ 1) (residual : η ≤ 1) (kpos : 0 ≤ κ) (distortion : κ ≤ 1 / 4)
    (input : specNorm (B - FrobeniusScaling.normalized α A) ≤ ε)
    (scale : α ≤ 6 * √(n : ℝ) * specNorm A) (range : 4 * α ≤ fmt.maxFinite)
    (budget : let u := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
      let floor := (2 : ℝ) ^ fmt.minExponent / 2
      (6 * √(n : ℝ) * specNorm A) * (ε + η + 8 * u) + 2 * floor ≤ δ * specNorm A) :
    IsApproxDiagonalization A Q (fun i => signedNearest (Ops.BinaryFinite.wordFormat fmt he)
      (α * v i)) (δ * specNorm A) κ := by
  let u := (2 : ℝ)⁻¹ ^ fmt.mantissaBits
  let floor := (2 : ℝ) ^ fmt.minExponent / 2
  have hu : 0 ≤ u := by positivity
  have hf : 0 ≤ floor := by positivity
  have hε := (specNorm_nonneg _).trans input
  have hη := (specNorm_nonneg _).trans h.specNorm_sub_le
  have hQ := (specNorm_sq_le_iff_conjTranspose_mul_self_le (sq_nonneg _)).2 h.le_smul_one
  have hQ₂ : specNorm Q ^ 2 ≤ 2 := by
    have t : (1 + κ) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hv (i : Fin n) : |α * v i| ≤ 4 * α := by
    rw [abs_mul, abs_of_pos ha, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (binary_inner_value_bound h radius residual distortion i) ha.le
  have hout i : |α * v i - signedNearest (Ops.BinaryFinite.wordFormat fmt he) (α * v i)| ≤
      4 * α * u + floor := by
    rw [abs_sub_comm]
    refine (signedNearest_binary_error fmt he ((hv i).trans range)).trans ?_
    change u * |α * v i| + floor ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (hv i) hu]
  have hin : specNorm (A - (α : ℂ) • B) ≤ α * ε := by
    have t := mul_le_mul_of_nonneg_left input ha.le
    rw [← specNorm_sub_comm] at t
    rw [← FrobeniusScaling.scaled_normalized ha A, ← smul_sub, specNorm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    exact t
  have result := binaryRescale_approx ha.le h hin (show 0 ≤ 4 * α * u + floor by positivity) hout
  refine ⟨result.specNorm_sub_le.trans ?_, result.smul_one_le, result.le_smul_one⟩
  have t := mul_le_mul_of_nonneg_right hQ₂ (show 0 ≤ 4 * α * u + floor by positivity)
  change (6 * √(n : ℝ) * specNorm A) * (ε + η + 8 * u) + 2 * floor ≤ _ at budget
  have s := mul_le_mul_of_nonneg_right scale (show 0 ≤ ε + η + 8 * u by positivity)
  linarith

end NLAlib.SpectralBisection
