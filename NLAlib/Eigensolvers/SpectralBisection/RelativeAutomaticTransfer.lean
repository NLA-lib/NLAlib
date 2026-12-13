/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Eigensolvers.SpectralBisection.BinaryRescaling

/-!
# Accuracy through relative normalization and eigenvalue rescaling

The error in forming the inner matrix is measured in the original matrix units.
The final eigenvalue products use the same relative machine as the input divisions.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.transfer_relative`
  transfers the normalized solver guarantee to the original units.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops
open scoped Matrix MatrixOrder

/-- Value of one component as written by the signed division in `normalize`. -/
noncomputable def normalizedWord (M : Machine ℝ) (s x : ℝ) : ℝ :=
  if 0 < x then M.div x s else M.neg (M.div (M.neg x) s)

/-- The real and imaginary components of the matrix passed to the inner solver. -/
noncomputable def normalizedMatrix {n : ℕ} (M : Machine ℝ) (s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :=
  FrobeniusScaling.load (normalizedWord M s) A

theorem normalizedWord_odd {u : ℝ} (F : Arithmetic u) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    normalizedWord F.machine s (-x) = -normalizedWord F.machine s x := by
  have hn (v : ℝ) : F.machine.neg v = -v := F.accurate.neg v
  have hz : F.machine.div 0 s = 0 := by simpa using F.accurate.div 0 s hs.ne'
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [normalizedWord, h, not_lt_of_ge h.le, hn]
  · simp [normalizedWord, hn, hz]
  · simp [normalizedWord, h, not_lt_of_ge h.le, hn]

/-- The sign restoration in the program preserves Hermitian symmetry exactly. -/
theorem normalizedMatrix_hermitian {n : ℕ} {u s : ℝ} (F : Arithmetic u) (hs : 0 < s)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (normalizedMatrix F.machine s A).IsHermitian :=
  load_hermitian hA (normalizedWord_odd F hs)

/-- Per-component error of a signed division, expressed in the original units. -/
theorem normalizedWord_error {u s : ℝ} (F : Arithmetic u) (hs : 0 < s) (x : ℝ) :
    |x - s * normalizedWord F.machine s x| ≤ u * |x| := by
  have diverr (v : ℝ) : |v - s * F.machine.div v s| ≤ u * |v| := by
    have h := F.accurate.div v s hs.ne'
    change |F.machine.div v s - v / s| ≤ u * |v / s| at h
    have h' := mul_le_mul_of_nonneg_right h hs.le
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul, div_mul_cancel₀ v hs.ne',
      abs_div, abs_of_pos hs, mul_assoc, div_mul_cancel₀ _ hs.ne', abs_sub_comm, mul_comm _ s] at h'
    exact h'
  by_cases hx : 0 < x
  · simpa [normalizedWord, hx] using diverr x
  · have hn (v : ℝ) : F.machine.neg v = -v := F.accurate.neg v
    have e := diverr (-x)
    rw [show -x - s * F.machine.div (-x) s = -(x + s * F.machine.div (-x) s) by ring,
      abs_neg, abs_neg] at e
    simpa [normalizedWord, hx, hn] using e

/-- Frobenius error of the normalized matrix in original units, including both real components. -/
theorem normalizedMatrix_error {u s : ℝ} (F : Arithmetic u) (hs : 0 < s) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    frobNorm (A - (s : ℂ) • normalizedMatrix F.machine s A) ≤ u * frobNorm A := by
  let B := normalizedMatrix F.machine s A
  have hu := F.nonnegative
  have ent (i j : Fin n) : ‖(A - (s : ℂ) • B) i j‖ ≤ u * ‖A i j‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have er := pow_le_pow_left₀ (abs_nonneg _) (normalizedWord_error F hs (A i j).re) 2
    have ei := pow_le_pow_left₀ (abs_nonneg _) (normalizedWord_error F hs (A i j).im) 2
    simp only [sq_abs, mul_pow] at er ei
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    dsimp only [B, normalizedMatrix, FrobeniusScaling.load, Matrix.map_apply]
    nlinarith only [er, ei]
  calc
    _ ≤ frobNorm ((u : ℂ) • A) := frobNorm_le_of_norm_apply_le fun i j => by
      simpa [Matrix.smul_apply, norm_smul, abs_of_nonneg hu] using ent i j
    _ = _ := by rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]

/-- The normalized matrix lies in the unit spectral ball given the computed radius bound. -/
theorem normalizedMatrix_radius {u s : ℝ} (F : Arithmetic u) (hs : 0 < s) (hu : u ≤ 1 / 8)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hlo : 9 * frobNorm A / 8 ≤ s) :
    specNorm (normalizedMatrix F.machine s A) ≤ 1 := by
  let B := normalizedMatrix F.machine s A
  have he := (specNorm_le_frobNorm _).trans (normalizedMatrix_error F hs A)
  have hr := abs_le.mp (abs_specNorm_sub_specNorm_le A ((s : ℂ) • B))
  rw [specNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hr
  have hA := specNorm_le_frobNorm A
  change specNorm (A - (s : ℂ) • B) ≤ _ at he
  change specNorm B ≤ 1
  apply le_of_mul_le_mul_left _ hs
  nlinarith [mul_le_mul_of_nonneg_right hu (frobNorm_nonneg A), hr.1]

/-- Transfer a successful inner solve to the stored input and to the actual rounded
eigenvalue products returned by the program. The distortion of the basis is preserved. -/
theorem transfer {n : ℕ} {u s η κ : ℝ} (F : Arithmetic u) (hs : 0 < s)
    {A Q : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℝ}
    (h : IsApproxDiagonalization (normalizedMatrix F.machine s A) Q v η κ)
    (radius : specNorm (normalizedMatrix F.machine s A) ≤ 1) (residual : η ≤ 1)
    (kpos : 0 ≤ κ) (distortion : κ ≤ 1 / 4) :
    IsApproxDiagonalization A Q (fun i => F.machine.mul (v i) s)
      (u * frobNorm A + s * (η + 8 * u)) κ := by
  have hu := F.nonnegative
  have hQ : specNorm Q ^ 2 ≤ 2 := by
    have hq := (specNorm_sq_le_iff_conjTranspose_mul_self_le (sq_nonneg _)).2 h.le_smul_one
    have ht : (1 + κ) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hout (i : Fin n) : |s * v i - F.machine.mul (v i) s| ≤ 4 * s * u := by
    have e := F.accurate.mul (v i) s
    change |F.machine.mul (v i) s - v i * s| ≤ u * |v i * s| at e
    rw [abs_sub_comm, mul_comm s]
    apply e.trans
    rw [abs_mul, abs_of_pos hs]
    have hv := binary_inner_value_bound h radius residual distortion i
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hs.le) hu]
  have hin := (specNorm_le_frobNorm _).trans (normalizedMatrix_error F hs A)
  have res := binaryRescale_approx hs.le h hin (show 0 ≤ 4 * s * u by positivity) hout
  refine ⟨res.specNorm_sub_le.trans ?_, res.smul_one_le, res.le_smul_one⟩
  nlinarith [mul_le_mul_of_nonneg_right hQ (show 0 ≤ 4*s*u by positivity)]

/-- The upper half of the rounded norm estimate bounds the computed radius in terms of
the input matrix. Both scalar additions may attain their worst relative error. -/
theorem radius_upper {u z : ℝ} (F : Arithmetic u) (hu : u ≤ 1 / 4) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hz : 0 ≤ z) (high : z ≤ 2 * frobNorm A) :
    F.machine.add (F.machine.add z z) (F.machine.add z z) ≤
      13 * √(n : ℝ) * specNorm A := by
  have addBounds (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ F.machine.add x x ∧ F.machine.add x x ≤ 5 / 2 * x := by
    have h := F.accurate.add x x
    change |F.machine.add x x - (x+x)| ≤ u * |x+x| at h
    rw [abs_of_nonneg (add_nonneg hx hx)] at h
    have t := abs_le.mp h
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu) hx]
  have hz' := addBounds z hz
  have ht := addBounds _ hz'.1
  have h := frobNorm_le_sqrt_card_mul_specNorm A
  simp only [Fintype.card_fin] at h
  nlinarith only [ht.2, hz'.2, high, h, frobNorm_nonneg A]

/-- Relative physical accuracy from explicit allowances on the normalized residual and
unit roundoff. The error constants include both rounded normalizations and eigenvalues. -/
theorem transfer_relative {n : ℕ} {u z δ η κ : ℝ} (F : Arithmetic u)
    {A Q : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℝ}
    (nonzero : A ≠ 0) (hu : u ≤ 1 / 8) (hδ : 0 < δ) (small : δ ≤ 1)
    (low : frobNorm A / 2 ≤ z) (high : z ≤ 2 * frobNorm A)
    (prec : u ≤ δ / (1024 * (√(n : ℝ) + 1)))
    (inner : η ≤ δ / (20 * (√(n : ℝ) + 1)))
    (dist : κ ≤ 1 / 4) (kpos : 0 ≤ κ) (horth : κ ≤ δ / 3)
    (h : let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
      IsApproxDiagonalization (normalizedMatrix F.machine s A) Q v η κ) :
    let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
    IsApproxDiagonalization A Q (fun i => F.machine.mul (v i) s) (δ * specNorm A) (δ / 3) := by
  let s := F.machine.add (F.machine.add z z) (F.machine.add z z)
  have hf : 0 < frobNorm A := by
    have hA : 0 < specNorm A := lt_of_le_of_ne (specNorm_nonneg A)
      (Ne.symm (fun hz => nonzero (specNorm_eq_zero_iff.mp hz)))
    exact hA.trans_le (specNorm_le_frobNorm A)
  have sl : 9 * frobNorm A / 8 ≤ s := radius_lower F (by linarith) hf.le low
  have hs : 0 < s := by linarith
  have sh := radius_upper F (by linarith) A (by linarith) high
  change s ≤ 13 * √(n : ℝ) * specNorm A at sh
  have hr := normalizedMatrix_radius F hs hu A sl
  have hr' : 0 ≤ η := (specNorm_nonneg _).trans h.specNorm_sub_le
  have rt := Real.sqrt_nonneg (n : ℝ)
  have denom : 0 < √(n : ℝ) + 1 := by linarith
  have eps := (le_div_iff₀ (show 0 < 20 * (√(n : ℝ) + 1) by positivity)).mp inner
  have ub := (le_div_iff₀ (show 0 < 1024 * (√(n : ℝ) + 1) by positivity)).mp prec
  have hu0 := F.nonnegative
  have e : η ≤ 1 := by nlinarith [mul_nonneg hr' rt]
  have good := transfer F hs h hr e kpos dist
  have hf' := frobNorm_le_sqrt_card_mul_specNorm A
  simp only [Fintype.card_fin] at hf'
  apply good.mono _ kpos horth (by linarith)
  calc
    _ ≤ u * (√(n : ℝ) * specNorm A) +
          (13 * √(n : ℝ) * specNorm A) * (η + 8*u) := by gcongr
    _ = (u * √(n : ℝ) + 13 * √(n : ℝ) * (η + 8*u)) * specNorm A := by ring
    _ ≤ δ * specNorm A := by
      apply mul_le_mul_of_nonneg_right _ (specNorm_nonneg A)
      nlinarith only [eps, ub, hδ.le, hu0, hr']

end NLAlib.SpectralBisection.RelativeAutomatic
