/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.StoredProducts
public import NLAlib.Matrix.FinitePrecision.EntrywiseRounding

/-!
# Completing a rounded Gram product

Copy the strict upper triangle, conjugate it into the lower triangle, and store
a real diagonal. Only the computed upper triangle contributes to the error.
-/

@[expose] public section

namespace NLAlib

open scoped Matrix ComplexConjugate

/-- Complete a computed upper triangle, discarding the imaginary diagonal. -/
def completeGramUpper {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i < j then X i j else if j < i then conj (X j i) else (X i i).re

/-- The completion is exactly Hermitian even for independently rounded entries. -/
theorem isHermitian_completeGramUpper {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (completeGramUpper X).IsHermitian := by
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [completeGramUpper, Matrix.conjTranspose_apply, h, h.asymm]
  · simp [completeGramUpper, Matrix.conjTranspose_apply]
  · simp [completeGramUpper, Matrix.conjTranspose_apply, h, h.asymm]

/-- The stored shift used by Newton–Schulz already discards the unused triangle and
diagonal imaginary part. Completing its input explicitly gives the same output words. -/
theorem FloatMachine.hermShift_completeUpper {F Su Sg : Type*} (M : FloatMachine F Su Sg)
    {n : ℕ} (X : Matrix (Fin n) (Fin n) (F × F)) (c : F) :
    M.hermShift (M.hermFrom (fun i j => X i j) (fun i => (X i i).1)) c = M.hermShift X c := by
  apply Matrix.ext
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, h]
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom]
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, h, h.asymm]

/-- For a Hermitian target, each retained error occurs at most twice in the sum of squares. -/
theorem frobNorm_completeGramUpper_sub_le {n : ℕ} (X H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) :
    frobNorm (completeGramUpper X - H) ≤ Real.sqrt 2 * frobNorm (X - H) := by
  let E := X - H
  have entries (i j : Fin n) : ‖(completeGramUpper X - H) i j‖ ^ 2 ≤
      ‖E i j‖ ^ 2 + ‖E j i‖ ^ 2 := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [completeGramUpper, E, h]
    · have hii : conj (H i i) = H i i := hH.apply i i
      have him : (H i i).im = 0 := by
        have := congrArg Complex.im hii
        simp only [Complex.conj_im] at this
        linarith
      have hre : ((H i i).re : ℂ) = H i i := Complex.ext (by simp) (by simp [him])
      have hd : ((X i i).re : ℂ) - H i i = ((X i i - H i i).re : ℂ) := by
        simp only [Complex.sub_re, Complex.ofReal_sub, hre]
      have hr := Complex.abs_re_le_norm (X i i - H i i)
      simp only [completeGramUpper, Matrix.sub_apply, Matrix.of_apply, lt_irrefl, if_false, hd,
        Complex.norm_real, Real.norm_eq_abs, E]
      nlinarith [sq_le_sq' (by linarith [abs_nonneg (X i i - H i i).re]) hr]
    · have hh : conj (H j i) = H i j := hH.apply i j
      have he : conj (X j i) - H i j = conj (E j i) := by simp [E, hh]
      simp [completeGramUpper, h, h.asymm, he]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => entries i j
  simp only [Finset.sum_add_distrib] at sum
  rw [Finset.sum_comm (f := fun i j => ‖E j i‖ ^ 2)] at sum
  rw [← frobNorm_sq_eq_sum, ← frobNorm_sq_eq_sum] at sum
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg E),
    show (Real.sqrt 2 * frobNorm E)^2 = 2 * frobNorm E ^ 2 by rw [mul_pow, hs]]

/-- The completed rounded Gram product has a normwise forward error bound. -/
theorem Ops.StdModel.specNorm_completeGramUpper_matMulWord_sub_le {M : Machine ℝ} {u : ℝ}
    (hM : Ops.StdModel u id M) {n p : ℕ} (hu : 32 * ((p : ℝ) + 1) * u ≤ 1)
    (X : Matrix (Fin n) (Fin p) ℂ) :
    specNorm (completeGramUpper (matMulWord M X Xᴴ) - X * Xᴴ) ≤
      Real.sqrt 2 * (8 * (p + 1) * u * (frobNorm X * frobNorm Xᴴ)) := by
  have hu0 : 0 ≤ u := (abs_nonneg _).trans (by simpa using hM.lit 1)
  have hu8 : u ≤ 1 / 8 := by nlinarith [mul_nonneg (Nat.cast_nonneg p (α := ℝ)) hu0]
  refine (specNorm_le_frobNorm _).trans
    ((frobNorm_completeGramUpper_sub_le _ _ (Matrix.isHermitian_mul_conjTranspose_self X)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
  exact (hM.frobNorm_matMulWord_sub_le_growth hu0 hu8 X Xᴴ).trans
    (mul_le_mul_of_nonneg_right (matMul_growth_le hu0 hu) (by positivity))

end NLAlib
