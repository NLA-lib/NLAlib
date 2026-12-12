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

## Main results

* `NLAlib.Ops.StdModel.isMatMulErr_classical`
  bounds the ordinary product and the completed Hermitian square.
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

/-- A uniform normwise coefficient for classical products and completed Hermitian
squares of maximum dimension $d$. The growth factor allows arbitrarily long dot products. -/
noncomputable def classicalProductCoefficient (u : ℝ) (d : ℕ) : ℝ :=
  2 * d * (1 + (6 * u + 5 * u ^ 2)) ^ d * (5 + d * (6 + 5 * u))

/-- The classical product coefficient is nonnegative at any nonnegative unit roundoff. -/
theorem classicalProductCoefficient_nonneg {u : ℝ} (hu : 0 ≤ u) (d : ℕ) :
    0 ≤ classicalProductCoefficient u d := by
  unfold classicalProductCoefficient
  positivity

/-- Bounding the call dimension also bounds its classical product coefficient. -/
theorem classicalProductCoefficient_mono {u : ℝ} (hu : 0 ≤ u) :
    Monotone (classicalProductCoefficient u) := by
  intro a b hab
  unfold classicalProductCoefficient
  gcongr
  have : 0 ≤ 6 * u + 5 * u ^ 2 := by positivity
  linarith

/-- For dot products short relative to the working precision, the classical
coefficient has a quadratic dimension-only bound. -/
theorem classicalProductCoefficient_le {u : ℝ} {d : ℕ} (hu : 0 ≤ u)
    (small : 32 * ((d : ℝ) + 1) * u ≤ 1) :
    classicalProductCoefficient u d ≤ 24 * ((d : ℝ) + 1) ^ 2 := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp only [classicalProductCoefficient, mul_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, one_pow, mul_one]
    nlinarith [Nat.cast_nonneg d (α := ℝ), sq_nonneg (d : ℝ)]
  · have est := matMul_growth_le hu small
    have term : 5 * u + d * (6 * u + 5 * u ^ 2) = (5 + d * (6 + 5 * u)) * u := by ring
    rw [term, ← mul_assoc] at est
    have bound := le_of_mul_le_mul_right est hpos
    unfold classicalProductCoefficient
    calc 2 * d * (1 + (6 * u + 5 * u ^ 2)) ^ d * (5 + d * (6 + 5 * u)) ≤
        2 * d * (8 * (d + 1)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left bound (by positivity)
      _ ≤ _ := by nlinarith [Nat.cast_nonneg d (α := ℝ), sq_nonneg (d : ℝ)]

private theorem classical_product_error {M : Ops.Machine ℝ} {u : ℝ}
    (hM : Ops.StdModel u id M) (hu : 0 ≤ u) (h8 : u ≤ 1 / 8) {m p n d : ℕ}
    (hp : p ≤ d) (hn : n ≤ d) (X : Matrix (Fin m) (Fin p) ℂ) (Y : Matrix (Fin p) (Fin n) ℂ) :
    2 * frobNorm (matMulWord M X Y - X * Y) ≤
      classicalProductCoefficient u d * u * (specNorm X * specNorm Y) := by
  let g := 6 * u + 5 * u ^ 2
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have grow : (1 + g) ^ p ≤ (1 + g) ^ d := pow_le_pow_right₀ (by linarith) hp
  have sizes : 5 * u + p * g ≤ (5 + d * (6 + 5 * u)) * u := by
    have : (p : ℝ) ≤ d := by exact_mod_cast hp
    dsimp [g]
    nlinarith [mul_le_mul_of_nonneg_right this hg]
  have left : frobNorm X ≤ Real.sqrt d * specNorm X := by
    refine (frobNorm_le_sqrt_card_mul_specNorm X).trans ?_
    simp only [Fintype.card_fin]
    gcongr
  have right : frobNorm Y ≤ Real.sqrt d * specNorm Y := by
    refine (frobNorm_le_sqrt_card_mul_specNorm Y).trans ?_
    simp only [Fintype.card_fin]
    gcongr
  have factors := mul_le_mul left right (frobNorm_nonneg _) (by positivity)
  have h := hM.frobNorm_matMulWord_sub_le_growth hu h8 X Y
  calc 2 * frobNorm (matMulWord M X Y - X * Y) ≤
      2 * ((1 + g) ^ d * ((5 + d * (6 + 5 * u)) * u) *
        ((Real.sqrt d * specNorm X) * (Real.sqrt d * specNorm Y))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine h.trans ?_
          exact mul_le_mul (mul_le_mul grow sizes (by positivity) (by positivity))
            factors (by positivity) (by positivity)
    _ = _ := by
      unfold classicalProductCoefficient
      dsimp [g]
      linear_combination
        2 * (1 + (6 * u + 5 * u ^ 2)) ^ d * (5 + d * (6 + 5 * u)) * u *
          specNorm X * specNorm Y * Real.sq_sqrt (Nat.cast_nonneg d (α := ℝ))

/-- Normwise ordinary-product and completed-square laws for an implementation whose
decoded result is classical stored multiplication. No symmetry of independently rounded
entries is required. -/
theorem Ops.StdModel.isMatMulErr_classical {M : Machine ℝ} {u : ℝ} (hM : Ops.StdModel u id M)
    (h8 : u ≤ 1 / 8) (bound : ℝ) {K : Type*} (dec : K → ℂ) (mm : MatMulMap K)
    (call : ∀ {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K) (B : Matrix (Fin m) (Fin n) K),
      (mm A B).map dec = matMulWord M (A.map dec) (B.map dec)) :
    IsMatMulErr dec u 0 bound (classicalProductCoefficient u) mm where
  specNorm_mul_sub_le {l m n} A B _ := by
    have hu : 0 ≤ u := (abs_nonneg _).trans (by simpa using hM.lit 1)
    rw [call, max_eq_left (mul_nonneg (specNorm_nonneg _) (specNorm_nonneg _)), specNorm_sub_comm]
    have err := classical_product_error hM hu h8
      (le_trans (le_max_left m n) (le_max_right l _))
      (le_trans (le_max_right m n) (le_max_right l _)) (A.map dec) (B.map dec)
    apply (specNorm_le_frobNorm _).trans
    linarith [frobNorm_nonneg (matMulWord M (A.map dec) (B.map dec) - A.map dec * B.map dec)]
  specNorm_square_sub_complete_le {n} A hA _ := by
    have hu : 0 ≤ u := (abs_nonneg _).trans (by simpa using hM.lit 1)
    rw [call, max_eq_left (mul_nonneg (specNorm_nonneg _) (specNorm_nonneg _)), specNorm_sub_comm]
    let X := A.map dec
    change specNorm (completeGramUpper (matMulWord M X X) - X * X) ≤ _
    have target : (X * X).IsHermitian := by
      simpa only [show Xᴴ = X from hA.eq] using Matrix.isHermitian_mul_conjTranspose_self X
    refine (specNorm_le_frobNorm _).trans ((frobNorm_completeGramUpper_sub_le _ _ target).trans ?_)
    exact (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2)
      (frobNorm_nonneg _)).trans (classical_product_error hM hu h8 le_rfl le_rfl X X)

end NLAlib
