/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Basic.Orthonormal

/-!
# Schur transport of a Sylvester equation

A Sylvester equation $\mathbf{A}\mathbf{X}-\mathbf{X}\mathbf{B}=\mathbf{C}$ whose matrices
are unitarily similar to the upper triangular $\mathbf{T}$ and $\mathbf{S}$ becomes the
triangular equation
$\mathbf{T}\mathbf{Y}-\mathbf{Y}\mathbf{S}=\mathbf{U}^{\mathsf{H}}\mathbf{C}\mathbf{W}$ under
the substitution $\mathbf{X}=\mathbf{U}\mathbf{Y}\mathbf{W}^{\mathsf{H}}$. This
file proves the identity behind that substitution: the conjugation of the equation by the two
unitaries is the triangular equation.

## Main results

* `NLAlib.mul_mul_conjTranspose_sub_mul_mul_conjTranspose`: the conjugation identity, the
  algebraic step of the Schur reduction.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

set_option backward.isDefEq.respectTransparency false in
/-- **Conjugation of a Sylvester equation.** For square matrices $\mathbf{U}$ and $\mathbf{W}$
with orthonormal columns and matrices
$\mathbf{A}=\mathbf{U}\mathbf{T}\mathbf{U}^{\mathsf{H}}$,
$\mathbf{B}=\mathbf{W}\mathbf{S}\mathbf{W}^{\mathsf{H}}$,
$$\mathbf{A}(\mathbf{U}\mathbf{Y}\mathbf{W}^{\mathsf{H}})
-(\mathbf{U}\mathbf{Y}\mathbf{W}^{\mathsf{H}})\mathbf{B}
=\mathbf{U}(\mathbf{T}\mathbf{Y}-\mathbf{Y}\mathbf{S})\mathbf{W}^{\mathsf{H}}\,.$$
This is the algebraic step of the Schur reduction of a Sylvester equation to the triangular
one, [GolubVanLoan2013, Algorithm 7.6.2].
Result: sylvester-equation -/
theorem mul_mul_conjTranspose_sub_mul_mul_conjTranspose
    (A T U : Matrix m m 𝕜) (B S W : Matrix n n 𝕜) (Y : Matrix m n 𝕜)
    (hU : HasOrthonormalCols U) (hW : HasOrthonormalCols W)
    (hA : A = U * T * Uᴴ) (hB : B = W * S * Wᴴ) :
    A * (U * Y * Wᴴ) - (U * Y * Wᴴ) * B = U * (T * Y - Y * S) * Wᴴ := by
  have h1 : (U * T * Uᴴ) * (U * Y * Wᴴ) = U * T * Y * Wᴴ := by
    have e : (U * T * Uᴴ) * (U * Y * Wᴴ) = U * T * (Uᴴ * U) * (Y * Wᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hU.conjTranspose_mul_self, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have h2 : (U * Y * Wᴴ) * (W * S * Wᴴ) = U * Y * S * Wᴴ := by
    have e : (U * Y * Wᴴ) * (W * S * Wᴴ) = U * Y * (Wᴴ * W) * (S * Wᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hW.conjTranspose_mul_self, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hA, hB, h1, h2]
  conv_rhs => rw [Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

end NLAlib
