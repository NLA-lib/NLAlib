/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.SylvesterBackSubstitution
public import NLAlib.Matrix.Spectral.SylvesterSchur

/-!
# The Schur-conjugated exact solver for the Sylvester equation

The rectangular Sylvester equation
$\mathbf{A}\mathbf{X}-\mathbf{X}\mathbf{B}=\mathbf{C}$ with $\mathbf{A}=\mathbf{U}\mathbf{T}
\mathbf{U}^{\mathsf{H}}$, $\mathbf{B}=\mathbf{W}\mathbf{S}\mathbf{W}^{\mathsf{H}}$ upper triangular
Schur forms with disjoint diagonals is solved exactly by
$$\mathbf{X}=\mathbf{U}\,\mathsf{solve}(\mathbf{T},\mathbf{S},
\mathbf{U}^{\mathsf{H}}\mathbf{C}\mathbf{W})\,\mathbf{W}^{\mathsf{H}}\,.$$
Conjugating by the two unitaries gives $\mathbf{U}(\mathbf{T}\mathbf{Y}-\mathbf{Y}\mathbf{S})
\mathbf{W}^{\mathsf{H}}$, the triangular solve gives $\mathbf{U}^{\mathsf{H}}\mathbf{C}\mathbf{W}$
there, and the round trip $\mathbf{U}\mathbf{U}^{\mathsf{H}}=\mathbf{I}$,
$\mathbf{W}\mathbf{W}^{\mathsf{H}}=\mathbf{I}$ returns $\mathbf{C}$.

## Main results

* `NLAlib.IsSeparated.mul_sub_mul_solve_of_schur`: the Schur-conjugated solve has zero residual.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

open Sylvester

set_option backward.isDefEq.respectTransparency false in
/-- **Schur-conjugated exact solver.** With upper triangular Schur forms $\mathbf{T}$,
$\mathbf{S}$ of $\mathbf{A}$, $\mathbf{B}$ and nonzero pivots, the matrix
$\mathbf{U}\,\mathsf{solve}(\mathbf{T},\mathbf{S},\mathbf{U}^{\mathsf{H}}\mathbf{C}
\mathbf{W})\,\mathbf{W}^{\mathsf{H}}$ satisfies
$\mathbf{A}\mathbf{X}-\mathbf{X}\mathbf{B}=\mathbf{C}$ exactly.
[GolubVanLoan2013, Algorithm 7.6.2] is the corresponding solver.
Result: sylvester-equation -/
theorem IsSeparated.mul_sub_mul_solve_of_schur
    {A : Matrix (Fin m) (Fin m) 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜}
    {T : Matrix (Fin m) (Fin m) 𝕜} {S : Matrix (Fin n) (Fin n) 𝕜}
    {U : Matrix (Fin m) (Fin m) 𝕜} {W : Matrix (Fin n) (Fin n) 𝕜}
    {C : Matrix (Fin m) (Fin n) 𝕜}
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hsep : IsSeparated T S)
    (hU : HasOrthonormalCols U) (hW : HasOrthonormalCols W)
    (hA : A = U * T * Uᴴ) (hB : B = W * S * Wᴴ) :
    A * (U * solve T S (Uᴴ * C * W) * Wᴴ) - (U * solve T S (Uᴴ * C * W) * Wᴴ) * B = C := by
  have hUU : U * Uᴴ = 1 := hU.mul_conjTranspose_self_of_card_eq rfl
  have hWW : W * Wᴴ = 1 := hW.mul_conjTranspose_self_of_card_eq rfl
  rw [mul_mul_conjTranspose_sub_mul_mul_conjTranspose A T U B S W _ hU hW hA hB,
    IsSeparated.mul_sub_mul_solve hT hS hsep]
  conv_lhs => rw [(show U * (Uᴴ * C * W) * Wᴴ = (U * Uᴴ) * C * (W * Wᴴ) from by
    simp only [Matrix.mul_assoc])]
  rw [hUU, hWW, Matrix.one_mul, Matrix.mul_one]

end NLAlib
