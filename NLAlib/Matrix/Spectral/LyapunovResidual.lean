/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.LyapunovEquation

/-!
# Residual and Galerkin certificates for the continuous Lyapunov equation

The coercive estimate of `NLAlib.Matrix.Spectral.LyapunovEquation` bounds the error of any
candidate solution of $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ by the
residual it leaves: if $\tfrac12(\mathbf{A}+\mathbf{A}^{\mathsf{H}})\preceq-a\mathbf{I}$ with
$a>0$, then every unitarily invariant norm satisfies
$$\|\mathbf{X}-\widehat{\mathbf{X}}\|_{\Phi}\le
\frac{\|\mathbf{A}\widehat{\mathbf{X}}+\widehat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}
+\mathbf{Q}\|_{\Phi}}{2a}\,.$$
This file states that bound for the residual `NLAlib.lyapunovResidual`, lifts it to a projected
(Galerkin) approximation $\widehat{\mathbf{X}}=\mathbf{V}\mathbf{X}_c\mathbf{V}^{\mathsf{H}}$ with
orthonormal columns $\mathbf{V}$, and records the inverse bound for the compressed equation under
the explicit compressed stability condition `NLAlib.IsCompressedStable`: the Hermitian part of the
compression $\mathbf{V}^{\mathsf{H}}\mathbf{A}\mathbf{V}$ bounded above by $-a_c\mathbf{I}$.

## Main results

* `NLAlib.lyapunovResidual_eq_zero_iff`: the residual vanishes exactly at solutions.
* `NLAlib.mul_sub_add_sub_mul_conjTranspose`: the error of a candidate solves the equation with
  the residual as forcing.
* `NLAlib.SymmetricGauge.matrixNorm_sub_le_of_lyapunovResidual`: the residual-to-error bound.
* `NLAlib.SymmetricGauge.matrixNorm_sub_mul_mul_conjTranspose_le`: its Galerkin form.
* `NLAlib.SymmetricGauge.matrixNorm_le_div_of_isCompressedStable`: the compressed inverse bound.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n r : Type*} [Fintype n] [Fintype r]

/-! ### The residual -/

/-- **The Lyapunov residual.** For a candidate solution $\widehat{\mathbf{X}}$ of
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ the residual is
$\mathbf{A}\widehat{\mathbf{X}}+\widehat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}+\mathbf{Q}$. -/
def lyapunovResidual (A X Q : Matrix n n 𝕜) : Matrix n n 𝕜 := A * X + X * Aᴴ + Q

/-- The Lyapunov residual vanishes exactly at the solutions of the equation. -/
theorem lyapunovResidual_eq_zero_iff {A X Q : Matrix n n 𝕜} :
    lyapunovResidual A X Q = 0 ↔ A * X + X * Aᴴ = -Q := by
  rw [lyapunovResidual, add_eq_zero_iff_eq_neg]

/-- **The error of a candidate solves the equation with the residual as forcing.** If
$\mathbf{X}$ solves $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$, then
$\mathbf{A}(\mathbf{X}-\widehat{\mathbf{X}})+(\mathbf{X}-\widehat{\mathbf{X}})
\mathbf{A}^{\mathsf{H}}=-\mathbf{R}$ with $\mathbf{R}$ the residual of
$\widehat{\mathbf{X}}$. No hypothesis on $\mathbf{A}$ is needed.
No printed source.
Result: lyapunov-residual -/
theorem mul_sub_add_sub_mul_conjTranspose {A X Y Q : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -Q) :
    A * (X - Y) + (X - Y) * Aᴴ = -lyapunovResidual A Y Q := by
  have hsplit : A * (X - Y) + (X - Y) * Aᴴ =
      (A * X + X * Aᴴ) - (A * Y + Y * Aᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit, hX, lyapunovResidual]
  abel

/-! ### The residual-to-error bound -/

section

variable [DecidableEq n]

/-- **Residual-to-error bound for the Lyapunov equation.** If
$\tfrac12(\mathbf{A}+\mathbf{A}^{\mathsf{H}})\preceq-a\mathbf{I}$ with $a>0$ and $\mathbf{X}$
is the solution of $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$, then
every candidate $\widehat{\mathbf{X}}$ satisfies, in every symmetric gauge $\Phi$,
$$\|\mathbf{X}-\widehat{\mathbf{X}}\|_{\Phi}\le
\frac{\|\mathbf{A}\widehat{\mathbf{X}}+\widehat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}
+\mathbf{Q}\|_{\Phi}}{2a}\,.$$
This is `NLAlib.SymmetricGauge.matrixNorm_le_div_of_hermitianPart_le` applied to the error of
`NLAlib.mul_sub_add_sub_mul_conjTranspose`.
No printed source.
Result: lyapunov-residual -/
theorem SymmetricGauge.matrixNorm_sub_le_of_lyapunovResidual (Φ : SymmetricGauge)
    {A X Y Q : Matrix n n 𝕜} {a : ℝ} (ha : 0 < a)
    (hA : hermitianPart A ≤ (-a) • (1 : Matrix n n 𝕜)) (hX : A * X + X * Aᴴ = -Q) :
    Φ.matrixNorm (X - Y) ≤ Φ.matrixNorm (lyapunovResidual A Y Q) / (2 * a) := by
  have h := Φ.matrixNorm_le_div_of_hermitianPart_le ha hA (X - Y)
  rw [mul_sub_add_sub_mul_conjTranspose hX, Φ.matrixNorm_neg] at h
  exact h

/-- **Galerkin residual certificate.** Suppose the Hermitian part of $\mathbf{A}$ is at most
$-a\mathbf{I}$ with $a>0$ and $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$.
For any lift $\widehat{\mathbf{X}}=\mathbf{V}\mathbf{X}_c\mathbf{V}^{\mathsf{H}}$ and gauge $\Phi$,
$$\|\mathbf{X}-\widehat{\mathbf{X}}\|_{\Phi}\le
\frac{\|\mathbf{A}\widehat{\mathbf{X}}+\widehat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}
+\mathbf{Q}\|_{\Phi}}{2a}.$$
The columns of $\mathbf{V}$ need not be orthonormal.
No printed source.
Result: lyapunov-residual -/
theorem SymmetricGauge.matrixNorm_sub_mul_mul_conjTranspose_le (Φ : SymmetricGauge)
    {A : Matrix n n 𝕜} {a : ℝ} (ha : 0 < a)
    (hA : hermitianPart A ≤ (-a) • (1 : Matrix n n 𝕜))
    {V : Matrix n r 𝕜} {Qf : Matrix n n 𝕜} {Xc : Matrix r r 𝕜} {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -Qf) :
    Φ.matrixNorm (X - V * Xc * Vᴴ) ≤
      Φ.matrixNorm (lyapunovResidual A (V * Xc * Vᴴ) Qf) / (2 * a) :=
  Φ.matrixNorm_sub_le_of_lyapunovResidual ha hA hX

end

/-! ### The compressed system -/

variable [DecidableEq r]

/-- Compressing the residual of a candidate lifted through orthonormal columns gives the
residual of the compressed equation. In particular, an exact compressed solve makes the
lifted residual orthogonal to the trial space in the Galerkin sense. -/
theorem conjTranspose_mul_lyapunovResidual_mul (A Q : Matrix n n 𝕜)
    {V : Matrix n r 𝕜} (hV : HasOrthonormalCols V) (Xc : Matrix r r 𝕜) :
    Vᴴ * lyapunovResidual A (V * Xc * Vᴴ) Q * V =
      lyapunovResidual (Vᴴ * A * V) Xc (Vᴴ * Q * V) := by
  have h₁ : Vᴴ * (A * (V * Xc * Vᴴ)) * V = (Vᴴ * A * V) * Xc := by
    calc
      _ = (Vᴴ * A * V) * Xc * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV.conjTranspose_mul_self, Matrix.mul_one]
  have h₂ : Vᴴ * ((V * Xc * Vᴴ) * Aᴴ) * V = Xc * (Vᴴ * A * V)ᴴ := by
    calc
      _ = (Vᴴ * V) * (Xc * (Vᴴ * A * V)ᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hV.conjTranspose_mul_self, Matrix.one_mul]
  simp only [lyapunovResidual, Matrix.mul_add, Matrix.add_mul, h₁, h₂]

/-- **Compressed stability.** The compression $\mathbf{V}^{\mathsf{H}}\mathbf{A}\mathbf{V}$ of
$\mathbf{A}$ to the orthonormal columns of $\mathbf{V}$ is stable at rate $a$ when
$\tfrac12(\mathbf{V}^{\mathsf{H}}\mathbf{A}\mathbf{V}
+(\mathbf{V}^{\mathsf{H}}\mathbf{A}\mathbf{V})^{\mathsf{H}})\preceq-a\mathbf{I}$.
The condition is stated on the compressed matrix so the projected solve can use its own
rate. For orthonormal columns, an ambient bound at rate `a` also gives this condition
by `NLAlib.HasOrthonormalCols.hermitianPart_conjTranspose_mul_mul_le`. -/
def IsCompressedStable (V : Matrix n r 𝕜) (A : Matrix n n 𝕜) (a : ℝ) : Prop :=
  hermitianPart (Vᴴ * A * V) ≤ (-a) • (1 : Matrix r r 𝕜)

/-- **The compressed Lyapunov solve is bounded by its forcing.** If the compression is stable at
rate $a>0$, every solution of the compressed equation
$\mathbf{A}_c\mathbf{X}_c+\mathbf{X}_c\mathbf{A}_c^{\mathsf{H}}=-\mathbf{R}_c$ with
$\mathbf{A}_c=\mathbf{V}^{\mathsf{H}}\mathbf{A}\mathbf{V}$ satisfies
$$\|\mathbf{X}_c\|_{\Phi}\le\frac{\|\mathbf{R}_c\|_{\Phi}}{2a}$$
in every symmetric gauge.
No printed source.
Result: lyapunov-residual -/
theorem SymmetricGauge.matrixNorm_le_div_of_isCompressedStable (Φ : SymmetricGauge)
    {A : Matrix n n 𝕜} {V : Matrix n r 𝕜} {a : ℝ} (ha : 0 < a)
    (h : IsCompressedStable V A a) {Xc Rc : Matrix r r 𝕜}
    (hXc : (Vᴴ * A * V) * Xc + Xc * (Vᴴ * A * V)ᴴ = -Rc) :
    Φ.matrixNorm Xc ≤ Φ.matrixNorm Rc / (2 * a) := by
  have hres := Φ.matrixNorm_sub_le_of_lyapunovResidual (A := Vᴴ * A * V) (X := Xc)
    (Y := 0) (Q := Rc) ha h hXc
  simpa only [sub_zero, lyapunovResidual, Matrix.mul_zero, Matrix.zero_mul, zero_add] using hres

end NLAlib
