/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.LyapunovIntegral
public import NLAlib.Matrix.Spectral.LyapunovResidual

/-!
# The quantitative Lyapunov bound and its residual form

The decay estimate $\|\exp(t\mathbf{A})\|_2\le Me^{-\mu t}$ bounds the Lyapunov integral
$$\|\mathbf{X}\|_2=\left\|\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}
e^{t\mathbf{A}^{\mathsf{H}}}dt\right\|_2\le\int_0^\infty M^2e^{-2\mu t}\,dt\,\|\mathbf{Q}\|_2
=\frac{M^2}{2\mu}\|\mathbf{Q}\|_2\,.$$
Because the error of any candidate solves the same equation with the residual as forcing, and the
integral is the unique solution, this gives a residual-to-error bound for a merely Hurwitz
generator — the case the coercive estimate of `NLAlib.Matrix.Spectral.LyapunovResidual` does not
cover — and hence a projected (Galerkin) certificate.

## Main results

* `NLAlib.specNorm_lyapunovIntegral_le`: $\|\mathbf{X}\|_2\le M^2\|\mathbf{Q}\|_2/(2\mu)$.
* `NLAlib.IsHurwitzStable.specNorm_sub_le_of_lyapunovResidual`: the residual-to-error bound.
* `NLAlib.IsHurwitzStable.specNorm_sub_mul_mul_conjTranspose_le`: its Galerkin form.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open NormedSpace (exp)

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable local instance : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private noncomputable local instance : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _

/-- **The quantitative Lyapunov bound.** Suppose $M,\mu>0$ and
$\|\exp(t\mathbf{A})\|_2\le Me^{-\mu t}$ for $t\ge0$. Integrating the orbit norm bound
$M^2e^{-2\mu t}\|\mathbf{Q}\|_2$ gives
$$\left\|\int_0^\infty e^{t\mathbf{A}}\mathbf{Q}e^{t\mathbf{A}^{\mathsf{H}}}\,dt\right\|_2
\le \frac{M^2}{2\mu}\|\mathbf{Q}\|_2.$$
No printed source.
Result: lyapunov-bound -/
theorem specNorm_lyapunovIntegral_le {A Q : Matrix n n ℂ} {M μ : ℝ}
    (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t))) :
    specNorm (lyapunovIntegral A Q) ≤ M ^ 2 / (2 * μ) * specNorm Q := by
  have hint : IntegrableOn (lyapunovOrbit A Q) (Ioi 0) :=
    integrableOn_lyapunovOrbit hM hμ hdecay
  have hintn : Integrable (fun t : ℝ => ‖lyapunovOrbit A Q t‖) (volume.restrict (Ioi 0)) :=
    hint.norm
  have hg : Integrable (fun t : ℝ => specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t))
      (volume.restrict (Ioi 0)) :=
    integrable_const_mul_exp_neg hμ (specNorm Q * M ^ 2)
  have hmono : (∫ t in Ioi (0 : ℝ), ‖lyapunovOrbit A Q t‖) ≤
      ∫ t in Ioi (0 : ℝ), specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t) := by
    refine integral_mono_ae hintn hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_lyapunovOrbit_le hM.le hdecay ht.le
  have hval : (∫ t in Ioi (0 : ℝ), specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t)) =
      specNorm Q * M ^ 2 * (1 / (2 * μ)) := by
    rw [integral_const_mul]
    congr 1
    have h : (∫ t in Ioi (0 : ℝ), Real.exp ((-(2 * μ)) * t)) = -(Real.exp 0) / (-(2 * μ)) := by
      simpa only [mul_zero, Real.exp_zero] using
        integral_exp_mul_Ioi (a := -(2 * μ)) (by linarith) 0
    rw [h, Real.exp_zero]
    field_simp
  rw [specNorm_eq_norm, lyapunovIntegral]
  calc ‖∫ t in Ioi (0 : ℝ), lyapunovOrbit A Q t‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖lyapunovOrbit A Q t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), specNorm Q * M ^ 2 * Real.exp (-(2 * μ) * t) := hmono
    _ = specNorm Q * M ^ 2 * (1 / (2 * μ)) := hval
    _ = M ^ 2 / (2 * μ) * specNorm Q := by ring

/-- **Residual-to-error bound for the Hurwitz Lyapunov equation.** If $\mathbf{X}$ solves
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ and $\mathbf{A}$ has decay
constants $M,\mu$, then every candidate $\widehat{\mathbf{X}}$ satisfies
$$\|\mathbf{X}-\widehat{\mathbf{X}}\|_2\le\frac{M^2}{2\mu}
\|\mathbf{A}\widehat{\mathbf{X}}+\widehat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}
+\mathbf{Q}\|_2\,.$$
The error solves the equation with the residual as forcing, and the integral representation
`NLAlib.IsHurwitzStable.eq_lyapunovIntegral` identifies it with the Lyapunov integral of that
residual, whose norm is bounded by `NLAlib.specNorm_lyapunovIntegral_le`.
No printed source.
Result: lyapunov-bound -/
theorem IsHurwitzStable.specNorm_sub_le_of_lyapunovResidual {A Q X Y : Matrix n n ℂ}
    (hA : IsHurwitzStable A) {M μ : ℝ} (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)))
    (hX : A * X + X * Aᴴ = -Q) :
    specNorm (X - Y) ≤ M ^ 2 / (2 * μ) * specNorm (lyapunovResidual A Y Q) := by
  have hE : A * (X - Y) + (X - Y) * Aᴴ = -lyapunovResidual A Y Q :=
    mul_sub_add_sub_mul_conjTranspose hX
  rw [hA.eq_lyapunovIntegral hE]
  exact specNorm_lyapunovIntegral_le hM hμ hdecay

/-- **Galerkin residual certificate under Hurwitz stability.** Let $\mathbf{A}$ be Hurwitz
stable with $\|\exp(t\mathbf{A})\|_2\le Me^{-\mu t}$ for $t\ge0$ and $M,\mu>0$. If
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$, then any lift
$\widehat{\mathbf{X}}=\mathbf{V}\mathbf{X}_c\mathbf{V}^{\mathsf{H}}$ satisfies
$$\|\mathbf{X}-\widehat{\mathbf{X}}\|_2\le \frac{M^2}{2\mu}
\|\mathbf{A}\widehat{\mathbf{X}}+\widehat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}+\mathbf{Q}\|_2.$$
No printed source.
Result: lyapunov-bound -/
theorem IsHurwitzStable.specNorm_sub_mul_mul_conjTranspose_le {A Q X : Matrix n n ℂ}
    (hA : IsHurwitzStable A) {M μ : ℝ} (hM : 0 < M) (hμ : 0 < μ)
    (hdecay : ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)))
    (hX : A * X + X * Aᴴ = -Q) {r : Type*} [Fintype r]
    (V : Matrix n r ℂ) (Xc : Matrix r r ℂ) :
    specNorm (X - V * Xc * Vᴴ) ≤
      M ^ 2 / (2 * μ) * specNorm (lyapunovResidual A (V * Xc * Vᴴ) Q) :=
  hA.specNorm_sub_le_of_lyapunovResidual hM hμ hdecay hX

end NLAlib
