/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.SteinPowerDecay

/-!
# Perturbations of discrete Stein equations

Let $\mathbf{B}=\mathbf{A}+\mathbf{E}$ and let $\mathbf{X},\mathbf{X}'$ solve the Stein
equations with coefficients $\mathbf{A},\mathbf{B}$ and forcings $\mathbf{Q},\mathbf{Q}'$.
The difference solves a Stein equation with coefficient $\mathbf{A}$. A spectral norm
bound $\|\mathbf{A}\|_2\le q<1$ controls this difference in every unitarily invariant
norm. A second contraction bound on $\mathbf{B}$ eliminates $\mathbf{X}'$ from the estimate.
The forcings can be arbitrary, even for an empty index type.

## Main results

* `NLAlib.sub_mul_mul_conjTranspose_sub_of_stein` gives the exact difference equation.
* `NLAlib.HasPowerDecay.matrixNorm_sub_le_of_stein_perturbation` retains cancellations.
* `NLAlib.SymmetricGauge.matrixNorm_sub_le_of_stein` uses the norm of the second solution.
* `NLAlib.SymmetricGauge.matrixNorm_sub_le_of_stein_forcing` uses only the data.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
  {A E X X' Q Q' : Matrix n n 𝕜} {q q' : ℝ}

/-- For $\mathbf{D}=\mathbf{X}-\mathbf{X}'$ and $\mathbf{B}=\mathbf{A}+\mathbf{E}$, the
difference of the two Stein equations gives
$$\mathbf{D}-\mathbf{A}\mathbf{D}\mathbf{A}^{\mathsf{H}}=
\mathbf{Q}-\mathbf{Q}'-(\mathbf{E}\mathbf{X}'\mathbf{A}^{\mathsf{H}}
+\mathbf{B}\mathbf{X}'\mathbf{E}^{\mathsf{H}}).$$
No stability assumption is needed. -/
theorem sub_mul_mul_conjTranspose_sub_of_stein (hX : X - A * X * Aᴴ = Q)
    (hX' : X' - (A + E) * X' * (A + E)ᴴ = Q') :
    X - X' - A * (X - X') * Aᴴ = Q - Q' - (E * X' * Aᴴ + (A + E) * X' * Eᴴ) := by
  rw [← hX, ← hX']
  simp only [Matrix.conjTranspose_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_add]
  abel

/-- Suppose $\mathbf{X},\mathbf{X}'$ solve Stein equations with coefficients
$\mathbf{A},\mathbf{B}=\mathbf{A}+\mathbf{E}$ and forcings $\mathbf{Q},\mathbf{Q}'$.
If $\|\mathbf{A}^j\|_2\le C r^j$ for all $j\ge0$, $C\ge0$ and $0\le r<1$, then
$$\|\mathbf{X}-\mathbf{X}'\|_{\Phi}\le\frac{C^2}{1-r^2}
\|\mathbf{Q}-\mathbf{Q}'-\mathbf{E}\mathbf{X}'\mathbf{A}^{\mathsf{H}}
-\mathbf{B}\mathbf{X}'\mathbf{E}^{\mathsf{H}}\|_{\Phi}.$$
The two coefficient terms may cancel the forcing change. -/
theorem HasPowerDecay.matrixNorm_sub_le_of_stein_perturbation [DecidableEq n]
    {C r : ℝ} (h : HasPowerDecay A C r) (Φ : SymmetricGauge)
    (hX : X - A * X * Aᴴ = Q) (hX' : X' - (A + E) * X' * (A + E)ᴴ = Q') :
    Φ.matrixNorm (X - X') ≤
      C ^ 2 * Φ.matrixNorm (Q - Q' - (E * X' * Aᴴ + (A + E) * X' * Eᴴ)) / (1 - r ^ 2) :=
  h.matrixNorm_le_of_stein Φ (sub_mul_mul_conjTranspose_sub_of_stein hX hX')

namespace SymmetricGauge

private theorem matrixNorm_mul_mul_conjTranspose_le (Φ : SymmetricGauge) (U Y V : Matrix n n 𝕜) :
    Φ.matrixNorm (U * Y * Vᴴ) ≤ specNorm U * Φ.matrixNorm Y * specNorm V := by
  refine (Φ.matrixNorm_mul_le_mul_specNorm _ _).trans ?_
  rw [specNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right (Φ.matrixNorm_mul_le_specNorm_mul _ _) (specNorm_nonneg _)

/-- **Stein perturbation with a given second solution.** For $\|\mathbf{A}\|_2\le q<1$,
$\mathbf{B}=\mathbf{A}+\mathbf{E}$ and any solutions with forcings
$\mathbf{Q},\mathbf{Q}'$,
$$\|\mathbf{X}-\mathbf{X}'\|_{\Phi}\le
\frac{\|\mathbf{Q}-\mathbf{Q}'\|_{\Phi}+\|\mathbf{E}\|_2
(\|\mathbf{A}\|_2+\|\mathbf{B}\|_2)\|\mathbf{X}'\|_{\Phi}}{1-q^2}.$$
The second coefficient may be expansive. No printed source.
Result: stein-perturbation -/
theorem matrixNorm_sub_le_of_stein (Φ : SymmetricGauge)
    (hA : specNorm A ≤ q) (hq : q < 1) (hX : X - A * X * Aᴴ = Q)
    (hX' : X' - (A + E) * X' * (A + E)ᴴ = Q') :
    Φ.matrixNorm (X - X') ≤
      (Φ.matrixNorm (Q - Q') +
        specNorm E * (specNorm A + specNorm (A + E)) * Φ.matrixNorm X') / (1 - q ^ 2) := by
  have hd : 0 ≤ 1 - q ^ 2 := by nlinarith [(specNorm_nonneg A).trans hA]
  classical
  have hb := (hasPowerDecay_of_specNorm_le hA hq).matrixNorm_sub_le_of_stein_perturbation Φ hX hX'
  rw [one_pow, one_mul] at hb
  refine hb.trans (div_le_div_of_nonneg_right ?_ hd)
  rw [sub_eq_add_neg (Q - Q')]
  refine (Φ.matrixNorm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [Φ.matrixNorm_neg]
  refine (Φ.matrixNorm_add_le _ _).trans ?_
  exact (add_le_add (Φ.matrixNorm_mul_mul_conjTranspose_le E X' A)
    (Φ.matrixNorm_mul_mul_conjTranspose_le (A + E) X' E)).trans_eq (by ring)

/-- **Stein perturbation from the data.** Suppose $\|\mathbf{A}\|_2\le q<1$ and
$\|\mathbf{B}\|_2\le q'<1$ with $\mathbf{B}=\mathbf{A}+\mathbf{E}$. Then
$$\|\mathbf{X}-\mathbf{X}'\|_{\Phi}\le
\frac{\|\mathbf{Q}-\mathbf{Q}'\|_{\Phi}+\|\mathbf{E}\|_2
(\|\mathbf{A}\|_2+\|\mathbf{B}\|_2)\|\mathbf{Q}'\|_{\Phi}/(1-(q')^2)}{1-q^2}.$$
No printed source.
Result: stein-perturbation -/
theorem matrixNorm_sub_le_of_stein_forcing (Φ : SymmetricGauge)
    (hA : specNorm A ≤ q) (hq : q < 1) (hB : specNorm (A + E) ≤ q') (hq' : q' < 1)
    (hX : X - A * X * Aᴴ = Q) (hX' : X' - (A + E) * X' * (A + E)ᴴ = Q') :
    Φ.matrixNorm (X - X') ≤
      (Φ.matrixNorm (Q - Q') +
        specNorm E * (specNorm A + specNorm (A + E)) * Φ.matrixNorm Q' / (1 - q' ^ 2)) /
        (1 - q ^ 2) := by
  have hd : 0 ≤ 1 - q ^ 2 := by nlinarith [(specNorm_nonneg A).trans hA]
  refine (Φ.matrixNorm_sub_le_of_stein hA hq hX hX').trans
    (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hd)
  rw [mul_div_assoc]
  classical
  have hb := (hasPowerDecay_of_specNorm_le hB hq').matrixNorm_le_of_stein Φ hX'
  rw [one_pow, one_mul] at hb
  exact mul_le_mul_of_nonneg_left hb
    (mul_nonneg (specNorm_nonneg _) (add_nonneg (specNorm_nonneg _) (specNorm_nonneg _)))

end SymmetricGauge

end NLAlib
