/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.HurwitzStability
public import NLAlib.Matrix.Spectral.LyapunovEquation
public import NLAlib.Matrix.Spectral.SteinEquation

/-!
# The continuous Lyapunov equation under Hurwitz stability

The Lyapunov equation $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ has
the coercive theory of `NLAlib.Matrix.Spectral.LyapunovEquation`, which assumes
$\tfrac12(\mathbf{A}+\mathbf{A}^{\mathsf{H}})\preceq-a\mathbf{I}$. A nonnormal generator with all
its spectrum in the open left half plane need not satisfy that hypothesis, but it still has a
unique solution for every forcing. The equation is the Sylvester equation with
$\mathbf{B}=-\mathbf{A}^{\mathsf{H}}$, and Hurwitz stability makes the characteristic polynomials
coprime: a common root would be an eigenvalue $\lambda$ of $\mathbf{A}$ with
$-\overline{\lambda}$ an eigenvalue of $\mathbf{A}$ as well, forcing $\operatorname{Re}\lambda$
to be both negative and positive. The Sylvester theory of
`NLAlib.Matrix.Spectral.SylvesterEquation` then gives unique solvability; no hypothesis on
$\tfrac12(\mathbf{A}+\mathbf{A}^{\mathsf{H}})$ is needed.

The decay estimate `NLAlib.IsHurwitzStable.exists_specNorm_exp_smul_le_mul_exp_neg` also makes
the Stein theory available at every sampling step: $\exp(h\mathbf{A})$ has spectral radius below
one, so the sampled Stein equation is uniquely solvable and its solution is positive for positive
forcing.

## Main results

* `NLAlib.IsHurwitzStable.specNorm_exp_smul_mul_mul_conjTranspose_le`: every matrix is
  transported by the decaying semigroup.
* `NLAlib.IsHurwitzStable.existsUnique_sub_exp_mul_mul_conjTranspose_eq`, and
  `NLAlib.IsHurwitzStable.exists_posDef_sub_exp_mul_mul_conjTranspose`: the sampled Stein
  equation with step $h>0$.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Polynomial
open NormedSpace (exp)

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The decaying semigroup -/

set_option backward.isDefEq.respectTransparency false in
/-- **The Lyapunov solution is transported by the decaying semigroup.** A Hurwitz stable matrix
with decay constants $M,\mu$ satisfies
$\|\exp(t\mathbf{A})\mathbf{X}\exp(t\mathbf{A})^{\mathsf{H}}\|_2 \le M^2e^{-2\mu t}\|\mathbf{X}\|_2$
for every matrix $\mathbf{X}$ and $t\ge0$; this is the estimate that turns the invariance of the
homogeneous equation into uniqueness.
No printed source.
Result: hurwitz-exponential-decay -/
theorem IsHurwitzStable.specNorm_exp_smul_mul_mul_conjTranspose_le {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) :
    ∃ M μ : ℝ, 0 < M ∧ 0 < μ ∧ ∀ (t : ℝ), 0 ≤ t → ∀ X : Matrix n n ℂ,
      specNorm (exp (t • A) * X * (exp (t • A))ᴴ) ≤
        M * Real.exp (-(μ * t)) * (M * Real.exp (-(μ * t))) * specNorm X := by
  obtain ⟨M, μ, hM, hμ, hbound⟩ := hA.exists_specNorm_exp_smul_le_mul_exp_neg
  refine ⟨M, μ, hM, hμ, fun t ht X => ?_⟩
  calc specNorm (exp (t • A) * X * (exp (t • A))ᴴ)
      ≤ specNorm (exp (t • A) * X) * specNorm (exp (t • A))ᴴ := specNorm_mul_le _ _
    _ ≤ (specNorm (exp (t • A)) * specNorm X) * specNorm (exp (t • A)) := by
          rw [specNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
    _ ≤ ((M * Real.exp (-(μ * t))) * specNorm X) * (M * Real.exp (-(μ * t))) := by
          have hMe : (0 : ℝ) < M * Real.exp (-(μ * t)) := mul_pos hM (Real.exp_pos _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hbound t ht) (specNorm_nonneg X))
            (hbound t ht) (specNorm_nonneg _) (mul_nonneg hMe.le (specNorm_nonneg X))
    _ = M * Real.exp (-(μ * t)) * (M * Real.exp (-(μ * t))) * specNorm X := by ring

/-! ### The sampled Stein equation -/

set_option backward.isDefEq.respectTransparency false in
/-- **The sampled Stein equation at a Hurwitz matrix.** For $h>0$ the matrix
$\exp(h\mathbf{A})$ has spectral radius below one, so
$\mathbf{X}-\exp(h\mathbf{A})\mathbf{X}\exp(h\mathbf{A})^{\mathsf{H}}=\mathbf{Q}$ has exactly one
solution for every forcing; this is `NLAlib.existsUnique_sub_mul_mul_conjTranspose_eq` at the
sampling step, the downstream consumer of the Stein development.
No printed source.
Result: stein-equation -/
theorem IsHurwitzStable.existsUnique_sub_exp_mul_mul_conjTranspose_eq {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) {h : ℝ} (hh : 0 < h) (Q : Matrix n n ℂ) :
    ∃! X : Matrix n n ℂ, X - exp (h • A) * X * (exp (h • A))ᴴ = Q :=
  existsUnique_sub_mul_mul_conjTranspose_eq (exp (h • A)) Q
    (hA.specRadius_exp_smul_lt_one hh)

set_option backward.isDefEq.respectTransparency false in
/-- **Positivity of the sampled Lyapunov solution.** A Hurwitz stable matrix and positive
definite forcing have a positive definite solution of the sampled Stein equation at every step
$h>0$, namely the Stein series
$\sum_{j\ge0}(\exp(h\mathbf{A}))^j\mathbf{Q}(\exp(h\mathbf{A})^{\mathsf{H}})^j$; this is
`Matrix.PosDef.tsum_pow_mul_mul_conjTranspose` at the sampling step.
No printed source.
Result: lyapunov-equation -/
theorem IsHurwitzStable.exists_posDef_sub_exp_mul_mul_conjTranspose {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) {h : ℝ} (hh : 0 < h) {Q : Matrix n n ℂ} (hQ : Q.PosDef) :
    ∃ X : Matrix n n ℂ, X.PosDef ∧ X - exp (h • A) * X * (exp (h • A))ᴴ = Q := by
  have hlt : specRadius (exp (h • A)) < 1 := hA.specRadius_exp_smul_lt_one hh
  have hs : Summable (fun j : ℕ => exp (h • A) ^ j * Q * ((exp (h • A))ᴴ) ^ j) :=
    summable_pow_mul_mul_conjTranspose (exp (h • A)) Q hlt
  refine ⟨∑' j : ℕ, exp (h • A) ^ j * Q * ((exp (h • A))ᴴ) ^ j,
    hQ.tsum_pow_mul_mul_conjTranspose (exp (h • A)) hs, ?_⟩
  exact sub_mul_mul_conjTranspose_tsum (exp (h • A)) Q hs

end NLAlib
