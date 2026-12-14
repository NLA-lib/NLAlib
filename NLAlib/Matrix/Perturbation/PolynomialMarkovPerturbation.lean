/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.Polynomial
public import NLAlib.Polynomial.Approximation.Markov

/-!
# Markov perturbation bounds for polynomials of Hermitian matrices

The scalar Markov estimate bounds the Lipschitz constant of a polynomial on an interval.
The Hermitian functional calculus preserves this bound in Frobenius norm when the interval
contains both spectra. The coefficient is independent of the common matrix size.

## Main results

* `Matrix.IsHermitian.frobNorm_aeval_sub_aeval_le` uses a spectral enclosure.
* `NLAlib.frobNorm_aeval_sub_aeval_le_of_le_smul_one` uses Loewner bounds.
-/

@[expose] public section

open Polynomial Set Matrix
open scoped Matrix MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let $\mathbf{A}$ and $\mathbf{B}$ be Hermitian with spectra in $[a,b]$, where $a<b$.
If a real polynomial $p$ has degree at most $n$ and $\lvert p\rvert\le M$ on $[a,b]$ with
$M\ge0$, then <!-- value polynomialDerivativeFactor n -->
$$\|p(\mathbf{A})-p(\mathbf{B})\|_{\mathsf{F}}
\le \frac{2n^2M}{b-a}\|\mathbf{A}-\mathbf{B}\|_{\mathsf{F}}.$$
This follows from `NLAlib.abs_eval_sub_eval_le_of_forall_abs_eval_le` and the Frobenius
Lipschitz estimate `Matrix.IsHermitian.frobNorm_cfc_sub_cfc_le_of_lipschitzOnWith`. -/
theorem _root_.Matrix.IsHermitian.frobNorm_aeval_sub_aeval_le {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian)
    (hB : B.IsHermitian)
    {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n) {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc a b, |p.eval x| ≤ M) (hAsp : spectrum ℝ A ⊆ Icc a b)
    (hBsp : spectrum ℝ B ⊆ Icc a b) :
    frobNorm (Polynomial.aeval A p - Polynomial.aeval B p) ≤
      polynomialDerivativeFactor n * M / (b - a) * frobNorm (A - B) := by
  have hcA : cfc (fun x => p.eval x) A = Polynomial.aeval A p :=
    hA.cfc_eq_aeval_of_forall_eval_eq fun x _ => rfl
  have hcB : cfc (fun x => p.eval x) B = Polynomial.aeval B p :=
    hB.cfc_eq_aeval_of_forall_eval_eq fun x _ => rfl
  have hK : 0 ≤ polynomialDerivativeFactor n * M / (b - a) :=
    div_nonneg (mul_nonneg (polynomialDerivativeFactor_nonneg n) hM) (sub_pos.mpr hab).le
  have hlip : LipschitzOnWith (polynomialDerivativeFactor n * M / (b - a)).toNNReal
      (fun x => p.eval x) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
    exact abs_eval_sub_eval_le_of_forall_abs_eval_le hp hab hM hbound hx hy
  have h := hA.frobNorm_cfc_sub_cfc_le_of_lipschitzOnWith hB hAsp hBsp hlip
  simpa only [hcA, hcB, Real.coe_toNNReal _ hK] using h

/-- Suppose $a\mathbf{I}\preceq\mathbf{A}\preceq b\mathbf{I}$ and
$a\mathbf{I}\preceq\mathbf{B}\preceq b\mathbf{I}$ with $a<b$. For a real polynomial of
degree at most $n$ bounded in absolute value by $M\ge0$ on $[a,b]$, the Frobenius distance
between its matrix values is at most <!-- value polynomialDerivativeFactor n -->
$2n^2M/(b-a)$ times the Frobenius distance between the inputs. The order bounds imply
Hermitian symmetry and both spectral enclosures. -/
theorem frobNorm_aeval_sub_aeval_le_of_le_smul_one {A B : Matrix ι ι 𝕜}
    {p : ℝ[X]} {n : ℕ} (hp : p.degree ≤ n) {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc a b, |p.eval x| ≤ M)
    (hA₁ : a • (1 : Matrix ι ι 𝕜) ≤ A) (hA₂ : A ≤ b • (1 : Matrix ι ι 𝕜))
    (hB₁ : a • (1 : Matrix ι ι 𝕜) ≤ B) (hB₂ : B ≤ b • (1 : Matrix ι ι 𝕜)) :
    frobNorm (Polynomial.aeval A p - Polynomial.aeval B p) ≤
      polynomialDerivativeFactor n * M / (b - a) * frobNorm (A - B) :=
  (isHermitian_of_le_smul_one hA₂).frobNorm_aeval_sub_aeval_le
    (isHermitian_of_le_smul_one hB₂)
    hp hab hM hbound (spectrum_subset_Icc_of_le hA₁ hA₂)
    (spectrum_subset_Icc_of_le hB₁ hB₂)

end NLAlib
