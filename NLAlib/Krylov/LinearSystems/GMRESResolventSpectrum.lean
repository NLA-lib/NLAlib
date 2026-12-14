/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRESRestart
public import NLAlib.Matrix.Functions.ResolventContourSpectrum

/-!
# GMRES residual bounds from a resolvent contour, without a diagonalisation

`NLAlib.Krylov.LinearSystems.GMRESResolvent` bounds the GMRES residual by a residual polynomial
through a diagonalisation. With the contour identity for an arbitrary matrix
(`NLAlib.Matrix.Functions.ResolventContourSpectrum`) the bound holds for every complex square
matrix: a pseudospectral margin on a circle enclosing the spectrum bounds every residual
polynomial there, and GMRES is no worse than any of them.

The same one-cycle bound applies at every restart, which gives a power of the contour
factor over full cycles.

## Main results

* `NLAlib.norm_sub_mulVec_gmresIterate_le_of_pseudospectral_margin`: the GMRES residual bound.
* `NLAlib.norm_sub_mulVec_gmresCycleIterate_le_of_pseudospectral_margin`: the restarted bound.
-/

@[expose] public section

open MeasureTheory Metric Real Set Polynomial
open scoped Matrix Matrix.Norms.L2Operator

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **GMRES residual bound from a pseudospectral margin, for an arbitrary matrix.** For a complex
square matrix, a positively oriented circle of radius `r` whose open disk contains the spectrum
and on which the least singular value of $z\mathbf{I}-\mathbf{A}$ exceeds $\varepsilon > 0$.
Every residual polynomial $p$ of degree at most $q$ with $p(0) = 1$ and $\lvert p\rvert \le B$
on the circle bounds the GMRES residual by
$$\|\mathbf{b} - \mathbf{A}\,\mathsf{gmresIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, q)\|
\le \frac{r}{\varepsilon}B\|\mathbf{b} - \mathbf{A}\mathbf{x}_0\| .$$
The index type $n$ is nonempty, and the index `k` of the least singular value satisfies
`k + 1 = |n|`.
[TrefethenEmbree2005, §26, convergence bounds for GMRES from pseudospectra]; combined here from
`NLAlib.norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec` and
`NLAlib.IsResolventEnclosingCircle.specNorm_aeval_le_of_pseudospectral_margin`.
Result: gmres-bound-from-spectrum-margin -/
theorem norm_sub_mulVec_gmresIterate_le_of_pseudospectral_margin {A : Matrix n n ℂ} {c : ℂ}
    {r ε : ℝ} (h : IsResolventEnclosingCircle A c r) {k : ℕ} (hk : k + 1 = Fintype.card n)
    (hε : 0 < ε) (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k) (b x₀ : n → ℂ)
    {q : ℕ} {p : ℂ[X]} (hp : p.degree ≤ q) (hp₀ : p.eval 0 = 1) {B : ℝ}
    (hB : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x₀ q)‖ ≤
      r * ε⁻¹ * B * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  refine (norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec A b x₀ hp hp₀).trans ?_
  exact (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
    (h.specNorm_aeval_le_of_pseudospectral_margin hk hε hmargin hB) (norm_nonneg _))

/-- A residual polynomial of degree at most the cycle length gives a uniform contour bound.
After $j$ cycles, $\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,j)$ has
residual at most $(r B / \varepsilon)^j$ times the initial residual. This combines the
one-cycle contour bound with `NLAlib.norm_sub_mulVec_gmresCycleIterate_le_pow`. -/
theorem norm_sub_mulVec_gmresCycleIterate_le_of_pseudospectral_margin
    {A : Matrix n n ℂ} {c : ℂ} {r ε : ℝ} (h : IsResolventEnclosingCircle A c r)
    {k : ℕ} (hk : k + 1 = Fintype.card n) (hε : 0 < ε)
    (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k)
    (b x₀ : n → ℂ) {m : ℕ} {p : ℂ[X]} (hp : p.degree ≤ m) (hp₀ : p.eval 0 = 1)
    {B : ℝ} (hB : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) (j : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m j)‖ ≤
      (r * ε⁻¹ * B) ^ j * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  have hfactor : 0 ≤ r * ε⁻¹ * B :=
    (specNorm_nonneg (aeval A p)).trans
      (h.specNorm_aeval_le_of_pseudospectral_margin hk hε hmargin hB)
  exact norm_sub_mulVec_gmresCycleIterate_le_pow hfactor
    (fun x => norm_sub_mulVec_gmresIterate_le_of_pseudospectral_margin
      h hk hε hmargin b x hp hp₀ hB) j

end NLAlib
