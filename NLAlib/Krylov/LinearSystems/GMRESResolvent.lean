/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRESArnoldi
public import NLAlib.Matrix.Functions.ResolventContourEstimate

/-!
# GMRES residual bounds from a resolvent contour

The GMRES residual is a residual polynomial applied to the initial residual
(`NLAlib.exists_sub_mulVec_gmresIterate_eq_aeval`), and no other residual polynomial does better
(`NLAlib.norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec`). A resolvent contour bounds that
polynomial: on a circle of radius $r$ around $c$ enclosing the diagonal of a diagonalisation, with
pseudospectral margin $\varepsilon$ and $\lvert p\rvert \le B$ on the circle,
$\|p(\mathbf{A})\|_2 \le (r/\varepsilon) B$. Hence the GMRES residual after $q$ steps obeys the
same bound for every residual polynomial of degree at most $q$ with $p(0) = 1$.

The same bound holds for the residual computed by the Arnoldi process with Givens QR of the
Hessenberg matrix, whose residual norm is
`NLAlib.norm_sub_mulVec_gmresIterate_eq_norm_givensHessenbergQ`.

## Main results

* `NLAlib.norm_sub_mulVec_gmresIterate_le_of_pseudospectral_circle`: the GMRES residual bound.
* `NLAlib.norm_givensHessenbergQ_mul_le_of_pseudospectral_circle`: the same bound for the
  residual norm the Arnoldi and Givens QR implementation reads off.
-/

@[expose] public section

open MeasureTheory Metric Real Set Polynomial
open scoped Matrix Matrix.Norms.L2Operator

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **GMRES residual bound from a pseudospectral contour.** For a complex square matrix
diagonalised by an invertible $\mathbf{V}$ with diagonal $\mathbf{d}$ in the open disk of a circle
of radius $r > 0$ around $c$, whose shifted least singular value exceeds $\varepsilon > 0$ on the
circle: any residual polynomial $p$ of degree at most $q$ with $p(0) = 1$ and
$\lvert p\rvert \le B$ on the circle bounds the GMRES residual after $q$ steps by
$$\|\mathbf{b} - \mathbf{A}\,\mathsf{gmresIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, q)\|
\le \frac{r}{\varepsilon}\,B\,\|\mathbf{b} - \mathbf{A}\mathbf{x}_0\| .$$
The index `k` of the least singular value satisfies `k + 1 = |n|`.
[TrefethenEmbree2005, §26, convergence bounds for GMRES from pseudospectra]; combined here from
`NLAlib.norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec` and
`NLAlib.specNorm_aeval_le_of_pseudospectral_circle`.
Result: gmres-bound-from-pseudospectral-circle -/
theorem norm_sub_mulVec_gmresIterate_le_of_pseudospectral_circle {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) {k : ℕ} (hk : k + 1 = Fintype.card n) (hε : 0 < ε)
    (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k) (b x₀ : n → ℂ) {q : ℕ}
    {p : ℂ[X]} (hp : p.degree ≤ q) (hp₀ : p.eval 0 = 1) {B : ℝ}
    (hB : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x₀ q)‖ ≤
      r * ε⁻¹ * B * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  refine (norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec A b x₀ hp hp₀).trans ?_
  exact (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
    (specNorm_aeval_le_of_pseudospectral_circle hV hAV hr hball hk hε hmargin hB)
    (norm_nonneg _))

/-- **The Arnoldi and Givens QR residual satisfies the contour bound.** For invertible
$\mathbf{A}$, the residual norm that Arnoldi with Givens QR reads off the rotated right-hand side
is at most the contour bound of `NLAlib.norm_sub_mulVec_gmresIterate_le_of_pseudospectral_circle`.
[TrefethenEmbree2005, §26]; obtained from the residual-norm identity
`NLAlib.norm_sub_mulVec_gmresIterate_eq_norm_givensHessenbergQ`.
Result: arnoldi-residual-bound-from-pseudospectral-circle -/
theorem norm_givensHessenbergQ_mul_le_of_pseudospectral_circle {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) {k : ℕ} (hk : k + 1 = Fintype.card n) (hε : 0 < ε)
    (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k) (hA : IsUnit A)
    (b x₀ : n → ℂ) {q : ℕ} {p : ℂ[X]} (hp : p.degree ≤ q)
    (hp₀ : p.eval 0 = 1) {B : ℝ} (hB : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ *
        ‖((givensHessenbergQ (mgsArnoldiHessenberg A (b - A *ᵥ x₀) q))ᴴ *ᵥ
          Pi.single 0 1) (Fin.last q)‖ ≤
      r * ε⁻¹ * B * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  rw [← norm_sub_mulVec_gmresIterate_eq_norm_givensHessenbergQ hA b x₀ q]
  exact norm_sub_mulVec_gmresIterate_le_of_pseudospectral_circle hV hAV hr hball hk hε hmargin
    b x₀ hp hp₀ hB

end NLAlib
