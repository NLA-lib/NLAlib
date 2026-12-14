/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.ResolventContourEstimate
public import NLAlib.Matrix.Functions.ResolventContourGeneral

/-!
# Estimates from a resolvent contour, for an arbitrary matrix

`NLAlib.Matrix.Functions.ResolventContourEstimate` derives estimates from a circle enclosing the
spectrum of a *diagonalisable* matrix. With the contour identity of
`NLAlib.Matrix.Functions.ResolventContourGeneral` the diagonalisation is not needed: a bound on the
resolvent along a circle whose open disk contains the spectrum bounds polynomials in the matrix,
and a strict pseudospectral margin supplies that bound. The matrix size is positive.

## Main results

* `NLAlib.IsResolventEnclosingCircle.specNorm_aeval_le` gives
  $\|p(\mathbf{A})\|_2 \le r M B$ from bounds $M$ on the resolvent and $B$ on $p$.
* `NLAlib.IsResolventEnclosingCircle.specNorm_aeval_le_of_pseudospectral_margin`: the same with
  $M=\varepsilon^{-1}$ from a pseudospectral margin.
-/

@[expose] public section

open MeasureTheory Metric Real Set Polynomial
open scoped Matrix Matrix.Norms.L2Operator

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Polynomial bound from a resolvent circle.** Let a circle of radius $r$ enclose the
spectrum of a complex square matrix on a nonempty index set. If the resolvent norm is bounded
by $M$ and $\lvert p\rvert$ by $B$ on the circle, then
$$\|p(\mathbf{A})\|_2 \le r\,M\,B .$$
No diagonalisation is used.
Using [Higham2008, Definition 1.11] as background, we estimate via
`NLAlib.IsResolventEnclosingCircle.two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval` and the
length control `NLAlib.specNorm_two_pi_i_inv_smul_circleIntegral_le`.
Result: polynomial-bound-from-spectrum-circle -/
theorem IsResolventEnclosingCircle.specNorm_aeval_le {A : Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (h : IsResolventEnclosingCircle A c r) {M B : ℝ}
    (hres : ∀ z ∈ sphere c r, specNorm (matrixResolvent A z) ≤ M)
    {p : ℂ[X]} (hp : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    specNorm (Polynomial.aeval A p) ≤ r * M * B := by
  rw [← IsResolventEnclosingCircle.two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval h p]
  have hmain : specNorm ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
      p.eval z • matrixResolvent A z) ≤ r * (M * B) := by
    refine specNorm_two_pi_i_inv_smul_circleIntegral_le
      (F := fun z => p.eval z • matrixResolvent A z) (c := c) (r := r)
      h.radius_pos.le (C := M * B) (fun z hz => ?_)
    have hB : 0 ≤ B := (norm_nonneg (p.eval (c + (r : ℂ)))).trans
      (hp (c + (r : ℂ)) (mem_sphere_add_ofReal c h.radius_pos.le))
    rw [specNorm_eq_norm, norm_smul, mul_comm M]
    exact mul_le_mul (hp z hz) (hres z hz) (specNorm_nonneg _) hB
  simpa only [mul_assoc] using hmain

/-- **Polynomial bound from a pseudospectral margin.** For a complex square matrix on a nonempty
index set, suppose the least singular value of $z\mathbf{I}-\mathbf{A}$ exceeds $\varepsilon>0$ on
a circle of radius $r>0$ whose open disk contains the spectrum. Every polynomial bounded by
$B$ on the circle satisfies
$\|p(\mathbf{A})\|_2 \le (r/\varepsilon)B$. The least singular value has zero-based index
$k$ satisfying $k+1=\lvert n\rvert$.
This follows from the resolvent criterion [TrefethenEmbree2005, §2] and the circle bound.
Result: polynomial-bound-from-spectrum-margin -/
theorem IsResolventEnclosingCircle.specNorm_aeval_le_of_pseudospectral_margin
    {A : Matrix n n ℂ} {c : ℂ} {r : ℝ} (h : IsResolventEnclosingCircle A c r) {ε : ℝ}
    {k : ℕ} (hk : k + 1 = Fintype.card n) (hε : 0 < ε)
    (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k) {p : ℂ[X]} {B : ℝ}
    (hp : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    specNorm (Polynomial.aeval A p) ≤ r * ε⁻¹ * B :=
  h.specNorm_aeval_le
    (fun z hz => (specNorm_matrixResolvent_lt_inv_of_singularValues_lt hk hε (hmargin z hz)).le) hp

end NLAlib
