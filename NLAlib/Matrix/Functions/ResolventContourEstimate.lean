/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.ResolventContour
public import NLAlib.Matrix.Perturbation.Pseudospectrum

/-!
# Estimates from a resolvent contour

The contour identities of `NLAlib.Matrix.Functions.ResolventContour` turn a bound on the
resolvent along a circle enclosing the spectrum into bounds on the matrix exponential and on
polynomials for a diagonalised matrix. A least singular value strictly greater than
$\varepsilon > 0$ for each shifted matrix on the circle gives a resolvent norm strictly below
$1/\varepsilon$ there.

The three estimates are, for a circle of radius `r` around `c`, a resolvent bound `M` on it, and
$t \ge 0$:

* $\|e^{t\mathbf{A}}\|_2 \le r M e^{t(\operatorname{Re}c + r)}$, the finite-time semigroup
  bound: the transient is the constant $rM$ and the decay (or growth) rate is the spectral
  abscissa bound $\operatorname{Re}c + r$;
* $\|p(\mathbf{A})\|_2 \le r M \max_{\lvert z - c\rvert = r}\lvert p(z)\rvert$, the
  polynomial bound behind every polynomial approximation argument for a nonnormal matrix;
* with $M = \varepsilon^{-1}$,
  $\|e^{t\mathbf{A}}\|_2 \le (r/\varepsilon)\,e^{t(\operatorname{Re}c + r)}$: the
  pseudospectral margin $\varepsilon$ costs the transient factor $r/\varepsilon$.

## Main results

* `NLAlib.specNorm_matrixResolvent_lt_inv_of_singularValues_lt`: a least singular value above `ε`
  bounds the resolvent by `ε⁻¹`.
* `NLAlib.specNorm_exp_smul_le_of_resolvent_circle`: the finite-time semigroup bound.
* `NLAlib.specNorm_aeval_le_of_resolvent_circle`: the polynomial bound.
* `NLAlib.specNorm_exp_smul_le_of_pseudospectral_circle`: the pseudospectral form.
* `NLAlib.specNorm_aeval_le_of_pseudospectral_circle`: the polynomial form with a strict margin.
-/

@[expose] public section

open MeasureTheory Metric Real Set Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Pseudospectral resolvent control -/

/-- **A pseudospectral margin bounds the resolvent.** If the least singular value of the shifted
matrix $z\mathbf{I} - \mathbf{A}$ exceeds $\varepsilon > 0$, then the resolvent at $z$ has
Euclidean operator norm strictly below $1/\varepsilon$. This is the direction of
`NLAlib.singularValues_le_iff_mem_spectrum_or_le_specNorm_inv` that the contour estimates use.
[TrefethenEmbree2005, §2, the equivalent characterisations of the pseudospectrum]; the index
`k` of the least singular value satisfies `k + 1 = |n|`.
Result: pseudospectral-resolvent-control -/
theorem specNorm_matrixResolvent_lt_inv_of_singularValues_lt {A : Matrix n n ℂ} {z : ℂ} {k : ℕ}
    (hk : k + 1 = Fintype.card n) {ε : ℝ} (hε : 0 < ε)
    (h : ε < singularValues (z • 1 - A) k) : specNorm (matrixResolvent A z) < ε⁻¹ := by
  by_contra hcon
  rw [not_lt] at hcon
  have hle : singularValues (z • 1 - A) k ≤ ε := by
    refine (singularValues_le_iff_mem_spectrum_or_le_specNorm_inv A z hk hε).mpr ?_
    by_cases hz : z ∈ spectrum ℂ A
    · exact Or.inl hz
    · refine Or.inr ?_
      rwa [one_div]
  linarith

/-! ### The finite-time semigroup bound -/

/-- The point `c + r` lies on the circle of radius `r` around `c`. -/
theorem mem_sphere_add_ofReal (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : c + (r : ℂ) ∈ sphere c r := by
  rw [mem_sphere, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]

/-- A point of the circle lies in the closed disk, in real part. -/
theorem re_le_of_mem_sphere {z c : ℂ} {r : ℝ} (hz : z ∈ sphere c r) : z.re ≤ c.re + r := by
  have h1 : dist z c = r := by simpa only [mem_sphere] using hz
  have h2 : (z - c).re ≤ ‖z - c‖ := Complex.re_le_norm _
  rw [Complex.dist_eq] at h1
  rw [h1, Complex.sub_re] at h2
  linarith

/-- **Finite-time semigroup bound from a resolvent circle.** For a complex square matrix
diagonalised by an invertible $\mathbf{V}$ with diagonal $\mathbf{d}$ in the open disk of a
circle of radius $r > 0$ around $c$, and a real time $t \ge 0$: if the resolvent is at most $M$
on the whole circle, then
$$\|e^{t\mathbf{A}}\|_2 \le r\,M\,e^{t(\operatorname{Re}c + r)}.$$
The bound is the length control on the contour, with the integrand bounded by $M$ and by the
exponential's real part on the circle.
[TrefethenEmbree2005, §15, the transient bound from the resolvent]; proved here from the contour
identity of `NLAlib.two_pi_i_inv_smul_circleIntegral_matrixResolvent_exp`.
Result: semigroup-bound-from-resolvent-circle -/
theorem specNorm_exp_smul_le_of_resolvent_circle {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) {t : ℝ} (ht : 0 ≤ t)
    (hres : ∀ z ∈ sphere c r, specNorm (matrixResolvent A z) ≤ M) :
    specNorm (NormedSpace.exp (t • A)) ≤ r * M * Real.exp (t * (c.re + r)) := by
  rw [← two_pi_i_inv_smul_circleIntegral_matrixResolvent_exp hV hAV hr hball t]
  have hmain : specNorm ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
      Complex.exp ((t : ℂ) * z) • matrixResolvent A z) ≤
      r * (M * Real.exp (t * (c.re + r))) := by
    refine specNorm_two_pi_i_inv_smul_circleIntegral_le
      (F := fun z => Complex.exp ((t : ℂ) * z) • matrixResolvent A z) (c := c) (r := r)
      hr.le (C := M * Real.exp (t * (c.re + r))) (fun z hz => ?_)
    rw [specNorm_eq_norm, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul, mul_comm M]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hres z hz) (specNorm_nonneg _)
      (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (re_le_of_mem_sphere hz) ht
  simpa only [mul_assoc] using hmain

/-! ### The polynomial bound -/

/-- **Polynomial bound from a resolvent circle.** For a complex square matrix diagonalised by an
invertible $\mathbf{V}$ with diagonal $\mathbf{d}$ in the open disk of a circle of radius
$r > 0$ around $c$: if the resolvent is at most $M$ on the circle and the polynomial $p$ is at
most $B$ there, then
$$\|p(\mathbf{A})\|_2 \le r\,M\,B .$$
This is the estimate behind polynomial approximation of a nonnormal matrix: the quality of the
approximant is measured on the contour, and the resolvent along it is what a pseudospectral margin
controls.
Using [Higham2008, Definition 1.11] as background, we estimate via the
contour identity of `NLAlib.two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval`.
Result: polynomial-bound-from-resolvent-circle -/
theorem specNorm_aeval_le_of_resolvent_circle {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r M B : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r)
    (hres : ∀ z ∈ sphere c r, specNorm (matrixResolvent A z) ≤ M)
    {p : ℂ[X]} (hp : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    specNorm (Polynomial.aeval A p) ≤ r * M * B := by
  rw [← two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval hV hAV hr hball p]
  have hmain : specNorm ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
      p.eval z • matrixResolvent A z) ≤ r * (M * B) := by
    refine specNorm_two_pi_i_inv_smul_circleIntegral_le
      (F := fun z => p.eval z • matrixResolvent A z) (c := c) (r := r)
      hr.le (C := M * B) (fun z hz => ?_)
    have hB : 0 ≤ B := (norm_nonneg (p.eval (c + (r : ℂ)))).trans
      (hp (c + (r : ℂ)) (mem_sphere_add_ofReal c hr.le))
    rw [specNorm_eq_norm, norm_smul, mul_comm M]
    exact mul_le_mul (hp z hz) (hres z hz) (specNorm_nonneg _) hB
  simpa only [mul_assoc] using hmain

/-! ### The pseudospectral form -/

/-- **Semigroup bound from a pseudospectral margin.** If the least singular value of the shifted
matrix exceeds $\varepsilon > 0$ on a circle of radius $r > 0$ around $c$ whose open disk contains
the diagonal entries of a diagonalisation, then for $t \ge 0$
$$\|e^{t\mathbf{A}}\|_2 \le \frac{r}{\varepsilon}\,e^{t(\operatorname{Re}c + r)} .$$
The pseudospectral margin costs the transient factor $r/\varepsilon$. The index `k` of the least
singular value satisfies `k + 1 = |n|`.
[TrefethenEmbree2005, §15, transient bounds from pseudospectra]; proved here by combining
`NLAlib.specNorm_matrixResolvent_lt_inv_of_singularValues_lt` with
`NLAlib.specNorm_exp_smul_le_of_resolvent_circle`.
Result: semigroup-bound-from-pseudospectral-circle -/
theorem specNorm_exp_smul_le_of_pseudospectral_circle {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) {k : ℕ} (hk : k + 1 = Fintype.card n) (hε : 0 < ε)
    (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k) {t : ℝ} (ht : 0 ≤ t) :
    specNorm (NormedSpace.exp (t • A)) ≤ r * ε⁻¹ * Real.exp (t * (c.re + r)) :=
  specNorm_exp_smul_le_of_resolvent_circle hV hAV hr hball ht
    (fun z hz => (specNorm_matrixResolvent_lt_inv_of_singularValues_lt hk hε (hmargin z hz)).le)

/-- **Polynomial bound from a pseudospectral margin.** Suppose the open disk of radius
$r>0$ about $c$ contains all entries of the diagonal of a diagonalisation of $\mathbf{A}$.
If $\sigma_{\min}(z\mathbf{I}-\mathbf{A})>\varepsilon>0$ and $\lvert p(z)\rvert\le B$ on the
boundary, then the polynomial $p$ satisfies $\|p(\mathbf{A})\|_2 \le (r/\varepsilon) B$.
We use the resolvent criterion [TrefethenEmbree2005, §2] and combine
`NLAlib.specNorm_matrixResolvent_lt_inv_of_singularValues_lt` with
`NLAlib.specNorm_aeval_le_of_resolvent_circle`.
Result: polynomial-bound-from-pseudospectral-circle -/
theorem specNorm_aeval_le_of_pseudospectral_circle {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) {k : ℕ} (hk : k + 1 = Fintype.card n) (hε : 0 < ε)
    (hmargin : ∀ z ∈ sphere c r, ε < singularValues (z • 1 - A) k) {p : ℂ[X]}
    {B : ℝ} (hp : ∀ z ∈ sphere c r, ‖p.eval z‖ ≤ B) :
    specNorm (Polynomial.aeval A p) ≤ r * ε⁻¹ * B :=
  specNorm_aeval_le_of_resolvent_circle hV hAV hr hball
    (fun z hz => (specNorm_matrixResolvent_lt_inv_of_singularValues_lt hk hε (hmargin z hz)).le) hp

end NLAlib
