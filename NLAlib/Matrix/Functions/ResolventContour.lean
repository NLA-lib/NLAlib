/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import NLAlib.Matrix.Norms.Spectral
public import NLAlib.Matrix.Spectral.Diagonalizable

/-!
# The resolvent on a circle contour

The resolvent $(\mathbf{s}\mathbf{I} - \mathbf{A})^{-1}$ of a complex square matrix, and its
Cauchy integral over a positively oriented circle that encloses the spectrum. On such a circle a
diagonalised resolvent is a diagonal resolvent conjugated by the eigenvector matrix, so the
matrix Cauchy integral is a family of scalar ones: a polynomial in $\mathbf{A}$ and the
exponential of $\mathbf{A}$ are recovered from the integral of the resolvent against the same
scalar function, and the length of the circle together with a bound on the integrand bounds the
integral.

The circle is the contour Mathlib supports: it is `circleIntegral`, its length is $2\pi r$ and
`circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const` is the length bound. A
general positively oriented contour supplies the same two inputs, the integral identity and the
length bound; `NLAlib.specNorm_le_of_two_pi_i_inv_smul_circleIntegral` is the step that consumes
them and nothing below it inspects the contour.

## Main definitions

* `NLAlib.matrixResolvent`: $(\mathbf{s}\mathbf{I} - \mathbf{A})^{-1}$, total, zero at a
  singular shift.
* `NLAlib.IsResolventEnclosingCircle`: a circle of positive radius containing the spectrum.

## Main results

* `NLAlib.circleIntegral_apply`: the circle integral of a matrix-valued function, entrywise.
* `NLAlib.continuousOn_smul_conj_diagonal`: a scalar multiple of a conjugated diagonal family is
  continuous on the circle.
* `NLAlib.circleIntegral_smul_mul_diagonal_mul_inv`: the eigenvector matrix passes through the
  circle integral.
* `NLAlib.two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval`: the resolvent integral of a
  polynomial is the polynomial of the matrix.
* `NLAlib.two_pi_i_inv_smul_circleIntegral_matrixResolvent_exp`: the resolvent integral of the
  exponential is the exponential of the matrix.
* `NLAlib.specNorm_two_pi_i_inv_smul_circleIntegral_le`: the normalised circle integral is
  bounded by the radius times the bound on the integrand.
* `NLAlib.specNorm_le_of_two_pi_i_inv_smul_circleIntegral`: the abstract contour step.
-/

@[expose] public section

open MeasureTheory Metric Real Set Polynomial
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The resolvent -/

/-- The **resolvent** of a complex square matrix at a shift:
$\mathbf{R}(\mathbf{s}) = (\mathbf{s}\mathbf{I} - \mathbf{A})^{-1}$. It is total, so it is the
zero matrix at a shift in the spectrum, where the shifted matrix is singular. -/
noncomputable def matrixResolvent (A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (z • 1 - A)⁻¹

/-- `matrixResolvent` is the shifted inverse. -/
theorem matrixResolvent_def (A : Matrix n n ℂ) (z : ℂ) :
    matrixResolvent A z = (z • 1 - A)⁻¹ := rfl

/-- Off the spectrum the resolvent is a left inverse of the shifted matrix. -/
theorem matrixResolvent_mul_sub_of_notMem_spectrum (A : Matrix n n ℂ) {z : ℂ}
    (hz : z ∉ spectrum ℂ A) : matrixResolvent A z * (z • 1 - A) = 1 := by
  have h : IsUnit (z • 1 - A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hz
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

/-- A circle of positive radius containing the spectrum: the contour hypotheses of every
integral identity in this file, as one predicate. -/
def IsResolventEnclosingCircle (A : Matrix n n ℂ) (c : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ z ∈ spectrum ℂ A, z ∈ ball c r

/-- A circle enclosing the spectrum has positive radius. -/
theorem IsResolventEnclosingCircle.radius_pos {A : Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (h : IsResolventEnclosingCircle A c r) : 0 < r := h.1

/-- Every spectral point of an enclosed matrix lies in the open disk. -/
theorem IsResolventEnclosingCircle.mem_ball {A : Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (h : IsResolventEnclosingCircle A c r) {z : ℂ} (hz : z ∈ spectrum ℂ A) : z ∈ ball c r :=
  h.2 z hz

/-! ### Entrywise circle integrals -/

/-- The continuous linear functional reading one entry of a complex matrix. -/
noncomputable def entryCLM (i j : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }

/-- Every entry of the circle integral of a matrix-valued function is the circle integral of that
entry, so a matrix Cauchy integral may be computed entrywise. -/
theorem circleIntegral_apply {F : ℂ → Matrix n n ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hF : ContinuousOn F (sphere c r)) (i j : n) :
    (∮ z in C(c, r), F z) i j = ∮ z in C(c, r), F z i j := by
  have hFc : ContinuousOn (fun θ : ℝ => F (circleMap c r θ)) (uIcc 0 (2 * π)) :=
    hF.comp' (continuous_circleMap c r).continuousOn
      (fun θ _ => circleMap_mem_sphere c hr θ)
  have hderiv : Continuous fun θ : ℝ => deriv (circleMap c r) θ := by
    have h : deriv (circleMap c r) = fun θ => circleMap 0 r θ * Complex.I := by
      funext θ; exact deriv_circleMap c r θ
    rw [h]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hcont : ContinuousOn (fun θ : ℝ => deriv (circleMap c r) θ • F (circleMap c r θ))
      (uIcc 0 (2 * π)) := hderiv.continuousOn.smul hFc
  have h1 : (∮ z in C(c, r), F z) i j
      = ∫ θ in (0:ℝ)..2 * π, deriv (circleMap c r) θ • F (circleMap c r θ) i j := by
    have hstep : (∮ z in C(c, r), F z) i j
        = entryCLM i j
          (∫ θ in (0:ℝ)..2 * π, deriv (circleMap c r) θ • F (circleMap c r θ)) := by
      rw [circleIntegral]; rfl
    rw [hstep, ← (entryCLM i j).intervalIntegral_comp_comm
      (ContinuousOn.intervalIntegrable (μ := volume) hcont)]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [entryCLM]
    rfl
  rw [h1, circleIntegral]

/-! ### Integrating a conjugated diagonal family -/

/-- The diagonal of a vector, as a continuous linear map. -/
noncomputable def diagonalCLM : (n → ℂ) →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.diagonal v
      map_add' := by intro a b; exact (Matrix.diagonal_add a b).symm
      map_smul' := by intro a b; exact Matrix.diagonal_smul a b }

/-- Multiplication by a scalar, as a continuous linear map into the matrices; it writes
$a\mathbf{M}$ as the matrix product $(a\mathbf{I})\mathbf{M}$, which avoids the scalar and matrix
actions of the normed-algebra instance when continuity is needed. -/
noncomputable def smulOneCLM : ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => a • (1 : Matrix n n ℂ)
      map_add' := by intro a b; rw [add_smul]
      map_smul' := by intro a b; rw [smul_assoc]; rfl }

/-- The scalar multiple of the identity is the scalar action. -/
theorem smulOneCLM_mul (a : ℂ) (M : Matrix n n ℂ) : a • M = smulOneCLM a * M := by
  change a • M = (a • (1 : Matrix n n ℂ)) * M
  rw [Matrix.smul_mul, Matrix.one_mul]

/-- A conjugated diagonal family is continuous on the circle. -/
theorem continuousOn_conj_diagonal {g : ℂ → n → ℂ} {V : Matrix n n ℂ} {c : ℂ} {r : ℝ}
    (hg : ∀ i, ContinuousOn (fun z => g z i) (sphere c r)) :
    ContinuousOn (fun z => V * Matrix.diagonal (g z) * V⁻¹) (sphere c r) := by
  have hdiag : ContinuousOn (fun z : ℂ => Matrix.diagonal (g z)) (sphere c r) :=
    diagonalCLM.continuous.comp_continuousOn (continuousOn_pi.mpr hg)
  have hV : ContinuousOn (fun _ : ℂ => V) (sphere c r) := continuousOn_const
  have hVi : ContinuousOn (fun _ : ℂ => V⁻¹) (sphere c r) := continuousOn_const
  exact ContinuousOn.mul (ContinuousOn.mul hV hdiag) hVi

/-- A scalar multiple of a conjugated diagonal family is continuous on the circle. -/
theorem continuousOn_smul_conj_diagonal {f : ℂ → ℂ} {g : ℂ → n → ℂ} {V : Matrix n n ℂ}
    {c : ℂ} {r : ℝ} (hf : ContinuousOn f (sphere c r))
    (hg : ∀ i, ContinuousOn (fun z => g z i) (sphere c r)) :
    ContinuousOn (fun z => f z • (V * Matrix.diagonal (g z) * V⁻¹)) (sphere c r) := by
  refine ContinuousOn.congr ?_ (fun z _ => smulOneCLM_mul (f z) _)
  exact ContinuousOn.mul (smulOneCLM.continuous.comp_continuousOn hf)
    (continuousOn_conj_diagonal hg)

/-- Entries of a conjugated diagonal matrix:
$(\mathbf{V}\operatorname{diag}(\mathbf{v})\mathbf{V}^{-1})_{ij} =
\sum_k \mathbf{V}_{ik}\mathbf{v}_k\mathbf{V}^{-1}_{kj}$. -/
theorem mul_diagonal_mul_inv_apply (V : Matrix n n ℂ) (v : n → ℂ) (i j : n) :
    (V * Matrix.diagonal v * V⁻¹) i j = ∑ k, V i k * v k * V⁻¹ k j := by
  have hbase : ∀ k : n, (V * Matrix.diagonal v) i k = V i k * v k := by
    intro k
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single k ?_ ?_).trans ?_
    · intro b _ hb; rw [Matrix.diagonal_apply_ne _ hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
    · rw [Matrix.diagonal_apply_eq]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [hbase]

/-- The entries of a scalar multiple of a conjugated diagonal family, as a sum of scalar
integrands that do not depend on the diagonal values outside their index. -/
theorem smul_conj_diagonal_apply (f : ℂ → ℂ) (g : ℂ → n → ℂ) (V : Matrix n n ℂ) (i j : n)
    (z : ℂ) :
    (f z • (V * Matrix.diagonal (g z) * V⁻¹)) i j
      = ∑ k, (V i k * V⁻¹ k j) * (f z * g z k) := by
  rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal_mul_inv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A circle integral of a scalar multiple of a conjugated diagonal family is the conjugated
diagonal of the scalar circle integrals: the eigenvector matrix passes through the integral. -/
theorem circleIntegral_smul_mul_diagonal_mul_inv {f : ℂ → ℂ} {g : ℂ → n → ℂ}
    {V : Matrix n n ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere c r)) (hg : ∀ i, ContinuousOn (fun z => g z i) (sphere c r)) :
    (∮ z in C(c, r), f z • (V * Matrix.diagonal (g z) * V⁻¹))
      = V * Matrix.diagonal (fun i => ∮ z in C(c, r), f z * g z i) * V⁻¹ := by
  have hcont := continuousOn_smul_conj_diagonal (V := V) hf hg
  apply Matrix.ext
  intro i j
  have h1 := circleIntegral_apply (F := fun z => f z • (V * Matrix.diagonal (g z) * V⁻¹))
    (c := c) (r := r) hr hcont i j
  rw [h1]
  rw [circleIntegral.integral_congr hr (fun z _ => smul_conj_diagonal_apply f g V i j z)]
  rw [circleIntegral.integral_fun_sum (s := Finset.univ)
    (f := fun k z => (V i k * V⁻¹ k j) * (f z * g z k)) (fun k _ =>
      ContinuousOn.circleIntegrable hr (continuousOn_const.mul (hf.mul (hg k))))]
  rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) =>
    circleIntegral.integral_const_mul (V i k * V⁻¹ k j) (fun z => f z * g z k) c r)]
  rw [mul_diagonal_mul_inv_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### Length control -/

/-- Length control on a circle: the normalised circle integral of a matrix-valued function
that is bounded by $C$ on the circle of radius $r$ is bounded by $rC$: the length $2\pi r$ of the
circle divided by $2\pi$. -/
theorem specNorm_two_pi_i_inv_smul_circleIntegral_le {F : ℂ → Matrix n n ℂ} {c : ℂ} {r C : ℝ}
    (hr : 0 ≤ r) (hF : ∀ z ∈ sphere c r, specNorm (F z) ≤ C) :
    specNorm ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), F z) ≤ r * C := by
  rw [specNorm_eq_norm]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (C := C) hr hF

/-- The abstract contour step: a matrix that is the normalised circle integral of an
integrand bounded by $C$ on the circle of radius $r$ has norm at most $rC$. The contour enters
only through the two hypotheses: a positively oriented contour of length $L$ with the same
integrand bound gives $LC/(2\pi)$ by the same argument, so this is where a general contour
replaces the circle. -/
theorem specNorm_le_of_two_pi_i_inv_smul_circleIntegral {X : Matrix n n ℂ}
    {F : ℂ → Matrix n n ℂ} {c : ℂ} {r C : ℝ} (hr : 0 ≤ r)
    (hX : X = (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), F z)
    (hF : ∀ z ∈ sphere c r, specNorm (F z) ≤ C) : specNorm X ≤ r * C := by
  rw [hX]
  exact specNorm_two_pi_i_inv_smul_circleIntegral_le hr hF

/-! ### The resolvent of a diagonalised matrix -/

/-- The resolvent of a diagonalised matrix is the conjugated diagonal resolvent. -/
theorem matrixResolvent_eq_mul_diagonal_mul_inv {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {z : ℂ} (hz : ∀ i, z ≠ d i) :
    matrixResolvent A z = V * Matrix.diagonal (fun i => (z - d i)⁻¹) * V⁻¹ := by
  have h := inv_smul_one_sub_pow_eq_mul_diagonal_mul_inv (H := A) (V := V) (d := d) hV hAV
    (s := z) hz 1
  simpa only [pow_one, matrixResolvent_def] using h

/-- A circle enclosing the spectrum of a diagonalised matrix contains its diagonal. -/
theorem mem_ball_of_mul_eq_mul_diagonal {A V : Matrix n n ℂ} {d : n → ℂ} {c : ℂ} {r : ℝ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) (h : IsResolventEnclosingCircle A c r)
    (i : n) : d i ∈ ball c r := by
  have hspec : d i ∈ spectrum ℂ A := by
    have hlist := isEigenvalueListing_of_mul_eq_mul_diagonal (K := ℂ)
      ((Matrix.isUnit_iff_isUnit_det V).mp hV) hAV
    rw [hlist.spectrum_eq_range]
    exact Set.mem_range_self i
  exact h.2 _ hspec

/-- **The contour hypotheses from the library interfaces.** A diagonalisable matrix and a circle
enclosing its spectrum give an eigenvector matrix and a diagonal whose entries lie in the disk, the
two hypotheses the contour identities take. This is the bridge from `NLAlib.IsDiagonalizable` and
`NLAlib.IsResolventEnclosingCircle` to the form in which the identities are stated.
No printed source.
Result: diagonalisation-on-enclosing-circle -/
theorem exists_isUnit_mul_diagonal_mul_inv_of_isResolventEnclosingCircle {A : Matrix n n ℂ}
    {c : ℂ} {r : ℝ} (hA : IsDiagonalizable A) (h : IsResolventEnclosingCircle A c r) :
    ∃ (V : Matrix n n ℂ) (d : n → ℂ), IsUnit V ∧ A * V = V * Matrix.diagonal d ∧
      ∀ i, d i ∈ ball c r := by
  obtain ⟨V, d, hdet, hAV⟩ := hA
  have hV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hdet
  exact ⟨V, d, hV, hAV, fun i => mem_ball_of_mul_eq_mul_diagonal hV hAV h i⟩


/-! ### Scalar Cauchy integrals -/

/-- Scalar Cauchy integral of a polynomial: on a circle of positive radius enclosing $w$, the
normalised integral of $p$ against $(z - w)^{-1}$ is $p(w)$. -/
theorem two_pi_i_inv_mul_circleIntegral_polynomial_mul_sub_inv (p : ℂ[X]) {c w : ℂ} {r : ℝ}
    (hw : w ∈ ball c r) :
    (2 * π * Complex.I : ℂ)⁻¹ * ∮ z in C(c, r), p.eval z * (z - w)⁻¹ = p.eval w := by
  have hw0 : (0 : ℝ) ≤ r := (dist_nonneg.trans_lt hw).le
  rw [circleIntegral.integral_congr (f := fun z => p.eval z * (z - w)⁻¹)
    (g := fun z => (z - w)⁻¹ * p.eval z) hw0 (fun z _ => mul_comm _ _)]
  exact DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (f := fun z => p.eval z) ((Polynomial.differentiable p).diffContOnCl) hw

/-- Scalar Cauchy integral of an exponential: on a circle of positive radius enclosing $w$,
the normalised integral of $z \mapsto e^{tz}$ against $(z - w)^{-1}$ is $e^{tw}$. -/
theorem two_pi_i_inv_mul_circleIntegral_exp_mul_sub_inv (t : ℝ) {c w : ℂ} {r : ℝ}
    (hw : w ∈ ball c r) :
    (2 * π * Complex.I : ℂ)⁻¹ * ∮ z in C(c, r), Complex.exp ((t : ℂ) * z) * (z - w)⁻¹
      = Complex.exp ((t : ℂ) * w) := by
  have hw0 : (0 : ℝ) ≤ r := (dist_nonneg.trans_lt hw).le
  have hdiff : Differentiable ℂ fun z : ℂ => Complex.exp ((t : ℂ) * z) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul (t : ℂ))
  rw [circleIntegral.integral_congr
    (f := fun z : ℂ => Complex.exp ((t : ℂ) * z) * (z - w)⁻¹)
    (g := fun z : ℂ => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) hw0 (fun z _ => mul_comm _ _)]
  exact DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (f := fun z : ℂ => Complex.exp ((t : ℂ) * z)) hdiff.diffContOnCl hw

/-! ### The contour identities -/

/-- A point of the circle is not a point of the open disk. -/
theorem ne_of_mem_sphere_of_mem_ball {z w c : ℂ} {r : ℝ} (hz : z ∈ sphere c r)
    (hw : w ∈ ball c r) : z ≠ w := by
  intro h
  rw [h] at hz
  have h1 : dist w c = r := by simpa only [mem_sphere] using hz
  have h2 : dist w c < r := by simpa only [mem_ball] using hw
  linarith

/-- The scalar multiple of a conjugated diagonal matrix is the conjugated diagonal of the scaled
diagonal. -/
theorem smul_mul_diagonal_mul_inv (a : ℂ) (V : Matrix n n ℂ) (v : n → ℂ) :
    a • (V * Matrix.diagonal v * V⁻¹) = V * Matrix.diagonal (fun i => a * v i) * V⁻¹ := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal_mul_inv_apply, mul_diagonal_mul_inv_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A real multiple of a conjugated diagonal matrix is the conjugated diagonal of the scaled
diagonal. -/
theorem real_smul_mul_mul_inv (t : ℝ) (V D : Matrix n n ℂ) :
    t • (V * D * V⁻¹) = V * (t • D) * V⁻¹ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]

/-- **Polynomial through the resolvent contour.** For a complex square matrix diagonalised by an
invertible $\mathbf{V}$ with diagonal $\mathbf{d}$ all of whose entries lie in the open disk of a
circle of positive radius $r$, the normalised circle integral of the polynomial $p$ against the
resolvent is the polynomial in the matrix:
$$\frac{1}{2\pi i}\oint_{\lvert z - c\rvert = r}
p(z)(z\mathbf{I} - \mathbf{A})^{-1}dz
= p(\mathbf{A}).$$
The circle is positively oriented and its radius is the length control of
`NLAlib.specNorm_two_pi_i_inv_smul_circleIntegral_le`.
We derive the formula of [Higham2008, Definition 1.11 and Theorem 1.12] here
from the diagonalised resolvent and the scalar Cauchy integral formula.
Result: resolvent-contour-polynomial -/
theorem two_pi_i_inv_smul_circleIntegral_matrixResolvent_aeval {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) (p : ℂ[X]) :
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), p.eval z • matrixResolvent A z
      = Polynomial.aeval A p := by
  have hres : ∀ z ∈ sphere c r, matrixResolvent A z =
      V * Matrix.diagonal (fun i => (z - d i)⁻¹) * V⁻¹ := by
    intro z hz
    exact matrixResolvent_eq_mul_diagonal_mul_inv hV hAV
      (fun i => ne_of_mem_sphere_of_mem_ball hz (hball i))
  have hf : ContinuousOn (fun z : ℂ => p.eval z) (sphere c r) :=
    (Polynomial.differentiable p).continuous.continuousOn
  have hg : ∀ i, ContinuousOn (fun z : ℂ => (z - d i)⁻¹) (sphere c r) := by
    intro i
    exact (continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_sphere_of_mem_ball hz (hball i)))
  have hfun : (fun i => (2 * π * Complex.I : ℂ)⁻¹ *
        ∮ z in C(c, r), p.eval z * (z - d i)⁻¹) = fun i => p.eval (d i) := by
    funext i
    exact two_pi_i_inv_mul_circleIntegral_polynomial_mul_sub_inv p (hball i)
  calc (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), p.eval z • matrixResolvent A z
      = (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), p.eval z • (V * Matrix.diagonal (fun i => (z - d i)⁻¹) * V⁻¹) := by
        rw [circleIntegral.integral_congr hr.le (fun z hz => by rw [hres z hz])]
    _ = (2 * π * Complex.I : ℂ)⁻¹ • (V * Matrix.diagonal
          (fun i => ∮ z in C(c, r), p.eval z * (z - d i)⁻¹) * V⁻¹) := by
        rw [circleIntegral_smul_mul_diagonal_mul_inv hr.le hf hg]
    _ = V * Matrix.diagonal (fun i => p.eval (d i)) * V⁻¹ := by
        rw [smul_mul_diagonal_mul_inv, hfun]
    _ = Polynomial.aeval A p := by
        rw [aeval_eq_mul_diagonal_mul_inv hV hAV p]

/-- The exponential of a diagonalised matrix, in its eigenbasis. -/
theorem exp_smul_eq_mul_diagonal_mul_inv {A V : Matrix n n ℂ} {d : n → ℂ} (hV : IsUnit V)
    (hAV : A * V = V * Matrix.diagonal d) (t : ℝ) :
    NormedSpace.exp (t • A) = V * Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * d i)) * V⁻¹ := by
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hM : V * Matrix.diagonal d * V⁻¹ = A := by
    rw [← hAV, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hdet, Matrix.mul_one]
  have hD : (t : ℝ) • Matrix.diagonal d = Matrix.diagonal (fun i => (t : ℂ) * d i) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst h
      rw [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Complex.real_smul]
    · rw [Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h,
        smul_zero]
  calc NormedSpace.exp (t • A)
      = NormedSpace.exp (t • (V * Matrix.diagonal d * V⁻¹)) := by rw [hM]
    _ = NormedSpace.exp (V * (t • Matrix.diagonal d) * V⁻¹) := by rw [real_smul_mul_mul_inv]
    _ = V * NormedSpace.exp (t • Matrix.diagonal d) * V⁻¹ := Matrix.exp_conj V _ hV
    _ = V * Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * d i)) * V⁻¹ := by
        rw [hD, Matrix.exp_diagonal]
        simp only [Pi.exp_def, Complex.exp_eq_exp_ℂ]

/-- **Exponential through the resolvent contour.** For a complex square matrix diagonalised by an
invertible $\mathbf{V}$ with diagonal $\mathbf{d}$ all of whose entries lie in the open disk of a
circle of positive radius $r$, and for a real time $t$, the normalised circle integral of
$z \mapsto e^{tz}$ against the resolvent is the exponential of the matrix:
$$\frac{1}{2\pi i}\oint_{\lvert z - c\rvert = r}
e^{tz}(z\mathbf{I} - \mathbf{A})^{-1}dz
= e^{t\mathbf{A}}.$$
The circle is positively oriented and its radius is the length control of
`NLAlib.specNorm_two_pi_i_inv_smul_circleIntegral_le`.
We derive the formula of [Higham2008, Definition 1.11 and Theorem 1.12] here
from the diagonalised resolvent and the scalar Cauchy integral formula.
Result: resolvent-contour-exponential -/
theorem two_pi_i_inv_smul_circleIntegral_matrixResolvent_exp {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ i, d i ∈ ball c r) (t : ℝ) :
    (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), Complex.exp ((t : ℂ) * z) • matrixResolvent A z
      = NormedSpace.exp (t • A) := by
  have hres : ∀ z ∈ sphere c r, matrixResolvent A z =
      V * Matrix.diagonal (fun i => (z - d i)⁻¹) * V⁻¹ := by
    intro z hz
    exact matrixResolvent_eq_mul_diagonal_mul_inv hV hAV
      (fun i => ne_of_mem_sphere_of_mem_ball hz (hball i))
  have hf : ContinuousOn (fun z : ℂ => Complex.exp ((t : ℂ) * z)) (sphere c r) :=
    (continuous_const.mul continuous_id).cexp.continuousOn
  have hg : ∀ i, ContinuousOn (fun z : ℂ => (z - d i)⁻¹) (sphere c r) := by
    intro i
    exact (continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_sphere_of_mem_ball hz (hball i)))
  have hfun : (fun i => (2 * π * Complex.I : ℂ)⁻¹ *
        ∮ z in C(c, r), Complex.exp ((t : ℂ) * z) * (z - d i)⁻¹)
      = fun i => Complex.exp ((t : ℂ) * d i) := by
    funext i
    exact two_pi_i_inv_mul_circleIntegral_exp_mul_sub_inv t (hball i)
  calc (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), Complex.exp ((t : ℂ) * z) • matrixResolvent A z
      = (2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), Complex.exp ((t : ℂ) * z) •
          (V * Matrix.diagonal (fun i => (z - d i)⁻¹) * V⁻¹) := by
        rw [circleIntegral.integral_congr hr.le (fun z hz => by rw [hres z hz])]
    _ = (2 * π * Complex.I : ℂ)⁻¹ • (V * Matrix.diagonal
          (fun i => ∮ z in C(c, r), Complex.exp ((t : ℂ) * z) * (z - d i)⁻¹) * V⁻¹) := by
        rw [circleIntegral_smul_mul_diagonal_mul_inv hr.le hf hg]
    _ = V * Matrix.diagonal (fun i => Complex.exp ((t : ℂ) * d i)) * V⁻¹ := by
        rw [smul_mul_diagonal_mul_inv, hfun]
    _ = NormedSpace.exp (t • A) := by
        rw [exp_smul_eq_mul_diagonal_mul_inv hV hAV t]

end NLAlib
