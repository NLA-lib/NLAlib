/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.HermitianCalculus
public import NLAlib.Matrix.Spectral.LyapunovAdiCertificate

/-!
# Convergence of the ADI iteration for Hermitian negative definite matrices

For Hermitian $\mathbf{A}$ whose spectrum lies in a spectral interval
$[-b,-a]$ with $0<a\le b$ and a shift $p>0$, the Cayley transform is a function of $\mathbf{A}$
whose eigenvalues are the scalar factors $(\lambda+p)/(\lambda-p)$, so its spectral norm is at
most the maximum of the scalar factor at the ends of the interval,
$$\|\mathbf{C}_p\|_2\le\max\left\{\left\lvert\frac{p-a}{p+a}\right\rvert,
\left\lvert\frac{p-b}{p+b}\right\rvert\right\}.$$
The Cayley product of `k` shifts is bounded by the product of those ratios, and the residual of
the `k`-th iterate by the square of that product times $\|\mathbf{B}\mathbf{B}^{\mathsf{H}}\|_2$.
With the geometric mean shift $p=\sqrt{ab}$ both endpoints give the same ratio
$(\sqrt{b}-\sqrt{a})/(\sqrt{b}+\sqrt{a})$.

Two forms are given for each estimate. The abstract one takes the per-shift contraction as a
hypothesis, which is the interface for a contraction obtained by other means; the `_of_spectrum`
one derives it from the spectral interval through the functional calculus
`Matrix.IsHermitian.specNorm_cfc_le`, and needs nothing about the shifted matrices: a positive
shift cannot be an eigenvalue of a matrix whose spectrum lies in $[-b,-a]$ with $a>0$.

## Main results

* `NLAlib.abs_div_add_sub_le_adiContractionRatio`: the scalar endpoint bound.
* `Matrix.IsHermitian.adiCayley_eq_cfc`:
  for Hermitian `A` the Cayley transform is the continuous functional
  calculus of the scalar factor.
* `NLAlib.specNorm_adiCayleyProduct_le`: the product contraction estimate.
* `NLAlib.specNorm_lyapunovResidual_adiIterate_le`: the residual of the `k`-th iterate.
* `Matrix.IsHermitian.isUnit_sub_smul_one_of_spectrum`
  , `NLAlib.AdiShift.ofSpectrum`: shifted invertibility,
  and the shift family, from a spectral interval.
* `Matrix.IsHermitian.specNorm_adiCayley_le_of_spectrum`:
  the per-shift contraction from the spectral
  interval, via `Matrix.IsHermitian.specNorm_cfc_le`.
* `NLAlib.specNorm_adiCayleyProduct_le_of_spectrum`,
  `NLAlib.specNorm_lyapunovResidual_adiIterate_le_of_spectrum`: convergence from spectral
  bounds alone.
* `NLAlib.matrixNorm_adiIterate_sub_le_of_spectrum`,
  `NLAlib.specNorm_adiIterate_sub_le_of_spectrum`: the a priori error of the iterate in every
  unitarily invariant norm, and in the spectral norm.
* `NLAlib.adiContractionRatio_geometricMean`, `NLAlib.specNorm_adiIterate_sub_le_geometricMean`:
  the geometric mean shift and its exponentiated error bound.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The **per-shift ADI contraction ratio** of a spectral interval: the largest modulus the Cayley
factor $(\lambda+p)/(\lambda-p)$ takes at the two ends of $[a,b]$ when $p$ differs from
both endpoints. The spectral bounds use negative endpoints and a positive shift.
No printed source. -/
noncomputable def adiContractionRatio (a b p : ℝ) : ℝ :=
  max |(a + p) / (a - p)| |(b + p) / (b - p)|

/-- The contraction ratio is nonnegative. -/
theorem adiContractionRatio_nonneg (a b p : ℝ) : 0 ≤ adiContractionRatio a b p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- The scalar endpoint bound. On a spectral interval $[a,b]$ strictly left of a positive shift
$p$, the modulus of the Cayley factor is largest at one of the two ends:
$$\left\lvert\frac{x+p}{x-p}\right\rvert\le\max\left\{\left\lvert\frac{a+p}{a-p}\right\rvert,
\left\lvert\frac{b+p}{b-p}\right\rvert\right\}\qquad(a\le x\le b<p,\ p>0).$$
No printed source. -/
theorem abs_div_add_sub_le_adiContractionRatio {a b x p : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hb : b < p) (hp : 0 < p) :
    |(x + p) / (x - p)| ≤ adiContractionRatio a b p := by
  have hxp : x < p := lt_of_le_of_lt hxb hb
  have h1 : (a + p) / (p - a) ≤ (x + p) / (p - x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : (x + p) / (p - x) ≤ (b + p) / (p - b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have ex : (x + p) / (x - p) = -((x + p) / (p - x)) := by
    rw [← neg_sub p x, div_neg]
  have ea : (a + p) / (a - p) = -((a + p) / (p - a)) := by
    rw [← neg_sub p a, div_neg]
  have eb : (b + p) / (b - p) = -((b + p) / (p - b)) := by
    rw [← neg_sub p b, div_neg]
  rw [ex, abs_neg, adiContractionRatio, ea, eb, abs_neg, abs_neg]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hm := le_max_left |(a + p) / (p - a)| |(b + p) / (p - b)|
    linarith [neg_abs_le ((a + p) / (p - a))]
  · have hm := le_max_right |(a + p) / (p - a)| |(b + p) / (p - b)|
    linarith [le_abs_self ((b + p) / (p - b))]

/-- The **Cayley transform of a Hermitian matrix is a continuous functional calculus**: the real
scalar factor $(\lambda+p)/(\lambda-p)$ applied to the spectral interval, when the shift is not an
eigenvalue. No printed source. -/
theorem _root_.Matrix.IsHermitian.adiCayley_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) {p : ℝ}
    (hp : ∀ x ∈ spectrum ℝ A, x - p ≠ 0) :
    adiCayley A p = cfc (fun x : ℝ => (x + p) / (x - p)) A := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hcont1 : ContinuousOn (fun x : ℝ => x + p) (spectrum ℝ A) := by fun_prop
  have hcont2 : ContinuousOn (fun x : ℝ => (x - p)⁻¹) (spectrum ℝ A) :=
    ContinuousOn.inv₀ (by fun_prop) hp
  have h1 : cfc (fun x : ℝ => x + p) A = A + (p : 𝕜) • 1 := by
    rw [cfc_add (f := fun x : ℝ => x) (g := fun _ => p) (a := A) (by fun_prop) (by fun_prop),
      cfc_id' (R := ℝ) (a := A) hsa, cfc_const (r := p) (a := A),
      Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [show (fun x : ℝ => (x + p) / (x - p)) = (fun x => (x + p) * (x - p)⁻¹) from rfl]
  rw [cfc_mul (f := fun x : ℝ => x + p) (g := fun x => (x - p)⁻¹) (a := A) hcont1 hcont2,
    cfc_inv (f := fun x : ℝ => x - p) (a := A) hp, cfc_sub
    (f := fun x : ℝ => x) (g := fun _ => p) (a := A) (by fun_prop) (by fun_prop),
    cfc_id' (R := ℝ) (a := A) hsa, cfc_const (r := p) (a := A),
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := 𝕜), h1, adiCayley,
    Matrix.nonsing_inv_eq_ringInverse]

/-- The product contraction estimate, from a per-shift contraction hypothesis: the Cayley
product of `k` shifts is bounded by the product of the scalar ratios. No printed source. -/
theorem specNorm_adiCayleyProduct_le {A : Matrix n n 𝕜} (s : AdiShift A) {a b : ℝ}
    (hC : ∀ k, specNorm (adiCayley A (s.shift k)) ≤ adiContractionRatio a b (s.shift k))
    (k : ℕ) :
    specNorm (adiCayleyProduct A s k)
      ≤ ∏ i ∈ Finset.range k, adiContractionRatio a b (s.shift i) := by
  induction k with
  | zero => rw [adiCayleyProduct, Finset.prod_range_zero]; exact specNorm_one_le
  | succ k ih =>
    rw [adiCayleyProduct_succ]
    calc specNorm (adiCayley A (s.shift k) * adiCayleyProduct A s k)
        ≤ specNorm (adiCayley A (s.shift k)) * specNorm (adiCayleyProduct A s k) :=
          specNorm_mul_le _ _
      _ ≤ adiContractionRatio a b (s.shift k)
            * ∏ i ∈ Finset.range k, adiContractionRatio a b (s.shift i) :=
          mul_le_mul (hC k) ih (specNorm_nonneg _) (adiContractionRatio_nonneg a b (s.shift k))
      _ = ∏ i ∈ Finset.range (k + 1), adiContractionRatio a b (s.shift i) := by
          rw [Finset.prod_range_succ, mul_comm]

/-- The residual of the ADI iterate. After `k` sweeps the residual is bounded by the squared
product of the scalar ratios times the norm of $\mathbf{B}\mathbf{B}^{\mathsf{H}}$. No printed
source. -/
theorem specNorm_lyapunovResidual_adiIterate_le
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} (s : AdiShift A)
    {a b : ℝ} (hC : ∀ k, specNorm (adiCayley A (s.shift k)) ≤ adiContractionRatio a b (s.shift k))
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    specNorm (lyapunovResidual A (adiIterate A (B * Bᴴ) s k) (B * Bᴴ))
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio a b (s.shift i)) ^ 2
        * specNorm (B * Bᴴ) := by
  have hSle : specNorm (adiCayleyProduct A s k)
      ≤ ∏ i ∈ Finset.range k, adiContractionRatio a b (s.shift i) :=
    specNorm_adiCayleyProduct_le s hC k
  rw [lyapunovResidual_adiIterate s hX k]
  calc specNorm (adiCayleyProduct A s k * (B * Bᴴ) * (adiCayleyProduct A s k)ᴴ)
      ≤ specNorm (adiCayleyProduct A s k * (B * Bᴴ))
          * specNorm (adiCayleyProduct A s k)ᴴ := specNorm_mul_le _ _
    _ ≤ specNorm (adiCayleyProduct A s k) * specNorm (B * Bᴴ)
          * specNorm (adiCayleyProduct A s k)ᴴ :=
        mul_le_mul_of_nonneg_right (specNorm_mul_le _ _) (specNorm_nonneg _)
    _ = specNorm (adiCayleyProduct A s k) ^ 2 * specNorm (B * Bᴴ) := by
        rw [specNorm_conjTranspose]; ring
    _ ≤ (∏ i ∈ Finset.range k, adiContractionRatio a b (s.shift i)) ^ 2 * specNorm (B * Bᴴ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (specNorm_nonneg _) hSle 2)
          (specNorm_nonneg _)


/-! ### The per-shift contraction, with the spectral interval as the only hypothesis

The scalar endpoint bound of this file is what `Matrix.IsHermitian.specNorm_cfc_le` consumes: for
Hermitian `A` with real spectrum in `[-b, -a]` and any positive shift, the Cayley transform is a
continuous functional calculus and its spectral norm is at most the scalar factor at the ends of
the interval. The two convergence theorems of the section above then lose their contraction
hypothesis, and the shifted matrices of the sweep are invertible for free: the interval lies left
of `0`, so every positive shift is off the spectrum. -/

/-- Shifted invertibility from a spectral interval. If the real spectrum of a Hermitian `A`
lies in `[-b, -a]` with `a > 0`, then `A - p • 1` is invertible for every `p > 0`: a positive
shift is not an eigenvalue, `spectrum 𝕜 A` being the image of the real spectrum under
`RCLike.ofReal`. No printed source. -/
theorem _root_.Matrix.IsHermitian.isUnit_sub_smul_one_of_spectrum
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {b a p : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) :
    IsUnit (A - (p : 𝕜) • 1) := by
  have hmem : (p : 𝕜) ∉ spectrum 𝕜 A := by
    rw [hA.spectrum_eq_image_range]
    rintro ⟨x, ⟨i, rfl⟩, hxp⟩
    have hx : hA.eigenvalues i ∈ spectrum ℝ A := by
      rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    have h1 := hspec hx
    simp only [Set.mem_Icc] at h1
    have h2 : hA.eigenvalues i = p := RCLike.ofReal_inj.mp hxp
    linarith [h1.2]
  have hmem' : ¬¬ IsUnit (algebraMap 𝕜 (Matrix n n 𝕜) p - A) := hmem
  rw [Algebra.algebraMap_eq_smul_one] at hmem'
  have hunit : IsUnit ((p : 𝕜) • (1 : Matrix n n 𝕜) - A) := Classical.not_not.mp hmem'
  have h2 := hunit.neg
  rwa [neg_sub] at h2

/-- A shift family from a spectral interval. A positive sequence of shifts is admissible for a
Hermitian matrix whose real spectrum lies in `[-b, -a]`, `a > 0`: every shifted system is
invertible, by `Matrix.IsHermitian.isUnit_sub_smul_one_of_spectrum`. No printed source. -/
def AdiShift.ofSpectrum {A : Matrix n n 𝕜} (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) (p : ℕ → ℝ) (hp : ∀ k, 0 < p k) : AdiShift A where
  shift := p
  pos := hp
  isUnit k := Matrix.IsHermitian.isUnit_sub_smul_one_of_spectrum hA ha (hp k) hspec

/-- The per-shift contraction, from the spectral interval. For Hermitian `A` with real spectrum
in `[-b, -a]` (`0 < a`) and any positive shift `p`, the Cayley transform is contractive with the
ratio of the scalar factor at the ends of the interval:
$$\|\mathbf{C}_p\|_2\le\max\left\{\left\lvert\frac{p-a}{p+a}\right\rvert,
\left\lvert\frac{p-b}{p+b}\right\rvert\right\}
=\mathsf{adiContractionRatio}(-b,-a,p).$$
No printed source; the functional calculus bound is `Matrix.IsHermitian.specNorm_cfc_le`. -/
theorem _root_.Matrix.IsHermitian.specNorm_adiCayley_le_of_spectrum
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {b a p : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) :
    specNorm (adiCayley A p) ≤ adiContractionRatio (-b) (-a) p := by
  have hne : ∀ x ∈ spectrum ℝ A, x - p ≠ 0 := by
    intro x hx h0
    have h1 := hspec hx
    simp only [Set.mem_Icc] at h1
    linarith [h1.2]
  rw [Matrix.IsHermitian.adiCayley_eq_cfc hA hne]
  refine hA.specNorm_cfc_le (adiContractionRatio_nonneg (-b) (-a) p) ?_
  intro x hx
  have h1 := hspec hx
  simp only [Set.mem_Icc] at h1
  exact abs_div_add_sub_le_adiContractionRatio h1.1 h1.2 (by linarith [h1.2]) hp

/-- Product bound from the spectral interval. For Hermitian `A` with spectrum in
`[-b, -a]` and `a > 0`, the product of the first `k` scalar ratios bounds the spectral norm
of the Cayley product. No printed source. -/
theorem specNorm_adiCayleyProduct_le_of_spectrum {A : Matrix n n 𝕜} (s : AdiShift A)
    (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a) (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a))
    (k : ℕ) :
    specNorm (adiCayleyProduct A s k)
      ≤ ∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i) :=
  specNorm_adiCayleyProduct_le s
    (fun j => Matrix.IsHermitian.specNorm_adiCayley_le_of_spectrum hA ha (s.pos j) hspec) k

/-- The residual of the `k`-th ADI iterate, from the spectral interval: no contraction
hypothesis is left. No printed source. -/
theorem specNorm_lyapunovResidual_adiIterate_le_of_spectrum {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    specNorm (lyapunovResidual A (adiIterate A (B * Bᴴ) s k) (B * Bᴴ))
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
        * specNorm (B * Bᴴ) :=
  specNorm_lyapunovResidual_adiIterate_le s
    (fun j => Matrix.IsHermitian.specNorm_adiCayley_le_of_spectrum hA ha (s.pos j) hspec) hX k

/-- The a priori error of the `k`-th ADI iterate, in every unitarily invariant norm, for
Hermitian `A` with real spectrum in `[-b, -a]` (`0 < a`): the dissipativity margin of
`LyapunovAdiCertificate` is the negative of the right endpoint `-a`, and the factor is the squared
product of the scalar ratios. No printed source; composes the certificate with the residual bound
of this file. -/
theorem matrixNorm_adiIterate_sub_le_of_spectrum (Phi : SymmetricGauge) {A : Matrix n n 𝕜}
    {B : Matrix n m 𝕜} (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    Phi.matrixNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
        * Phi.matrixNorm (B * Bᴴ) / (2 * a) := by
  have hle : A ≤ (-a) • (1 : Matrix n n 𝕜) :=
    (hA.le_smul_one_iff_spectrum_subset_Iic (-a)).mpr (hspec.trans Set.Icc_subset_Iic_self)
  have hcoer : hermitianPart A ≤ (-a) • (1 : Matrix n n 𝕜) := by
    rw [hA.hermitianPart_eq]; exact hle
  have hC : ∀ j, specNorm (adiCayley A (s.shift j))
      ≤ adiContractionRatio (-b) (-a) (s.shift j) :=
    fun j => Matrix.IsHermitian.specNorm_adiCayley_le_of_spectrum hA ha (s.pos j) hspec
  have hcert := SymmetricGauge.matrixNorm_adiIterate_sub_le Phi ha hcoer s hX k
  have hSle := specNorm_adiCayleyProduct_le s hC k
  have hres : Phi.matrixNorm (adiCayleyProduct A s k * (B * Bᴴ) * (adiCayleyProduct A s k)ᴴ)
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
        * Phi.matrixNorm (B * Bᴴ) := by
    calc Phi.matrixNorm (adiCayleyProduct A s k * (B * Bᴴ) * (adiCayleyProduct A s k)ᴴ)
        ≤ Phi.matrixNorm (adiCayleyProduct A s k * (B * Bᴴ))
            * specNorm (adiCayleyProduct A s k)ᴴ :=
          Phi.matrixNorm_mul_le_mul_specNorm _ _
      _ ≤ (specNorm (adiCayleyProduct A s k) * Phi.matrixNorm (B * Bᴴ))
            * specNorm (adiCayleyProduct A s k)ᴴ :=
          mul_le_mul_of_nonneg_right (Phi.matrixNorm_mul_le_specNorm_mul _ _) (specNorm_nonneg _)
      _ = specNorm (adiCayleyProduct A s k) ^ 2 * Phi.matrixNorm (B * Bᴴ) := by
          rw [specNorm_conjTranspose]; ring
      _ ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
            * Phi.matrixNorm (B * Bᴴ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (specNorm_nonneg _) hSle 2)
            (Phi.matrixNorm_nonneg _)
  refine hcert.trans ?_
  exact div_le_div_of_nonneg_right hres (by linarith)

/-- The **a priori error in the spectral norm**, the `lpGauge ⊤` case of
`matrixNorm_adiIterate_sub_le_of_spectrum`. No printed source. -/
theorem specNorm_adiIterate_sub_le_of_spectrum {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    specNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i)) ^ 2
        * specNorm (B * Bᴴ) / (2 * a) := by
  have h := matrixNorm_adiIterate_sub_le_of_spectrum (lpGauge ⊤) s hA ha hspec hX k
  rwa [lpGauge_top_matrixNorm, lpGauge_top_matrixNorm] at h

/-- The geometric mean shift attains the classical ratio. For $0 < a \le b$, the shift
$p=\sqrt{ab}$ makes the two ends of the interval $[-b,-a]$ give the same modulus,
$$\max\left\{\left\lvert\frac{p-a}{p+a}\right\rvert,
\left\lvert\frac{p-b}{p+b}\right\rvert\right\}
=\frac{\sqrt{b}-\sqrt{a}}{\sqrt{b}+\sqrt{a}}.$$
The identity evaluates the ratio at this shift. No printed source. -/
theorem adiContractionRatio_geometricMean {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    adiContractionRatio (-b) (-a) (Real.sqrt (a * b))
      = (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
  set A := Real.sqrt a with hA
  set B := Real.sqrt b with hB
  have hA0 : 0 < A := Real.sqrt_pos.mpr ha
  have hB0 : 0 < B := Real.sqrt_pos.mpr (lt_of_lt_of_le ha hab)
  have hAB : A ≤ B := Real.sqrt_le_sqrt hab
  have hAA : A * A = a := Real.mul_self_sqrt ha.le
  have hBB : B * B = b := Real.mul_self_sqrt (lt_of_lt_of_le ha hab).le
  have hp : Real.sqrt (a * b) = A * B := by rw [hA, hB, Real.sqrt_mul ha.le]
  have key : ∀ c d : ℝ, c = A * (B - A) → 0 ≤ A * (B - A) → d = -(A * (A + B)) →
      |c / d| = (B - A) / (A + B) := by
    intro c d hc hc0 hd
    rw [hc, hd, abs_div, abs_neg, abs_of_nonneg hc0, abs_of_pos (by positivity)]
    field_simp
  have e1 : -a + Real.sqrt (a * b) = A * (B - A) := by rw [hp, ← hAA]; ring
  have e2 : -a - Real.sqrt (a * b) = -(A * (A + B)) := by rw [hp, ← hAA]; ring
  have e3 : -b + Real.sqrt (a * b) = -(B * (B - A)) := by rw [hp, ← hBB]; ring
  have e4 : -b - Real.sqrt (a * b) = -(B * (A + B)) := by rw [hp, ← hBB]; ring
  have h1 : |(-a + Real.sqrt (a * b)) / (-a - Real.sqrt (a * b))|
      = (B - A) / (A + B) := key _ _ e1 (by nlinarith) e2
  have h2 : |(-b + Real.sqrt (a * b)) / (-b - Real.sqrt (a * b))|
      = (B - A) / (A + B) := by
    rw [e3, e4, abs_div, abs_neg, abs_neg,
      abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ B * (B - A)),
      abs_of_pos (by positivity : (0 : ℝ) < B * (A + B))]
    field_simp
  rw [adiContractionRatio, h1, h2, max_self]
  ring_nf

/-- The a priori error at the geometric mean shift: with every shift equal to $p=\sqrt{ab}$,
the error of the `k`-th iterate is bounded by the classical ratio to the power `2k`. No printed
source. -/
theorem specNorm_adiIterate_sub_le_geometricMean {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (s : AdiShift A) (hA : A.IsHermitian) {b a : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-b) (-a))
    (hshift : ∀ k, s.shift k = Real.sqrt (a * b)) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    specNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ ((Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a)) ^ (2 * k)
        * specNorm (B * Bᴴ) / (2 * a) := by
  have h := specNorm_adiIterate_sub_le_of_spectrum s hA ha hspec hX k
  have hprod : (∏ i ∈ Finset.range k, adiContractionRatio (-b) (-a) (s.shift i))
      = ((Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a)) ^ k := by
    rw [Finset.prod_congr rfl
      (fun i _ => by rw [hshift i, adiContractionRatio_geometricMean ha hab])]
    rw [Finset.prod_const, Finset.card_range]
  rw [hprod] at h
  refine h.trans (le_of_eq ?_)
  rw [← pow_mul]
  ring_nf


end NLAlib
