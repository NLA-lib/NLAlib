/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.LanczosFA
public import NLAlib.Polynomial.Approximation.Inverse

/-!
# Inverse action on a positive spectral interval

For a Hermitian matrix with spectrum in $[a,a']$, $0<a<a'$, put
$\rho=(\sqrt{a'}-\sqrt a)/(\sqrt{a'}+\sqrt a)$. The scalar approximation of the reciprocal
gives a polynomial with spectral-norm error at most $(2/a)\rho^q$. Applying this polynomial
to any right-hand side produces an approximation in the corresponding Krylov space.
For the particular vector selected by conjugate gradients from zero, Lanczos functional
approximation introduces another factor of two in the Euclidean error estimate.

## Main results

* `Matrix.IsHermitian.exists_degree_lt_specNorm_inv_sub_aeval_le` gives the operator bound.
* `Matrix.IsHermitian.exists_mem_krylovSpace_norm_inv_mulVec_sub_le` gives a Krylov vector.
* `Matrix.IsHermitian.norm_inv_mulVec_sub_cgIterate_le` bounds the zero-start iterate.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Polynomial Real

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n 𝕜} {a a' : ℝ}

/-- For a Hermitian matrix with spectrum in $[a,a']$, $0<a<a'$, some real polynomial
$p$ of degree below $q$ satisfies
$$\|\mathbf{A}^{-1}-p(\mathbf{A})\|_2
\le \frac{2}{a}\left(\frac{\sqrt{a'}-\sqrt a}{\sqrt{a'}+\sqrt a}\right)^q.$$
The same polynomial works for all right-hand sides, including when $q=0$ and $p=0$.
This follows from `NLAlib.exists_degree_lt_isUniformApproxOn_inv` by functional calculus. -/
theorem _root_.Matrix.IsHermitian.exists_degree_lt_specNorm_inv_sub_aeval_le
    (hA : A.IsHermitian) (ha : 0 < a) (haa : a < a') (hs : spectrum ℝ A ⊆ Set.Icc a a')
    (q : ℕ) :
    ∃ p : ℝ[X], p.degree < q ∧ specNorm (A⁻¹ - aeval A p) ≤
      (2 / a) * ((√a' - √a) / (√a' + √a)) ^ q := by
  obtain ⟨p, hp, hε⟩ := exists_degree_lt_isUniformApproxOn_inv q ha haa
  have hpd : A.PosDef := hA.posDef_iff_eigenvalue_pos.mpr fun k hk =>
    ha.trans_le (hA.spectrum_subset_iff.mp hs k hk).1
  refine ⟨p, hp, ?_⟩
  rw [hpd.inv_eq_cfc,
    ← hA.cfc_eq_aeval_of_forall_eval_eq (f := fun x => p.eval x) (p := p) (fun _ _ => rfl),
    ← cfc_sub (fun x : ℝ => x⁻¹) (fun x => p.eval x) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  refine hA.specNorm_cfc_le (hε.nonneg (Set.nonempty_Icc.mpr haa.le)) fun x hx => ?_
  have h := hε.apply (hs hx)
  rwa [Real.dist_eq, abs_sub_comm] at h

/-- For a Hermitian matrix with spectrum in $[a,a']$, $0<a<a'$, the Krylov space
$\mathcal{K}_q(\mathbf{A},\mathbf{b})$ contains a vector $\mathbf{y}$ with
$$\|\mathbf{A}^{-1}\mathbf{b}-\mathbf{y}\|
\le \frac{2}{a}\left(\frac{\sqrt{a'}-\sqrt a}{\sqrt{a'}+\sqrt a}\right)^q
\|\mathbf{b}\|.$$
There is no restriction on the Krylov grade or on the right-hand side. -/
theorem _root_.Matrix.IsHermitian.exists_mem_krylovSpace_norm_inv_mulVec_sub_le
    (hA : A.IsHermitian) (ha : 0 < a) (haa : a < a') (hs : spectrum ℝ A ⊆ Set.Icc a a')
    (b : n → 𝕜) (q : ℕ) :
    ∃ y ∈ krylovSpace A b q, ‖WithLp.toLp 2 (A⁻¹ *ᵥ b - y)‖ ≤
      (2 / a) * ((√a' - √a) / (√a' + √a)) ^ q * ‖WithLp.toLp 2 b‖ := by
  obtain ⟨p, hp, hε⟩ := hA.exists_degree_lt_specNorm_inv_sub_aeval_le ha haa hs q
  refine ⟨_, aeval_mulVec_mem_krylovSpace A b hp, ?_⟩
  rw [← Matrix.sub_mulVec]
  exact (norm_toLp_mulVec_le _ b).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))

/-- Let $\mathbf{A}$ be Hermitian with spectrum in $[a,a']$, $0<a<a'$. For
$\mathbf{x}=\mathsf{cgIterate}(\mathbf{A},\mathbf{b},\mathbf{0},q+1)$,
$$\|\mathbf{A}^{-1}\mathbf{b}-\mathbf{x}\|
\le \frac{4}{a}\left(\frac{\sqrt{a'}-\sqrt a}{\sqrt{a'}+\sqrt a}\right)^{q+1}
\|\mathbf{b}\|.$$
This combines the factor two in the Lanczos uniform approximation bound with
`NLAlib.minimaxError_inv_le` at degree $q$. -/
theorem _root_.Matrix.IsHermitian.norm_inv_mulVec_sub_cgIterate_le
    (hA : A.IsHermitian) (ha : 0 < a) (haa : a < a') (hs : spectrum ℝ A ⊆ Set.Icc a a')
    (b : n → 𝕜) (q : ℕ) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ b - cgIterate A b 0 (q + 1))‖ ≤
      (4 / a) * ((√a' - √a) / (√a' + √a)) ^ (q + 1) * ‖WithLp.toLp 2 b‖ := by
  have hpd : A.PosDef := hA.posDef_iff_eigenvalue_pos.mpr fun k hk =>
    ha.trans_le (hA.spectrum_subset_iff.mp hs k hk).1
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a a') :=
    continuousOn_id.inv₀ fun _ hx => (ha.trans_le hx.1).ne'
  rw [hpd.inv_eq_cfc, ← hA.lanczosFA_inv_eq_cgIterate]
  refine (hA.norm_cfc_mulVec_sub_lanczosFA_le_of_continuousOn hs hc b q).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (minimaxError_inv_le q ha haa) (by norm_num : (0 : ℝ) ≤ 2))
    (norm_nonneg _)).trans_eq ?_
  ring

end NLAlib
