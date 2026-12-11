/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ExpCalculusCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.TridiagonalSupport
public import NLAlib.Matrix.Norms.Loewner
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Duhamel bounds for matrix exponential errors

Control the norm of a forced evolution by its integral representation.

## Main results

* `norm_le_integral_exp_of_hasDerivAt`
* `norm_le_integral_exp_of_hasDerivAt_add`
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Topology Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance : NormedAlgebra ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAlgebra
private noncomputable local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  .restrictScalars ℚ ℝ _

/-- Duhamel with a growing, rather than contractive, propagator. -/
theorem norm_le_integral_exp_of_hasDerivAt (L : E →L[ℝ] E) (e g : ℝ → E) {ρ t : ℝ}
    (he : ∀ s, HasDerivAt e (-L (e s) - g s) s) (hg : Continuous g) (he0 : e 0 = 0)
    (hgrowth : ∀ a : ℝ, a ≤ 0 → ‖exp (a • L)‖ ≤ Real.exp (-a * ρ))
    (ht : 0 ≤ t) :
    ‖e t‖ ≤ ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * ‖g s‖ := by
  rw [eq_neg_integral_exp_mul_of_hasDerivAt L e g t he hg he0, norm_neg]
  calc
    ‖∫ s : ℝ in 0..t, exp ((s - t) • L) (g s)‖
        ≤ ∫ s : ℝ in 0..t, ‖exp ((s - t) • L) (g s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * ‖g s‖ := by
      have hleft : Continuous (fun s : ℝ => ‖exp ((s - t) • L) (g s)‖) := by fun_prop
      have hright : Continuous (fun s : ℝ => Real.exp ((t - s) * ρ) * ‖g s‖) := by
        fun_prop
      apply intervalIntegral.integral_mono_on ht
        (hleft.intervalIntegrable 0 t) (hright.intervalIntegrable 0 t)
      intro s hs
      calc
        ‖exp ((s - t) • L) (g s)‖ ≤ ‖exp ((s - t) • L)‖ * ‖g s‖ :=
          (exp ((s - t) • L)).le_opNorm (g s)
        _ ≤ Real.exp (-(s - t) * ρ) * ‖g s‖ :=
          mul_le_mul_of_nonneg_right (hgrowth (s - t) (by linarith [hs.2])) (norm_nonneg _)
        _ = Real.exp ((t - s) * ρ) * ‖g s‖ := by ring_nf

/-- Positive-time version of `norm_le_integral_exp_of_hasDerivAt`. -/
theorem norm_le_integral_exp_of_hasDerivAt_add (L : E →L[ℝ] E) (y f : ℝ → E) {ρ t : ℝ}
    (hy : ∀ s, HasDerivAt y (L (y s) + f s) s) (hf : Continuous f) (hy0 : y 0 = 0)
    (hgrowth : ∀ a : ℝ, 0 ≤ a → ‖exp (a • L)‖ ≤ Real.exp (a * ρ))
    (ht : 0 ≤ t) :
    ‖y t‖ ≤ ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * ‖f s‖ := by
  let e : ℝ → E := fun s => -y s
  have he (s : ℝ) : HasDerivAt e (-(-L) (e s) - f s) s := by
    simp only [e, neg_apply, map_neg, neg_neg, neg_add_rev]
    change HasDerivAt (-y) (-L (y s) - f s) s
    convert (hy s).neg using 1 <;> abel
  have he0 : e 0 = 0 := by simp [e, hy0]
  have hgrowth' : ∀ a : ℝ, a ≤ 0 → ‖exp (a • (-L))‖ ≤ Real.exp (-a * ρ) := by
    intro a ha
    have h := hgrowth (-a) (by linarith)
    convert h using 1 <;> congr 2 <;> module
  have h := norm_le_integral_exp_of_hasDerivAt (-L) e f he hf he0 hgrowth' ht
  simpa only [e, norm_neg] using h

/-- Rank-one scalar forcing in the growing Duhamel estimate.  This is the exact
shape of the forcing at a Jacobi tail interface. -/
theorem norm_le_integral_exp_of_hasDerivAt_add_rankOne
    (L : E →L[ℝ] E) (y : ℝ → E) (a : ℝ → ℝ) (v : E) {β ρ t : ℝ}
    (hy : ∀ s, HasDerivAt y (L (y s) + (β * a s) • v) s)
    (ha : Continuous a) (ha0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ a s) (hv : ‖v‖ = 1)
    (hy0 : y 0 = 0) (hβ : 0 ≤ β)
    (hgrowth : ∀ r : ℝ, 0 ≤ r → ‖exp (r • L)‖ ≤ Real.exp (r * ρ))
    (ht : 0 ≤ t) :
    ‖y t‖ ≤ β * ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * a s := by
  let f : ℝ → E := fun s => (β * a s) • v
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hmain := norm_le_integral_exp_of_hasDerivAt_add L y f hy hf hy0 hgrowth ht
  calc
    ‖y t‖ ≤ ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * ‖f s‖ := hmain
    _ = β * ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * a s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      simp only [f, norm_smul, hv, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hβ (ha0 s hs))]
      ring

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The functional-calculus exponential is the ordinary matrix exponential. -/
theorem _root_.Matrix.IsHermitian.cfc_exp_eq_matrix_exp_smul
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : ℝ) :
    cfc (fun x : ℝ => Real.exp (s * x)) A = exp (s • A) := by
  rw [← hA.exp_cfc (fun x : ℝ => s * x), cfc_const_mul_id s A hA.isSelfAdjoint]

/-- Derivative of a positive-time functional-calculus exponential on a vector. -/
theorem _root_.Matrix.IsHermitian.hasDerivAt_toLp_cfc_exp_pos_mulVec
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (r * x)) A *ᵥ b))
      (toEuclideanCLMReal A
        (WithLp.toLp 2 (cfc (fun x : ℝ => Real.exp (s * x)) A *ᵥ b))) s := by
  have h := hasDerivAt_exp_smul_const' (toEuclideanCLMReal A) s
  have happ := h.clm_apply (hasDerivAt_const s (WithLp.toLp 2 b))
  convert happ using 1 <;> try rfl
  · funext r
    exact hA.toLp_cfc_exp_mulVec r b
  · simp only [mul_apply_eq_comp, map_zero, add_zero]
    rw [hA.toLp_cfc_exp_mulVec]

/-- Derivative of the ordinary positive-time matrix exponential on a vector. -/
theorem _root_.Matrix.IsHermitian.hasDerivAt_toLp_exp_smul_mulVec
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜) (s : ℝ) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2 (exp (r • A) *ᵥ b))
      (WithLp.toLp 2 (A *ᵥ (exp (s • A) *ᵥ b))) s := by
  simpa only [hA.cfc_exp_eq_matrix_exp_smul, toEuclideanCLMReal_toLp] using
    hA.hasDerivAt_toLp_cfc_exp_pos_mulVec b s

/-- Positive-time exponential growth for a Hermitian matrix semigroup. -/
theorem _root_.Matrix.IsHermitian.norm_exp_smul_toEuclideanCLMReal_le_exp
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {ρ : ℝ} (hρ : specNorm A ≤ ρ)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖exp (c • toEuclideanCLMReal A)‖ ≤ Real.exp (c * ρ) := by
  rw [← hA.cfc_exp_eq_exp_toEuclideanCLMReal c, norm_toEuclideanCLMReal]
  calc
    specNorm (cfc (fun x : ℝ => Real.exp (c * x)) A) = specNorm (exp (c • A)) := by
      congr 1
      rw [← hA.exp_cfc (fun x : ℝ => c * x), cfc_const_mul_id c A hA.isSelfAdjoint]
    _ ≤ Real.exp (specNorm (c • A)) := specNorm_exp_le _
    _ = Real.exp (c * specNorm A) := by rw [specNorm_real_smul, abs_of_nonneg hc]
    _ ≤ Real.exp (c * ρ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hρ hc)

/-- Vector-valued growing Duhamel estimate for a Hermitian matrix generator. -/
theorem _root_.Matrix.IsHermitian.norm_le_integral_exp_of_hasDerivAt_mulVec
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {ρ : ℝ} (hρ : specNorm A ≤ ρ)
    (y : ℝ → EuclideanSpace 𝕜 n) (f : ℝ → EuclideanSpace 𝕜 n) {t : ℝ}
    (hy : ∀ s, HasDerivAt y (toEuclideanCLMReal A (y s) + f s) s)
    (hf : Continuous f) (hy0 : y 0 = 0) (ht : 0 ≤ t) :
    ‖y t‖ ≤ ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * ‖f s‖ := by
  exact norm_le_integral_exp_of_hasDerivAt_add (toEuclideanCLMReal A) y f hy hf hy0
    (fun a ha => hA.norm_exp_smul_toEuclideanCLMReal_le_exp hρ ha) ht

/-- Hermitian-matrix specialization of rank-one growing Duhamel. -/
theorem _root_.Matrix.IsHermitian.norm_le_integral_exp_of_hasDerivAt_mulVec_rankOne
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {ρ : ℝ} (hρ : specNorm A ≤ ρ)
    (y : ℝ → EuclideanSpace 𝕜 n) (a : ℝ → ℝ) (v : EuclideanSpace 𝕜 n) {β t : ℝ}
    (hy : ∀ s, HasDerivAt y (toEuclideanCLMReal A (y s) + (β * a s) • v) s)
    (ha : Continuous a) (ha0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ a s) (hv : ‖v‖ = 1)
    (hy0 : y 0 = 0) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    ‖y t‖ ≤ β * ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * a s := by
  exact norm_le_integral_exp_of_hasDerivAt_add_rankOne
    (toEuclideanCLMReal A) y a v hy ha ha0 hv hy0 hβ
    (fun r hr => hA.norm_exp_smul_toEuclideanCLMReal_le_exp hρ hr) ht

end Matrix

/-- PSD gives the lower two-dimensional Rayleigh inequality. -/
theorem two_mul_apply_le_diag_add_diag_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {J : Matrix n n ℝ} (hJ : J.PosSemidef) (i j : n) :
    2 * J i j ≤ J i i + J j j := by
  have hji : J j i = J i j := hJ.isHermitian.apply i j
  have h := hJ.quadForm_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [NLAlib.quadForm, star_trivial, Matrix.mulVec_sub, dotProduct_sub,
    Matrix.mulVec_single_one, sub_dotProduct, single_dotProduct, Matrix.col_apply,
    one_mul] at h
  rw [hji] at h
  linarith

/-- The upper two-dimensional Rayleigh inequality for the `(i,j)` coordinate plane. -/
theorem diag_add_diag_add_two_mul_apply_le_two_mul_of_specNorm_le
    {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℝ}
    (hJ : J.IsHermitian) {ρ : ℝ} (hρ : specNorm J ≤ ρ) {i j : n} (hij : i ≠ j) :
    J i i + J j j + 2 * J i j ≤ 2 * ρ := by
  have hji : J j i = J i j := hJ.apply i j
  let z : n → ℝ := Pi.single i 1 + Pi.single j 1
  have hnorm : ‖WithLp.toLp 2 z‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_toLp_sq_eq_dotProduct_self]
    simp [z, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
      Pi.single_apply, hij, hij.symm]
    norm_num
  have h := abs_re_quadForm_le J z
  simp only [RCLike.re_to_real, hnorm] at h
  have hquad : quadForm J z = J i i + J j j + 2 * J i j := by
    simp only [z, quadForm, star_trivial, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_single_one, add_dotProduct, single_dotProduct, Matrix.col_apply,
      one_mul]
    rw [hji]
    ring
  have hupper : quadForm J z ≤ 2 * ρ := by
    calc
      quadForm J z ≤ |quadForm J z| := le_abs_self _
      _ ≤ specNorm J * 2 := h
      _ ≤ ρ * 2 := mul_le_mul_of_nonneg_right hρ (by norm_num)
      _ = 2 * ρ := by ring
  rwa [hquad] at hupper

/-- An off-diagonal entry of a real PSD matrix is at most half the
spectral-norm bound. -/
theorem apply_le_half_of_posSemidef_of_specNorm_le
    {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℝ}
    (hJ : J.PosSemidef) {ρ : ℝ} (hρ : specNorm J ≤ ρ) {i j : n}
    (hij : i ≠ j) :
    J i j ≤ ρ / 2 := by
  have hlower := two_mul_apply_le_diag_add_diag_of_posSemidef hJ i j
  have hupper := diag_add_diag_add_two_mul_apply_le_two_mul_of_specNorm_le
    hJ.isHermitian hρ hij
  linarith

/-- The scalar computational heart of K1.  A growing-Duhamel bound driven by
`a`, followed by another one driven by `b`, loses only `exp ρ / 2` on the unit
interval. -/
theorem two_step_exp_integral_bound_on_unit_interval
    {β γ ρ B E : ℝ} {a b : ℝ → ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (ha : Continuous a) (hb : Continuous b)
    (hE : E ≤ β * ∫ s : ℝ in 0..1, Real.exp ((1 - s) * ρ) * a s)
    (ha_le : ∀ s ∈ Set.Icc 0 1,
      a s ≤ γ * ∫ r : ℝ in 0..s, Real.exp ((s - r) * ρ) * b r)
    (hb_le : ∀ r ∈ Set.Icc 0 1, b r ≤ B) :
    E ≤ β * γ * (Real.exp ρ / 2) * B := by
  have hinner : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a s ≤ γ * (Real.exp (s * ρ) * B * s) := by
    intro s hs
    calc
      a s ≤ γ * ∫ r : ℝ in 0..s, Real.exp ((s - r) * ρ) * b r := ha_le s hs
      _ ≤ γ * ∫ _r : ℝ in 0..s, Real.exp (s * ρ) * B := by
        apply mul_le_mul_of_nonneg_left _ hγ
        have hleft : Continuous (fun r : ℝ => Real.exp ((s - r) * ρ) * b r) := by
          fun_prop
        have hright : Continuous (fun _r : ℝ => Real.exp (s * ρ) * B) := by fun_prop
        apply intervalIntegral.integral_mono_on hs.1
          (hleft.intervalIntegrable 0 s) (hright.intervalIntegrable 0 s)
        intro r hr
        have hrb : b r ≤ B := hb_le r ⟨hr.1, hr.2.trans hs.2⟩
        calc
          Real.exp ((s - r) * ρ) * b r ≤ Real.exp ((s - r) * ρ) * B :=
            mul_le_mul_of_nonneg_left hrb (Real.exp_pos _).le
          _ ≤ Real.exp (s * ρ) * B := by
            apply mul_le_mul_of_nonneg_right _ hB
            apply Real.exp_le_exp.mpr
            have := mul_nonneg hr.1 hρ
            linarith
      _ = γ * (Real.exp (s * ρ) * B * s) := by
        rw [intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        ring
  have hexp (s : ℝ) :
      Real.exp ((1 - s) * ρ) * Real.exp (s * ρ) = Real.exp ρ := by
    rw [← Real.exp_add]
    congr 1
    ring
  have houter : (∫ s : ℝ in 0..1, Real.exp ((1 - s) * ρ) * a s) ≤
      (Real.exp ρ * γ * B) / 2 := by
    calc
      (∫ s : ℝ in 0..1, Real.exp ((1 - s) * ρ) * a s)
          ≤ ∫ s : ℝ in 0..1, (Real.exp ρ * γ * B) * s := by
        have hleft : Continuous (fun s : ℝ => Real.exp ((1 - s) * ρ) * a s) := by
          fun_prop
        have hright : Continuous (fun s : ℝ => (Real.exp ρ * γ * B) * s) := by fun_prop
        apply intervalIntegral.integral_mono_on zero_le_one
          (hleft.intervalIntegrable 0 1) (hright.intervalIntegrable 0 1)
        intro s hs
        calc
          Real.exp ((1 - s) * ρ) * a s
              ≤ Real.exp ((1 - s) * ρ) * (γ * (Real.exp (s * ρ) * B * s)) :=
            mul_le_mul_of_nonneg_left (hinner s hs) (Real.exp_pos _).le
          _ = (Real.exp ρ * γ * B) * s := by
            rw [show Real.exp ((1 - s) * ρ) * (γ * (Real.exp (s * ρ) * B * s)) =
              (Real.exp ((1 - s) * ρ) * Real.exp (s * ρ)) * (γ * B * s) by ring,
              hexp]
            ring
      _ = (Real.exp ρ * γ * B) / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
        ring
  calc
    E ≤ β * ∫ s : ℝ in 0..1, Real.exp ((1 - s) * ρ) * a s := hE
    _ ≤ β * ((Real.exp ρ * γ * B) / 2) := mul_le_mul_of_nonneg_left houter hβ
    _ = β * γ * (Real.exp ρ / 2) * B := by ring

/-- K1 with the two Jacobi coupling bounds already inserted. -/
theorem two_step_exp_integral_bound_with_couplings
    {β γ ρ B E : ℝ} {a b : ℝ → ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hβρ : β ≤ ρ / 2) (hγρ : γ ≤ ρ / 2)
    (ha : Continuous a) (hb : Continuous b)
    (hE : E ≤ β * ∫ s : ℝ in 0..1, Real.exp ((1 - s) * ρ) * a s)
    (ha_le : ∀ s ∈ Set.Icc 0 1,
      a s ≤ γ * ∫ r : ℝ in 0..s, Real.exp ((s - r) * ρ) * b r)
    (hb_le : ∀ r ∈ Set.Icc 0 1, b r ≤ B) :
    E ≤ (Real.exp ρ * ρ ^ 2 / 8) * B := by
  have hmain := two_step_exp_integral_bound_on_unit_interval hβ hγ hρ hB ha hb hE ha_le hb_le
  have hprod : β * γ ≤ ρ ^ 2 / 4 := by
    calc
      β * γ ≤ (ρ / 2) * γ := mul_le_mul_of_nonneg_right hβρ hγ
      _ ≤ (ρ / 2) * (ρ / 2) := mul_le_mul_of_nonneg_left hγρ (by positivity)
      _ = ρ ^ 2 / 4 := by ring
  have hcoef : 0 ≤ (Real.exp ρ / 2) * B := mul_nonneg (by positivity) hB
  calc
    E ≤ β * γ * (Real.exp ρ / 2) * B := hmain
    _ = (β * γ) * ((Real.exp ρ / 2) * B) := by ring
    _ ≤ (ρ ^ 2 / 4) * ((Real.exp ρ / 2) * B) := mul_le_mul_of_nonneg_right hprod hcoef
    _ = (Real.exp ρ * ρ ^ 2 / 8) * B := by ring

section TrailingCoordinates

/-- The `i`-th coordinate at or past the cutoff `j`. -/
def dgkTailIndex {j n : ℕ} (hjn : j < n) (i : Fin (n - j)) : Fin n :=
  ⟨j + i.val, by omega⟩

/-- The coordinate immediately before a nonzero cutoff. -/
def dgkHeadLast {j n : ℕ} (hj : 0 < j) (hjn : j < n) : Fin n :=
  ⟨j - 1, by omega⟩

/-- The first coordinate in a nonempty trailing block. -/
def dgkTailFirst {j n : ℕ} (hjn : j < n) : Fin (n - j) :=
  ⟨0, by omega⟩

/-- The cutoff coordinate regarded in the full space. -/
def dgkCutoff {j n : ℕ} (hj : 0 < j) (hjn : j < n) : Fin n :=
  dgkTailIndex hjn (dgkTailFirst hjn)

theorem dgkTailIndex_injective {j n : ℕ} (hjn : j < n) :
    Function.Injective (dgkTailIndex hjn) := by
  intro a b hab
  apply Fin.ext
  have h := congrArg Fin.val hab
  simp only [dgkTailIndex] at h
  omega

/-- Restriction of a tridiagonal action to the coordinates at and past `j` is the
trailing compression together with one interface term. -/
theorem dgk_tridiagonal_tail_mulVec {j n : ℕ} (hj : 0 < j) (hjn : j < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : NLAlib.IsTridiagonal J)
    (u : Fin n → ℝ) (i : Fin (n - j)) :
    (J *ᵥ u) (dgkTailIndex hjn i) =
      ((J.submatrix (dgkTailIndex hjn) (dgkTailIndex hjn)) *ᵥ
        (fun q => u (dgkTailIndex hjn q))) i +
      if i = dgkTailFirst hjn then J (dgkTailIndex hjn i) (dgkHeadLast hj hjn) *
        u (dgkHeadLast hj hjn) else 0 := by
  classical
  let ri : Fin n := dgkTailIndex hjn i
  let p : Fin n := dgkHeadLast hj hjn
  let inds : Finset (Fin n) := insert p (Finset.univ.image (dgkTailIndex hjn))
  have hp_image : p ∉ Finset.univ.image (dgkTailIndex hjn) := by
    intro hp
    rw [Finset.mem_image] at hp
    obtain ⟨q, _hq, hqp⟩ := hp
    have hvals := congrArg Fin.val hqp
    simp only [p, dgkHeadLast, dgkTailIndex] at hvals
    omega
  have hout : ∀ l : Fin n, l ∉ inds → J ri l * u l = 0 := by
    intro l hl
    have hlp : l ≠ p := by
      intro hlp
      apply hl
      simp only [inds, hlp, Finset.mem_insert, true_or]
    by_cases hjl : j ≤ l.val
    · exfalso
      apply hl
      let q : Fin (n - j) := ⟨l.val - j, by omega⟩
      have htail : dgkTailIndex hjn q = l := by
        apply Fin.ext
        simp only [dgkTailIndex, q]
        omega
      simp only [inds, Finset.mem_insert]
      right
      rw [Finset.mem_image]
      exact ⟨q, Finset.mem_univ q, htail⟩
    · have hzero : J ri l = 0 := by
        apply hJ ri l
        right
        have hlval : l.val ≠ j - 1 := by
          intro heq
          apply hlp
          apply Fin.ext
          simp only [p, dgkHeadLast]
          exact heq
        simp only [ri, dgkTailIndex]
        omega
      rw [hzero, zero_mul]
  have hsum : (∑ l : Fin n, J ri l * u l) = J ri p * u p +
      ∑ q : Fin (n - j), J ri (dgkTailIndex hjn q) * u (dgkTailIndex hjn q) := by
    have hsubset : inds ⊆ Finset.univ := Finset.subset_univ inds
    have hrestricted := Finset.sum_subset hsubset (fun l _hl hlinds => hout l hlinds)
    rw [← hrestricted]
    simp only [inds, Finset.sum_insert hp_image]
    congr 1
    exact Finset.sum_image (fun a _ha b _hb hab => dgkTailIndex_injective hjn hab)
  simp only [ri, p] at hsum
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [hsum]
  by_cases hi : i = dgkTailFirst hjn
  · simp only [hi, if_pos, ri, p]
    ring
  · have hzero : J ri p = 0 := by
      apply hJ ri p
      right
      simp only [ri, p, dgkTailIndex, dgkHeadLast]
      have hi0 : 0 < i.val := by
        by_contra hn
        have hi' : i.val = 0 := by omega
        apply hi
        apply Fin.ext
        simpa only [dgkTailFirst] using hi'
      omega
    simp only [ri, p] at hzero
    simp [hi, hzero, add_comm]

/-- Exact trailing-block ODE for a differentiable curve driven by a tridiagonal matrix. -/
theorem hasDerivAt_dgk_tail_of_tridiagonal {j n : ℕ} (hj : 0 < j) (hjn : j < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : NLAlib.IsTridiagonal J)
    (u : ℝ → Fin n → ℝ)
    (hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (J *ᵥ u s)) s) (s : ℝ) :
    HasDerivAt
      (fun r => WithLp.toLp 2 (fun i : Fin (n - j) => u r (dgkTailIndex hjn i)))
      (toEuclideanCLMReal (J.submatrix (dgkTailIndex hjn) (dgkTailIndex hjn))
          (WithLp.toLp 2 (fun i : Fin (n - j) => u s (dgkTailIndex hjn i))) +
        (J (dgkCutoff hj hjn) (dgkHeadLast hj hjn) * u s (dgkHeadLast hj hjn)) •
          (WithLp.toLp 2 (Pi.single (dgkTailFirst hjn) (1 : ℝ)))) s := by
  have hu_ord : HasDerivAt u (J *ᵥ u s) s := by
    simpa only [WithLp.ofLp_toLp] using hasDerivAt_ofLp_two (hu s)
  have htail_ord : HasDerivAt
      (fun r => fun i : Fin (n - j) => u r (dgkTailIndex hjn i))
      (fun i : Fin (n - j) => (J *ᵥ u s) (dgkTailIndex hjn i)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (hasDerivAt_pi.mp hu_ord) (dgkTailIndex hjn i)
  have htail := hasDerivAt_toLp_two htail_ord
  have hderiv : WithLp.toLp 2 (fun i : Fin (n - j) => (J *ᵥ u s) (dgkTailIndex hjn i)) =
      toEuclideanCLMReal (J.submatrix (dgkTailIndex hjn) (dgkTailIndex hjn))
          (WithLp.toLp 2 (fun i : Fin (n - j) => u s (dgkTailIndex hjn i))) +
        (J (dgkCutoff hj hjn) (dgkHeadLast hj hjn) * u s (dgkHeadLast hj hjn)) •
          (WithLp.toLp 2 (Pi.single (dgkTailFirst hjn) (1 : ℝ))) := by
    rw [toEuclideanCLMReal_toLp, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    funext i
    rw [dgk_tridiagonal_tail_mulVec hj hjn hJ (u s) i]
    by_cases hi : i = dgkTailFirst hjn
    · subst i
      simp [Pi.single_apply, dgkCutoff]
    · simp [Pi.single_apply, hi, dgkCutoff]
  exact hderiv ▸ htail

/-- A coordinate is bounded by the Euclidean norm of the vector. -/
theorem dgk_abs_apply_le_norm_toLp {n : Type*} [Fintype n] (x : n → ℝ) (i : n) :
    |x i| ≤ ‖WithLp.toLp 2 x‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, EuclideanSpace.norm_toLp_sq_eq_sum_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

/-- Norm form of the trailing-block variation-of-constants estimate. -/
theorem dgk_norm_tail_le_integral_exp_of_tridiagonal {j n : ℕ} (hj : 0 < j) (hjn : j < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJ : NLAlib.IsTridiagonal J) {ρ : ℝ} (hρ : specNorm J ≤ ρ) {t : ℝ}
    (u : ℝ → Fin n → ℝ)
    (hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (J *ᵥ u s)) s)
    (hu0 : ∀ i : Fin (n - j), u 0 (dgkTailIndex hjn i) = 0)
    (ha : Continuous (fun s => u s (dgkHeadLast hj hjn)))
    (ha0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ u s (dgkHeadLast hj hjn))
    (hβ : 0 ≤ J (dgkCutoff hj hjn) (dgkHeadLast hj hjn))
    (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (fun i : Fin (n - j) => u t (dgkTailIndex hjn i))‖ ≤
      J (dgkCutoff hj hjn) (dgkHeadLast hj hjn) *
        ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * u s (dgkHeadLast hj hjn) := by
  let C : Matrix (Fin (n - j)) (Fin (n - j)) ℝ :=
    J.submatrix (dgkTailIndex hjn) (dgkTailIndex hjn)
  have hCh : C.IsHermitian := hJh.submatrix _
  have hCρ : specNorm C ≤ ρ :=
    (NLAlib.specNorm_submatrix_le J (dgkTailIndex_injective hjn)
      (dgkTailIndex_injective hjn)).trans hρ
  let y : ℝ → EuclideanSpace ℝ (Fin (n - j)) := fun r => WithLp.toLp 2
    (fun i : Fin (n - j) => u r (dgkTailIndex hjn i))
  let a : ℝ → ℝ := fun s => u s (dgkHeadLast hj hjn)
  let v : EuclideanSpace ℝ (Fin (n - j)) :=
    WithLp.toLp 2 (Pi.single (dgkTailFirst hjn) (1 : ℝ))
  have hy (s : ℝ) : HasDerivAt y (toEuclideanCLMReal C (y s) +
      (J (dgkCutoff hj hjn) (dgkHeadLast hj hjn) * a s) • v) s := by
    exact hasDerivAt_dgk_tail_of_tridiagonal hj hjn hJ u hu s
  have hv : ‖v‖ = 1 := by
    simp [v, PiLp.toLp_single, PiLp.norm_single]
  have hy0 : y 0 = 0 := by
    ext i
    exact hu0 i
  exact hCh.norm_le_integral_exp_of_hasDerivAt_mulVec_rankOne hCρ y a v
    hy ha ha0 hv hy0 hβ ht

/-- The first coordinate of the trailing block has the same growing-Duhamel bound. -/
theorem dgk_tail_first_le_integral_exp_of_tridiagonal {j n : ℕ} (hj : 0 < j) (hjn : j < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJ : NLAlib.IsTridiagonal J) {ρ : ℝ} (hρ : specNorm J ≤ ρ) {t : ℝ}
    (u : ℝ → Fin n → ℝ)
    (hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (J *ᵥ u s)) s)
    (hu0 : ∀ i : Fin (n - j), u 0 (dgkTailIndex hjn i) = 0)
    (ha : Continuous (fun s => u s (dgkHeadLast hj hjn)))
    (ha0 : ∀ s ∈ Set.Icc 0 t, 0 ≤ u s (dgkHeadLast hj hjn))
    (hβ : 0 ≤ J (dgkCutoff hj hjn) (dgkHeadLast hj hjn))
    (ht : 0 ≤ t) :
    u t (dgkCutoff hj hjn) ≤ J (dgkCutoff hj hjn) (dgkHeadLast hj hjn) *
      ∫ s : ℝ in 0..t, Real.exp ((t - s) * ρ) * u s (dgkHeadLast hj hjn) := by
  calc
    u t (dgkCutoff hj hjn) ≤ |u t (dgkCutoff hj hjn)| := le_abs_self _
    _ = |(fun i : Fin (n - j) => u t (dgkTailIndex hjn i)) (dgkTailFirst hjn)| := rfl
    _ ≤ ‖WithLp.toLp 2 (fun i : Fin (n - j) => u t (dgkTailIndex hjn i))‖ :=
      dgk_abs_apply_le_norm_toLp
        (fun i : Fin (n - j) => u t (dgkTailIndex hjn i)) (dgkTailFirst hjn)
    _ ≤ _ := dgk_norm_tail_le_integral_exp_of_tridiagonal hj hjn hJh hJ hρ u hu hu0
      ha ha0 hβ ht

/-- The predecessor of cutoff `j+1` is the first coordinate of the tail at cutoff `j`. -/
theorem dgkHeadLast_succ_eq_dgkCutoff {j n : ℕ} (hj : 0 < j)
    (hjsn : j + 1 < n) :
    dgkHeadLast (Nat.succ_pos j) hjsn = dgkCutoff hj (by omega) := by
  apply Fin.ext
  simp [dgkHeadLast, dgkCutoff, dgkTailIndex, dgkTailFirst]

/-- Full K1 for two successive interfaces of a tridiagonal curve. -/
theorem dgk_two_step_tail_bound_of_tridiagonal {j n : ℕ} (hj : 0 < j)
    (hjsn : j + 1 < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJ : NLAlib.IsTridiagonal J) {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hB : 0 ≤ B)
    (hρ : specNorm J ≤ ρ) (u : ℝ → Fin n → ℝ)
    (hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (J *ᵥ u s)) s)
    (hu0_outer : ∀ i : Fin (n - (j + 1)), u 0 (dgkTailIndex hjsn i) = 0)
    (hu0_inner : ∀ i : Fin (n - j), u 0 (dgkTailIndex (by omega : j < n) i) = 0)
    (ha : Continuous (fun s => u s (dgkHeadLast (Nat.succ_pos j) hjsn)))
    (hb : Continuous (fun s => u s (dgkHeadLast hj (by omega : j < n))))
    (ha0 : ∀ s ∈ Set.Icc 0 1, 0 ≤ u s (dgkHeadLast (Nat.succ_pos j) hjsn))
    (hb0 : ∀ s ∈ Set.Icc 0 1, 0 ≤ u s (dgkHeadLast hj (by omega : j < n)))
    (hβ : 0 ≤ J (dgkCutoff (Nat.succ_pos j) hjsn) (dgkHeadLast (Nat.succ_pos j) hjsn))
    (hγ : 0 ≤ J (dgkCutoff hj (by omega : j < n))
      (dgkHeadLast hj (by omega : j < n)))
    (hβρ : J (dgkCutoff (Nat.succ_pos j) hjsn) (dgkHeadLast (Nat.succ_pos j) hjsn) ≤ ρ / 2)
    (hγρ : J (dgkCutoff hj (by omega : j < n))
      (dgkHeadLast hj (by omega : j < n)) ≤ ρ / 2)
    (hb_le : ∀ r ∈ Set.Icc 0 1,
      u r (dgkHeadLast hj (by omega : j < n)) ≤ B) :
    ‖WithLp.toLp 2 (fun i : Fin (n - (j + 1)) => u 1 (dgkTailIndex hjsn i))‖ ≤
      (Real.exp ρ * ρ ^ 2 / 8) * B := by
  let β := J (dgkCutoff (Nat.succ_pos j) hjsn) (dgkHeadLast (Nat.succ_pos j) hjsn)
  let γ := J (dgkCutoff hj (by omega : j < n)) (dgkHeadLast hj (by omega : j < n))
  let a : ℝ → ℝ := fun s => u s (dgkHeadLast (Nat.succ_pos j) hjsn)
  let b : ℝ → ℝ := fun s => u s (dgkHeadLast hj (by omega : j < n))
  have houter : ‖WithLp.toLp 2 (fun i : Fin (n - (j + 1)) => u 1 (dgkTailIndex hjsn i))‖ ≤
      β * ∫ s : ℝ in 0..1, Real.exp ((1 - s) * ρ) * a s := by
    exact dgk_norm_tail_le_integral_exp_of_tridiagonal (Nat.succ_pos j) hjsn hJh hJ hρ
      u hu hu0_outer ha ha0 hβ zero_le_one
  have hinner : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a s ≤ γ * ∫ r : ℝ in 0..s, Real.exp ((s - r) * ρ) * b r := by
    intro s hs
    have hfirst := dgk_tail_first_le_integral_exp_of_tridiagonal hj
      (by omega : j < n) hJh hJ hρ u hu hu0_inner hb
      (fun r hr => hb0 r ⟨hr.1, hr.2.trans hs.2⟩) hγ hs.1
    calc
      a s = u s (dgkCutoff hj (by omega : j < n)) := by
        apply congrArg (u s)
        exact dgkHeadLast_succ_eq_dgkCutoff hj hjsn
      _ ≤ γ * ∫ r : ℝ in 0..s, Real.exp ((s - r) * ρ) * b r := hfirst
  exact two_step_exp_integral_bound_with_couplings hβ hγ hρ0 hB hβρ hγρ ha hb
    houter hinner hb_le

/-- Positive matrix exponential on the `z`-th coordinate vector. -/
noncomputable def dgkExpCurve {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (z : Fin n) (s : ℝ) :
    Fin n → ℝ :=
  exp (s • J) *ᵥ Pi.single z 1

theorem hasDerivAt_dgkExpCurve {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (z : Fin n) (s : ℝ) :
    HasDerivAt (fun r => WithLp.toLp 2 (dgkExpCurve J z r))
      (WithLp.toLp 2 (J *ᵥ dgkExpCurve J z s)) s := by
  exact hJh.hasDerivAt_toLp_exp_smul_mulVec (Pi.single z 1) s

theorem dgkExpCurve_zero_apply_of_ne {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {z q : Fin n} (hq : q ≠ z) : dgkExpCurve J z 0 q = 0 := by
  simp [dgkExpCurve, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, hq]

theorem dgkExpCurve_continuous_apply {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJh : J.IsHermitian) (z i : Fin n) : Continuous (fun s => dgkExpCurve J z s i) := by
  have hd : Differentiable ℝ (dgkExpCurve J z) := by
    intro s
    have h := hasDerivAt_dgkExpCurve hJh z s
    exact (hasDerivAt_ofLp_two h).differentiableAt
  exact (continuous_apply i).comp hd.continuous

theorem dgkCutoff_ne_dgkHeadLast {j n : ℕ} (hj : 0 < j) (hjn : j < n) :
    dgkCutoff hj hjn ≠ dgkHeadLast hj hjn := by
  intro heq
  have h := congrArg Fin.val heq
  simp [dgkCutoff, dgkHeadLast, dgkTailIndex, dgkTailFirst] at h
  omega

/-- K1 for a nonnegative, monotone exponential curve on a PSD Jacobi matrix. -/
theorem dgk_two_step_exp_tail_bound_of_nonneg_mono {j n : ℕ} (hj : 0 < j)
    (hjsn : j + 1 < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian) (hJ0 : J.PosSemidef)
    (hJ : NLAlib.IsTridiagonal J) (hJnonneg : ∀ i q, 0 ≤ J i q)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : specNorm J ≤ ρ) (z : Fin n)
    (hz_outer : ∀ i : Fin (n - (j + 1)), dgkTailIndex hjsn i ≠ z)
    (hz_inner : ∀ i : Fin (n - j), dgkTailIndex (by omega : j < n) i ≠ z)
    (hnonneg : ∀ s : ℝ, 0 ≤ s → ∀ i, 0 ≤ dgkExpCurve J z s i)
    (hmono : ∀ s ∈ Set.Icc 0 1, ∀ i, dgkExpCurve J z s i ≤ dgkExpCurve J z 1 i) :
    ‖WithLp.toLp 2 (fun i : Fin (n - (j + 1)) =>
      dgkExpCurve J z 1 (dgkTailIndex hjsn i))‖ ≤
      (Real.exp ρ * ρ ^ 2 / 8) * dgkExpCurve J z 1 (dgkHeadLast hj (by omega : j < n)) := by
  have hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (dgkExpCurve J z r))
      (WithLp.toLp 2 (J *ᵥ dgkExpCurve J z s)) s := hasDerivAt_dgkExpCurve hJh z
  have hu0_outer : ∀ i : Fin (n - (j + 1)), dgkExpCurve J z 0 (dgkTailIndex hjsn i) = 0 :=
    fun i => dgkExpCurve_zero_apply_of_ne J (hz_outer i)
  have hu0_inner : ∀ i : Fin (n - j),
      dgkExpCurve J z 0 (dgkTailIndex (by omega : j < n) i) = 0 :=
    fun i => dgkExpCurve_zero_apply_of_ne J (hz_inner i)
  have hβ0 : 0 ≤ J (dgkCutoff (Nat.succ_pos j) hjsn)
      (dgkHeadLast (Nat.succ_pos j) hjsn) := hJnonneg _ _
  have hγ0 : 0 ≤ J (dgkCutoff hj (by omega : j < n))
      (dgkHeadLast hj (by omega : j < n)) := hJnonneg _ _
  have hB0 : 0 ≤ dgkExpCurve J z 1 (dgkHeadLast hj (by omega : j < n)) :=
    hnonneg 1 zero_le_one _
  exact dgk_two_step_tail_bound_of_tridiagonal hj hjsn hJh hJ hρ0 hB0 hρ
    (dgkExpCurve J z) hu hu0_outer hu0_inner
    (dgkExpCurve_continuous_apply hJh z _) (dgkExpCurve_continuous_apply hJh z _)
    (fun s hs => hnonneg s hs.1 _) (fun s hs => hnonneg s hs.1 _)
    hβ0 hγ0
    (apply_le_half_of_posSemidef_of_specNorm_le hJ0 hρ
      (dgkCutoff_ne_dgkHeadLast (Nat.succ_pos j) hjsn))
    (apply_le_half_of_posSemidef_of_specNorm_le hJ0 hρ
      (dgkCutoff_ne_dgkHeadLast hj (by omega : j < n)))
    (fun r hr => hmono r hr _)

end TrailingCoordinates

end NLAlib
