/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ExponentialOptimality

/-!
# Growing-Duhamel estimates for the max-free error--tail bounds

The corrected full-system ODE expresses the Lanczos exponential error as a positive
rank-one forcing integral.  This file proves the associated growing-propagator
estimates, compares that integral with the positive tail integral, and assembles the
resulting max-free exponential-factor fallback.  The older two-step quadratic assembly
is included as well; all estimates are at time one only, with no earlier-time supremum.

## Main results

* `norm_le_mul_of_hasDerivAt_of_propagator_bound`
* `norm_le_of_hasDerivAt_unit_of_propagator_bound`
-/

@[expose] public section

namespace NLAlib

open Filter MeasureTheory NormedSpace
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private noncomputable local instance : NormedAddCommGroup (V →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup

private noncomputable local instance : NormedSpace ℝ (V →L[ℝ] V) :=
  ContinuousLinearMap.toNormedSpace

private noncomputable local instance : NormedAlgebra ℝ (V →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAlgebra

/-- Duhamel's formula with a uniform propagator bound instead of contractivity. -/
theorem norm_le_mul_of_hasDerivAt_of_propagator_bound
    (L : V →L[ℝ] V) (e g : ℝ → V) {R C t : ℝ}
    (he : ∀ s, HasDerivAt e (-L (e s) - g s) s) (hg : Continuous g) (he0 : e 0 = 0)
    (hR : 0 ≤ R) (hexp : ∀ a ∈ Set.Icc (-t) 0, ‖exp (a • L)‖ ≤ R)
    (hC : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ C) (ht : 0 ≤ t) :
    ‖e t‖ ≤ R * C * t := by
  rw [eq_neg_integral_exp_mul_of_hasDerivAt L e g t he hg he0, norm_neg]
  calc
    ‖∫ s : ℝ in 0..t, exp ((s - t) • L) (g s)‖
        ≤ (R * C) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      have ha : s - t ∈ Set.Icc (-t) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc
        ‖exp ((s - t) • L) (g s)‖ ≤ ‖exp ((s - t) • L)‖ * ‖g s‖ :=
          (exp ((s - t) • L)).le_opNorm (g s)
        _ ≤ R * C := mul_le_mul (hexp _ ha) (hC s ⟨hs.1.le, hs.2⟩)
          (norm_nonneg _) hR
    _ = R * C * t := by rw [sub_zero, abs_of_nonneg ht]

/-- The endpoint-one form used by the head and tail recursions. -/
theorem norm_le_of_hasDerivAt_unit_of_propagator_bound
    (L : V →L[ℝ] V) (e g : ℝ → V) {R C : ℝ}
    (he : ∀ s, HasDerivAt e (-L (e s) - g s) s) (hg : Continuous g) (he0 : e 0 = 0)
    (hR : 0 ≤ R) (hexp : ∀ a ∈ Set.Icc (-1 : ℝ) 0, ‖exp (a • L)‖ ≤ R)
    (hC : ∀ s ∈ Set.Icc 0 1, ‖g s‖ ≤ C) :
    ‖e 1‖ ≤ R * C := by
  have h := norm_le_mul_of_hasDerivAt_of_propagator_bound (t := (1 : ℝ)) L e g he hg he0 hR
    (fun a ha => hexp a ha) (fun s hs => hC s hs) zero_le_one
  norm_num at h
  exact h

/-- Difference of two driven exponential equations, with a growing full-system
propagator.  The second curve solves the same equation with the forcing removed. -/
theorem norm_sub_le_of_hasDerivAt_unit
    (L : V →L[ℝ] V) (u v f : ℝ → V) {R C : ℝ}
    (hu : ∀ s, HasDerivAt u (L (u s)) s)
    (hv : ∀ s, HasDerivAt v (L (v s) - f s) s)
    (hf : Continuous f) (huv0 : u 0 = v 0)
    (hR : 0 ≤ R) (hgrowth : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖exp (r • L)‖ ≤ R)
    (hf_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f s‖ ≤ C) :
    ‖u 1 - v 1‖ ≤ R * C := by
  let w : ℝ → V := fun s => u s - v s
  have hw (s : ℝ) : HasDerivAt w (-(-L) (w s) - (-f) s) s := by
    have h := (hu s).sub (hv s)
    change HasDerivAt (fun r => u r - v r) (L (u s) - (L (v s) - f s)) s at h
    change HasDerivAt (fun r => u r - v r) (-(-L) (u s - v s) - (-f) s) s
    convert h using 1
    simp only [neg_apply, map_sub, Pi.neg_apply]
    abel
  have hw0 : w 0 = 0 := by simp [w, huv0]
  have hexp : ∀ a ∈ Set.Icc (-1 : ℝ) 0, ‖exp (a • (-L))‖ ≤ R := by
    intro a ha
    have h := hgrowth (-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
    simpa only [smul_neg, neg_smul, neg_neg] using h
  have h := norm_le_of_hasDerivAt_unit_of_propagator_bound (-L) w (-f) hw hf.neg hw0 hR
    hexp (fun s hs => by simpa only [Pi.neg_apply, norm_neg] using hf_le s hs)
  simpa only [w] using h

/-- Rank-one version of the exponential difference estimate on the unit interval. -/
theorem norm_sub_le_exp_mul_of_hasDerivAt_unit_rankOne
    (L : V →L[ℝ] V) (u v : ℝ → V) (a : ℝ → ℝ) (z : V) {β ρ x : ℝ}
    (hu : ∀ s, HasDerivAt u (L (u s)) s)
    (hv : ∀ s, HasDerivAt v (L (v s) - (β * a s) • z) s)
    (ha : Continuous a) (ha0 : ∀ s, 0 ≤ a s) (hz : ‖z‖ = 1)
    (huv0 : u 0 = v 0) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hgrowth : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖exp (r • L)‖ ≤ Real.exp (r * ρ))
    (ha_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, a s ≤ x) :
    ‖u 1 - v 1‖ ≤ (Real.exp ρ * β) * x := by
  let f : ℝ → V := fun s => (β * a s) • z
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hR : 0 ≤ Real.exp ρ := (Real.exp_pos _).le
  have hgrowth' : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖exp (r • L)‖ ≤ Real.exp ρ := by
    intro r hr
    apply (hgrowth r hr).trans (Real.exp_le_exp.mpr _)
    have := mul_le_mul_of_nonneg_left hr.2 hρ
    nlinarith
  have hf_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f s‖ ≤ β * x := by
    intro s hs
    simp only [f, norm_smul, hz, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hβ (ha0 s))]
    exact mul_le_mul_of_nonneg_left (ha_le s hs) hβ
  have h := norm_sub_le_of_hasDerivAt_unit L u v f hu (fun s => by
    simpa only [f] using hv s) hf huv0 hR hgrowth' hf_le
  simpa only [mul_assoc] using h

/-- Two semigroups whose difference acts as a rank-one forcing on the second orbit.
This is the abstract form of full-Jacobi versus block-truncated Jacobi evolution. -/
theorem norm_exp_sub_exp_le_exp_mul_of_unit_rankOne
    (L M : V →L[ℝ] V) (x₀ : V) (a : ℝ → ℝ) (z : V) {β ρ x : ℝ}
    (hLM : ∀ s, (L - M) (exp (s • M) x₀) = (β * a s) • z)
    (ha : Continuous a) (ha0 : ∀ s, 0 ≤ a s) (hz : ‖z‖ = 1)
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hgrowth : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖exp (r • L)‖ ≤ Real.exp (r * ρ))
    (ha_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, a s ≤ x) :
    ‖exp L x₀ - exp M x₀‖ ≤ (Real.exp ρ * β) * x := by
  let u : ℝ → V := fun s => exp (s • L) x₀
  let v : ℝ → V := fun s => exp (s • M) x₀
  have hu (s : ℝ) : HasDerivAt u (L (u s)) s := by
    have h := (hasDerivAt_exp_smul_const' L s).clm_apply (hasDerivAt_const s x₀)
    simpa only [u, mul_apply_eq_comp, map_zero, add_zero] using h
  have hv (s : ℝ) : HasDerivAt v (L (v s) - (β * a s) • z) s := by
    have h := (hasDerivAt_exp_smul_const' M s).clm_apply (hasDerivAt_const s x₀)
    have h' : HasDerivAt v (M (v s)) s := by
      simpa only [v, mul_apply_eq_comp, map_zero, add_zero] using h
    convert h' using 1
    rw [← hLM s]
    simp only [sub_apply]
    abel
  have huv0 : u 0 = v 0 := by simp [u, v]
  have h := norm_sub_le_exp_mul_of_hasDerivAt_unit_rankOne L u v a z hu hv ha ha0 hz
    huv0 hβ hρ hgrowth ha_le
  simpa only [u, v, one_smul] using h

/-- Compose the two one-interface estimates used in the backward head recursion. -/
theorem head_le_exp_two_mul_of_two_steps
    {head x u rho beta beta' : ℝ} (hbeta : 0 ≤ beta)
    (hhead : head ≤ (Real.exp rho * beta) * x)
    (hx : x ≤ (Real.exp rho * beta') * u) :
    head ≤ Real.exp (2 * rho) * (beta * beta') * u := by
  have hcoef : 0 ≤ Real.exp rho * beta := mul_nonneg (Real.exp_pos _).le hbeta
  calc
    head ≤ (Real.exp rho * beta) * x := hhead
    _ ≤ (Real.exp rho * beta) * ((Real.exp rho * beta') * u) :=
      mul_le_mul_of_nonneg_left hx hcoef
    _ = Real.exp (2 * rho) * (beta * beta') * u := by
      rw [show 2 * rho = rho + rho by ring, Real.exp_add]
      ring

/-- Compare a growing-Duhamel integral with the positive Tail integral.  The diagonal
lower bound for the Tail propagator and entrywise domination turn the source integral
into the first Tail entry, hence into the Tail norm. -/
theorem error_le_exp_mul_of_integral_comparison
    {E β ρ q T : ℝ} {a b : ℝ → ℝ}
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a s)
    (hab : ∀ s ∈ Set.Icc (0 : ℝ) 1, a s ≤ b s)
    (hE : E ≤ β * ∫ s : ℝ in (0 : ℝ)..1, Real.exp ((1 - s) * ρ) * a s)
    (hq : β * ∫ s : ℝ in (0 : ℝ)..1, b s ≤ q) (hqT : q ≤ T) :
    E ≤ Real.exp ρ * T := by
  have hab_int : (∫ s : ℝ in (0 : ℝ)..1, a s) ≤ ∫ s : ℝ in (0 : ℝ)..1, b s := by
    exact intervalIntegral.integral_mono_on zero_le_one (ha.intervalIntegrable 0 1)
      (hb.intervalIntegrable 0 1) hab
  have hweighted : (∫ s : ℝ in (0 : ℝ)..1, Real.exp ((1 - s) * ρ) * a s) ≤
      Real.exp ρ * ∫ s : ℝ in (0 : ℝ)..1, a s := by
    calc
      (∫ s : ℝ in (0 : ℝ)..1, Real.exp ((1 - s) * ρ) * a s)
          ≤ ∫ s : ℝ in (0 : ℝ)..1, Real.exp ρ * a s := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous (fun s : ℝ => Real.exp ((1 - s) * ρ) * a s)).intervalIntegrable
            0 1)
          ((by fun_prop : Continuous (fun s : ℝ => Real.exp ρ * a s)).intervalIntegrable 0 1)
        intro s hs
        apply mul_le_mul_of_nonneg_right _ (ha0 s hs)
        apply Real.exp_le_exp.mpr
        have hsp := mul_nonneg hs.1 hρ
        nlinarith
      _ = Real.exp ρ * ∫ s : ℝ in (0 : ℝ)..1, a s := by
        rw [intervalIntegral.integral_const_mul]
  calc
    E ≤ β * ∫ s : ℝ in (0 : ℝ)..1, Real.exp ((1 - s) * ρ) * a s := hE
    _ ≤ β * (Real.exp ρ * ∫ s : ℝ in (0 : ℝ)..1, a s) :=
      mul_le_mul_of_nonneg_left hweighted hβ
    _ = Real.exp ρ * (β * ∫ s : ℝ in (0 : ℝ)..1, a s) := by ring
    _ ≤ Real.exp ρ * (β * ∫ s : ℝ in (0 : ℝ)..1, b s) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hab_int hβ
    _ ≤ Real.exp ρ * q := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    _ ≤ Real.exp ρ * T := mul_le_mul_of_nonneg_left hqT (Real.exp_pos _).le

/-- Integrate a scalar lower bound on a derivative over the unit interval.  In the
Jacobi application `q` is the first Tail coordinate and every other term in its matrix
row is entrywise nonnegative. -/
theorem mul_integral_le_of_hasDerivAt_unit
    (q q' b : ℝ → ℝ) (β : ℝ)
    (hq : ∀ s, HasDerivAt q (q' s) s) (hq' : Continuous q') (hb : Continuous b)
    (hq0 : q 0 = 0) (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, β * b s ≤ q' s) :
    β * ∫ s : ℝ in (0 : ℝ)..1, b s ≤ q 1 := by
  have hmono : (∫ s : ℝ in (0 : ℝ)..1, β * b s) ≤ ∫ s : ℝ in (0 : ℝ)..1, q' s := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous (fun s : ℝ => β * b s)).intervalIntegrable 0 1)
      (hq'.intervalIntegrable 0 1)
    exact hle
  have hftc : (∫ s : ℝ in (0 : ℝ)..1, q' s) = q 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (fun s _hs => hq s) (hq'.intervalIntegrable 0 1)
    simpa only [hq0, sub_zero] using h
  rw [hftc] at hmono
  simpa only [intervalIntegral.integral_const_mul] using hmono

/-- The sharper max-free fallback obtained from `E ≤ exp ρ * E_k` and K1. -/
theorem maxFree_exp_integral_scalar_assembly
    {E Ek rho head Ekm2 Ekm3 : ℝ}
    (herror : E ≤ Real.exp rho * Ek)
    (hK1 : Ek ≤ (Real.exp rho * rho ^ 2 / 8) * head)
    (hhead : head ≤ Ekm2) (hEkm2 : Ekm2 ≤ Ekm3) :
    E ≤ (Real.exp (2 * rho) * rho ^ 2 / 8) * Ekm3 := by
  calc
    E ≤ Real.exp rho * Ek := herror
    _ ≤ Real.exp rho * ((Real.exp rho * rho ^ 2 / 8) * head) :=
      mul_le_mul_of_nonneg_left hK1 (Real.exp_pos _).le
    _ = (Real.exp (2 * rho) * rho ^ 2 / 8) * head := by
      rw [show 2 * rho = rho + rho by ring, Real.exp_add]
      ring
    _ ≤ (Real.exp (2 * rho) * rho ^ 2 / 8) * Ekm3 :=
      mul_le_mul_of_nonneg_left (hhead.trans hEkm2) (by positivity)

/-- Version of the sharper fallback using directly the estimate of the preceding head
entry by the degree-`k-3` defect. -/
theorem maxFree_exp_integral_scalar_assembly_of_head_le
    {E Ek rho head D : ℝ} (herror : E ≤ Real.exp rho * Ek)
    (hK1 : Ek ≤ (Real.exp rho * rho ^ 2 / 8) * head) (hhead : head ≤ D) :
    E ≤ (Real.exp (2 * rho) * rho ^ 2 / 8) * D :=
  maxFree_exp_integral_scalar_assembly herror hK1 hhead le_rfl

/-- Coarsening of the sharper exponential-factor fallback in the spectral-band
parameter. -/
theorem maxFree_exp_integral_scalar_coarsen
    {E rho t a D : ℝ} (hrho : 0 ≤ rho) (hD : 0 ≤ D)
    (hrho_le : rho ≤ t * a)
    (h : E ≤ (Real.exp (2 * rho) * rho ^ 2 / 8) * D) :
    E ≤ (Real.exp (2 * (t * a)) * (t * a) ^ 2 / 8) * D := by
  have he : Real.exp (2 * rho) ≤ Real.exp (2 * (t * a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrho_le (by norm_num))
  have hs : rho ^ 2 ≤ (t * a) ^ 2 := pow_le_pow_left₀ hrho hrho_le 2
  have hp : Real.exp (2 * rho) * rho ^ 2 ≤ Real.exp (2 * (t * a)) * (t * a) ^ 2 :=
    mul_le_mul he hs (sq_nonneg rho) (Real.exp_pos _).le
  calc
    E ≤ (Real.exp (2 * rho) * rho ^ 2 / 8) * D := h
    _ ≤ (Real.exp (2 * (t * a)) * (t * a) ^ 2 / 8) * D := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (by norm_num)) hD

/-- Quadratic assembly of the two growing-Duhamel estimates.  Here `B` is the product
of the two couplings across the interfaces, `u` is the preceding head entry, and `D` is
any larger defect. -/
theorem maxFree_scalar_assembly_exp_two
    {E head tail rho B u D : ℝ}
    (hE : 0 ≤ E) (hhead : 0 ≤ head) (htail : 0 ≤ tail)
    (hrho : 0 ≤ rho) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (hdecomp : E ^ 2 = head ^ 2 + tail ^ 2)
    (hhead_le : head ≤ Real.exp (2 * rho) * B * u)
    (htail_le : tail ≤ (Real.exp rho * B / 2) * u)
    (hu_le : u ≤ D) :
    E ≤ Real.exp (2 * rho) * B * Real.sqrt (5 / 4) * D := by
  let H := Real.exp (2 * rho) * B * u
  have hcoef : 0 ≤ Real.exp (2 * rho) * B := by positivity
  have hH : 0 ≤ H := mul_nonneg hcoef hu
  have hexp : Real.exp rho ≤ Real.exp (2 * rho) := Real.exp_le_exp.mpr (by linarith)
  have htail_half : tail ≤ H / 2 := by
    calc
      tail ≤ (Real.exp rho * B / 2) * u := htail_le
      _ ≤ (Real.exp (2 * rho) * B / 2) * u := by
        apply mul_le_mul_of_nonneg_right _ hu
        apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_right hexp hB
      _ = H / 2 := by simp only [H]; ring
  have hhead_sq : head ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hhead hhead_le 2
  have htail_sq : tail ^ 2 ≤ (H / 2) ^ 2 :=
    pow_le_pow_left₀ htail htail_half 2
  have hsq : E ^ 2 ≤ (5 / 4 : ℝ) * H ^ 2 := by
    rw [hdecomp]
    nlinarith
  have hE_le : E ≤ Real.sqrt (5 / 4) * H := by
    have h := (Real.le_sqrt hE (by positivity :
      0 ≤ (5 / 4 : ℝ) * H ^ 2)).mpr hsq
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 4), Real.sqrt_sq hH] at h
  have hHD : H ≤ Real.exp (2 * rho) * B * D :=
    mul_le_mul_of_nonneg_left hu_le hcoef
  calc
    E ≤ Real.sqrt (5 / 4) * H := hE_le
    _ ≤ Real.sqrt (5 / 4) * (Real.exp (2 * rho) * B * D) :=
      mul_le_mul_of_nonneg_left hHD (Real.sqrt_nonneg _)
    _ = Real.exp (2 * rho) * B * Real.sqrt (5 / 4) * D := by ring

/-- Insert the coupling bound `B ≤ rho² / 4` and coarsen the spectral-band parameter to
`t * a`.  This is the complete scalar part of the max-free fallback theorem. -/
theorem maxFree_scalar_assembly_exp_two_coarsen
    {E head tail rho B u D t a : ℝ}
    (hE : 0 ≤ E) (hhead : 0 ≤ head) (htail : 0 ≤ tail)
    (hrho : 0 ≤ rho) (hB : 0 ≤ B) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (hdecomp : E ^ 2 = head ^ 2 + tail ^ 2)
    (hhead_le : head ≤ Real.exp (2 * rho) * B * u)
    (htail_le : tail ≤ (Real.exp rho * B / 2) * u)
    (hu_le : u ≤ D) (hB_le : B ≤ rho ^ 2 / 4)
    (hrho_le : rho ≤ t * a) :
    E ≤ Real.exp (2 * (t * a)) * (t ^ 2 * a ^ 2 / 4) *
      Real.sqrt (5 / 4) * D := by
  have hmain := maxFree_scalar_assembly_exp_two hE hhead htail hrho hB hu
    hdecomp hhead_le htail_le hu_le
  have hpow : rho ^ 2 ≤ (t * a) ^ 2 := pow_le_pow_left₀ hrho hrho_le 2
  have hexp : Real.exp (2 * rho) ≤ Real.exp (2 * (t * a)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : Real.exp (2 * rho) * B ≤ Real.exp (2 * (t * a)) * (t ^ 2 * a ^ 2 / 4) := by
    calc
      Real.exp (2 * rho) * B ≤ Real.exp (2 * rho) * (rho ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hB_le (Real.exp_pos _).le
      _ ≤ Real.exp (2 * (t * a)) * (rho ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ Real.exp (2 * (t * a)) * ((t * a) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by norm_num))
          (Real.exp_pos _).le
      _ = Real.exp (2 * (t * a)) * (t ^ 2 * a ^ 2 / 4) := by ring
  calc
    E ≤ Real.exp (2 * rho) * B * Real.sqrt (5 / 4) * D := hmain
    _ ≤ (Real.exp (2 * (t * a)) * (t ^ 2 * a ^ 2 / 4)) *
        Real.sqrt (5 / 4) * D := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)) hD
    _ = Real.exp (2 * (t * a)) * (t ^ 2 * a ^ 2 / 4) *
        Real.sqrt (5 / 4) * D := rfl

end NLAlib
