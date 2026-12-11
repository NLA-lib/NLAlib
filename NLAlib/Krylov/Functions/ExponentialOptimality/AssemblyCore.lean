/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ExpCalculusCore
public import NLAlib.Krylov.Functions.ExponentialOptimality.LanczosConnection
public import NLAlib.Krylov.Functions.ExponentialOptimality.PolyDefect

/-!
# Assembly lemmas for exponential optimality of Lanczos-FA

This file defines the polynomial exponential defect and its supremum over a time
interval.  It also isolates the order-theoretic and past-grade parts of the proof of
Druskin--Greenbaum--Knizhnerman, equation (45), from the analytic estimate.

## Main results

* `PolyLe`
* `expPolyDefect`
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder NNReal
open Polynomial
open NLAlib

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Real polynomials whose natural degree is at most `d`. -/
abbrev PolyLe (d : ℕ) := {p : ℝ[X] // p.natDegree ≤ d}

instance (d : ℕ) : Nonempty (PolyLe d) := ⟨⟨0, by simp⟩⟩

/-- The error incurred by one polynomial at time `s`. -/
noncomputable def expPolyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (p : ℝ[X]) : ℝ :=
  ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-s * x)) A *ᵥ b - aeval A p *ᵥ b)‖

/-- Best polynomial approximation error at time `s`, over degrees at most `d`. -/
noncomputable def expDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (d : ℕ) : ℝ :=
  ⨅ p : PolyLe d, expPolyDefect A b s p

/-- The exponential defect is the shared `polyDefectNat`, specialized to the negative
exponential. -/
theorem expDefect_eq_polyDefectNat (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (d : ℕ) :
    expDefect A b s d = polyDefectNat A b (fun x => Real.exp (-s * x)) d := rfl

/-- Supremum of a real-valued function over the interval `[0,t]`. -/
noncomputable def dgkIntervalSup (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ s : ↥(Set.Icc 0 t), f s

/-- A pointwise upper bound on the interval makes an indexed family bounded above. -/
theorem bddAbove_range_of_interval_le {f : ℝ → ℝ} {t C : ℝ}
    (h : ∀ s : ↥(Set.Icc 0 t), f s ≤ C) :
    BddAbove (Set.range (fun s : ↥(Set.Icc 0 t) => f s)) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact h s

/-- Every value in the interval is bounded by the interval supremum, once the family has
any uniform upper bound. -/
theorem le_dgkIntervalSup {f : ℝ → ℝ} {t C : ℝ}
    (h : ∀ s : ↥(Set.Icc 0 t), f s ≤ C) (s : ↥(Set.Icc 0 t)) :
    f s ≤ dgkIntervalSup f t :=
  le_ciSup (bddAbove_range_of_interval_le h) s

/-- A pointwise upper bound also bounds the interval supremum for nonnegative `t`. -/
theorem dgkIntervalSup_le {f : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ s : ↥(Set.Icc 0 t), f s ≤ C) : dgkIntervalSup f t ≤ C := by
  let s : ↥(Set.Icc 0 t) := ⟨0, ⟨le_rfl, ht⟩⟩
  let _ : Nonempty ↥(Set.Icc 0 t) := ⟨s⟩
  exact ciSup_le h

/-- The time monotonicity used in F8, kept in pointwise form for Duhamel's uniform bound. -/
theorem le_const_of_le_time_mul {z : ℝ → ℝ} {t factor D : ℝ}
    (hfactor : 0 ≤ factor) (hD : 0 ≤ D)
    (hz : ∀ s : ↥(Set.Icc 0 t), z s ≤ s * (factor * D)) :
    ∀ s : ↥(Set.Icc 0 t), z s ≤ factor * (t * D) := by
  intro s
  calc
    z s ≤ s * (factor * D) := hz s
    _ ≤ t * (factor * D) :=
      mul_le_mul_of_nonneg_right s.property.2 (mul_nonneg hfactor hD)
    _ = factor * (t * D) := by ring

/-- Residual boundedness from its Lanczos scalar factorization and a uniform entry bound. -/
theorem bddAbove_range_residual {R z : ℝ → ℝ} {t γ beta C : ℝ}
    (hγ : 0 ≤ γ) (hbeta : 0 ≤ beta)
    (hR : ∀ s : ↥(Set.Icc 0 t), R s = γ * beta * z s)
    (hz : ∀ s : ↥(Set.Icc 0 t), z s ≤ C) :
    BddAbove (Set.range (fun s : ↥(Set.Icc 0 t) => R s)) := by
  apply bddAbove_range_of_interval_le (C := γ * beta * C)
  intro s
  rw [hR s]
  exact mul_le_mul_of_nonneg_left (hz s) (mul_nonneg hγ hbeta)

/-- Every residual value is bounded by its interval supremum in the setting of F4. -/
theorem residual_le_dgkIntervalSup {R z : ℝ → ℝ} {t γ beta C : ℝ}
    (hγ : 0 ≤ γ) (hbeta : 0 ≤ beta)
    (hR : ∀ s : ↥(Set.Icc 0 t), R s = γ * beta * z s)
    (hz : ∀ s : ↥(Set.Icc 0 t), z s ≤ C) (s : ↥(Set.Icc 0 t)) :
    R s ≤ dgkIntervalSup R t :=
  le_ciSup (bddAbove_range_residual hγ hbeta hR hz) s

/-- Supremum of `expDefect` over the interval `[0,t]`. -/
noncomputable def peakExpDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (t : ℝ) (d : ℕ) : ℝ :=
  ⨆ s : ↥(Set.Icc 0 t), expDefect A b s d

@[simp] theorem expPolyDefect_nonneg (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (p : ℝ[X]) :
    0 ≤ expPolyDefect A b s p := norm_nonneg _

theorem bddBelow_range_expPolyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (d : ℕ) :
    BddBelow (Set.range (fun p : PolyLe d => expPolyDefect A b s p)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact expPolyDefect_nonneg _ _ _ _

theorem expDefect_nonneg (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (d : ℕ) :
    0 ≤ expDefect A b s d := by
  exact le_ciInf fun p => expPolyDefect_nonneg _ _ _ _

theorem expDefect_le_expPolyDefect (A : Matrix n n 𝕜) (b : n → 𝕜) (s : ℝ) (d : ℕ)
    (p : PolyLe d) : expDefect A b s d ≤ expPolyDefect A b s p := by
  exact ciInf_le (bddBelow_range_expPolyDefect A b s d) p

/-- The exponential is a contraction on a positive semidefinite matrix for nonnegative
time. -/
theorem _root_.Matrix.PosSemidef.norm_exp_mulVec_le {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (b : n → 𝕜) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-s * x)) A *ᵥ b)‖ ≤
      ‖WithLp.toLp 2 b‖ := by
  calc
    _ ≤ specNorm (cfc (fun x => Real.exp (-s * x)) A) * ‖WithLp.toLp 2 b‖ :=
      norm_toLp_mulVec_le _ _
    _ ≤ 1 * ‖WithLp.toLp 2 b‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply hA.isHermitian.specNorm_cfc_le zero_le_one
      intro x hx
      have hx0 : 0 ≤ x := hA.spectrum_subset_Ici hx
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by
        simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hs hx0))
    _ = ‖WithLp.toLp 2 b‖ := one_mul _

/-- At nonnegative time the zero polynomial bounds the best defect by `‖b‖`. -/
theorem expDefect_le_norm {A : Matrix n n 𝕜} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (b : n → 𝕜) (d : ℕ) : expDefect A b s d ≤ ‖WithLp.toLp 2 b‖ := by
  let p : PolyLe d := ⟨0, by simp⟩
  calc
    expDefect A b s d ≤ expPolyDefect A b s p := expDefect_le_expPolyDefect _ _ _ _ p
    _ = ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-s * x)) A *ᵥ b)‖ := by
      simp [expPolyDefect, p]
    _ ≤ ‖WithLp.toLp 2 b‖ := hA.norm_exp_mulVec_le hs b

theorem bddAbove_range_expDefect {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ}
    (_ht : 0 ≤ t) (b : n → 𝕜) (d : ℕ) :
    BddAbove (Set.range (fun s : ↥(Set.Icc 0 t) => expDefect A b s d)) := by
  refine ⟨‖WithLp.toLp 2 b‖, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact expDefect_le_norm hA s.property.1 b d

/-- Every defect on `[0,t]` is at most its peak. -/
theorem expDefect_le_peakExpDefect {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) (b : n → 𝕜) (d : ℕ) (s : ↥(Set.Icc 0 t)) :
    expDefect A b s d ≤ peakExpDefect A b t d := by
  exact le_ciSup (bddAbove_range_expDefect hA ht b d) s

theorem peakExpDefect_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) (b : n → 𝕜) (d : ℕ) : 0 ≤ peakExpDefect A b t d := by
  let s : ↥(Set.Icc 0 t) := ⟨0, ⟨le_rfl, ht⟩⟩
  exact (expDefect_nonneg A b s d).trans (expDefect_le_peakExpDefect hA ht b d s)

/-- The peak defect is also bounded by `‖b‖`. -/
theorem peakExpDefect_le_norm {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ}
    (ht : 0 ≤ t) (b : n → 𝕜) (d : ℕ) : peakExpDefect A b t d ≤ ‖WithLp.toLp 2 b‖ := by
  let s : ↥(Set.Icc 0 t) := ⟨0, ⟨le_rfl, ht⟩⟩
  let _ : Nonempty ↥(Set.Icc 0 t) := ⟨s⟩
  exact ciSup_le fun r => expDefect_le_norm hA r.property.1 b d

/-- Convert a bound against every polynomial defect into a bound against the best defect. -/
theorem le_mul_expDefect_of_forall {E C : ℝ} (hC : 0 ≤ C)
    {A : Matrix n n 𝕜} {b : n → 𝕜} {s : ℝ} {d : ℕ}
    (h : ∀ p : PolyLe d, E ≤ C * expPolyDefect A b s p) :
    E ≤ C * expDefect A b s d := by
  rw [expDefect, Real.mul_iInf_of_nonneg hC]
  exact le_ciInf h

/-- Convert a bound against every polynomial defect on `[0,t]` into the peak-defect bound. -/
theorem le_mul_peakExpDefect_of_forall {E C : ℝ} (hC : 0 ≤ C)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {b : n → 𝕜} {t : ℝ} (ht : 0 ≤ t) {d : ℕ}
    (h : ∀ (s : ↥(Set.Icc 0 t)) (p : PolyLe d), E ≤ C * expPolyDefect A b s p) :
    E ≤ C * peakExpDefect A b t d := by
  let s : ↥(Set.Icc 0 t) := ⟨0, ⟨le_rfl, ht⟩⟩
  calc
    E ≤ C * expDefect A b s d := le_mul_expDefect_of_forall hC (h s)
    _ ≤ C * peakExpDefect A b t d :=
      mul_le_mul_of_nonneg_left (expDefect_le_peakExpDefect hA ht b d s) hC

/-- The coefficient part of the DGK constant: if the outgoing coupling is at most `a`
and the matching-family factor is at most `3*a`, their product is at most `3*a²`. -/
theorem coupling_mul_factor_le {a beta factor : ℝ} (hbeta0 : 0 ≤ beta)
    (hfactor0 : 0 ≤ factor) (hbeta : beta ≤ a) (hfactor : factor ≤ 3 * a) :
    beta * factor ≤ 3 * a ^ 2 := by
  calc
    beta * factor ≤ a * (3 * a) :=
      mul_le_mul hbeta hfactor hfactor0 (hbeta0.trans hbeta)
    _ = 3 * a ^ 2 := by ring

/-- The matching-family coefficient has the exact bound used in equation (45). -/
theorem two_norm_add_coupling_le {a normT beta : ℝ} (hnormT0 : 0 ≤ normT)
    (hnormT : normT ≤ a) (hbeta : beta ≤ a) :
    2 * normT + beta ≤ 3 * a := by
  have ha : 0 ≤ a := hnormT0.trans hnormT
  nlinarith

/-- Abstract scalar form of the final DGK chain.  `H` is a uniform residual entry bound,
`Y` its time-integrated comparison, and `D` a uniform upper bound for the scaled best
polynomial defects. -/
theorem dgk_scalar_assembly {E t H Y D a beta factor : ℝ}
    (ht : 0 ≤ t) (hbeta0 : 0 ≤ beta) (hfactor0 : 0 ≤ factor) (hD0 : 0 ≤ D)
    (hbeta : beta ≤ a) (hfactor : factor ≤ 3 * a)
    (hE : E ≤ t * H) (hH : H ≤ beta * factor * Y) (hY : Y ≤ t * D) :
    E ≤ 3 * a ^ 2 * t ^ 2 * D := by
  have hY' : beta * factor * Y ≤ beta * factor * (t * D) :=
    mul_le_mul_of_nonneg_left hY (mul_nonneg hbeta0 hfactor0)
  have hE' : E ≤ t * (beta * factor * (t * D)) :=
    hE.trans (mul_le_mul_of_nonneg_left (hH.trans hY') ht)
  have hcoeff := coupling_mul_factor_le hbeta0 hfactor0 hbeta hfactor
  calc
    E ≤ t * (beta * factor * (t * D)) := hE'
    _ ≤ t * ((3 * a ^ 2) * (t * D)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ht hD0)) ht
    _ = 3 * a ^ 2 * t ^ 2 * D := by ring

/-- Scalar DGK assembly with the initial-vector norm `γ` retained explicitly.  Here `D` is
the peak defect in the tridiagonal coordinates; the final right-hand side is scaled by `γ`. -/
theorem dgk_scalar_assembly_scaled {E t H Y D a γ beta factor : ℝ}
    (ht : 0 ≤ t) (hγ0 : 0 ≤ γ) (hbeta0 : 0 ≤ beta) (hfactor0 : 0 ≤ factor)
    (hD0 : 0 ≤ D) (hbeta : beta ≤ a) (hfactor : factor ≤ 3 * a)
    (hE : E ≤ t * H) (hH : H ≤ γ * beta * Y) (hY : Y ≤ factor * (t * D)) :
    E ≤ 3 * a ^ 2 * t ^ 2 * (γ * D) := by
  have hH' : H ≤ γ * beta * (factor * (t * D)) :=
    hH.trans (mul_le_mul_of_nonneg_left hY (mul_nonneg hγ0 hbeta0))
  have hE' : E ≤ t * (γ * beta * (factor * (t * D))) :=
    hE.trans (mul_le_mul_of_nonneg_left hH' ht)
  have hcoeff := coupling_mul_factor_le hbeta0 hfactor0 hbeta hfactor
  calc
    E ≤ t * (γ * beta * (factor * (t * D))) := hE'
    _ = t * ((γ * (beta * factor)) * (t * D)) := by ring
    _ ≤ t * ((γ * (3 * a ^ 2)) * (t * D)) := by
      apply mul_le_mul_of_nonneg_left _ ht
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff hγ0) (mul_nonneg ht hD0)
    _ = 3 * a ^ 2 * t ^ 2 * (γ * D) := by ring

/-- A pointwise multiplicative identification of all polynomial defects identifies their
infima. -/
theorem expDefect_eq_mul_of_forall {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} {b : n → 𝕜} {x : r → 𝕜} {s : ℝ} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p : PolyLe d, expPolyDefect A b s p = c * expPolyDefect T x s p) :
    expDefect A b s d = c * expDefect T x s d := by
  calc
    expDefect A b s d = ⨅ p : PolyLe d, c * expPolyDefect T x s p := by
      exact iInf_congr h
    _ = c * expDefect T x s d := (Real.mul_iInf_of_nonneg hc _).symm

/-- The same multiplicative identification, after taking the supremum over a time interval. -/
theorem peakExpDefect_eq_mul_of_forall {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} {b : n → 𝕜} {x : r → 𝕜} {t : ℝ} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (s : ↥(Set.Icc 0 t)) (p : PolyLe d),
      expPolyDefect A b s p = c * expPolyDefect T x s p) :
    peakExpDefect A b t d = c * peakExpDefect T x t d := by
  calc
    peakExpDefect A b t d = ⨆ s : ↥(Set.Icc 0 t), c * expDefect T x s d := by
      exact iSup_congr fun s => expDefect_eq_mul_of_forall hc (h s)
    _ = c * peakExpDefect T x t d := (Real.mul_iSup_of_nonneg hc _).symm

/-- F2 for peak defects, specialized to the full-grade Lanczos frame. -/
theorem peakExpDefect_lanczosTridiagonal {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (b : n → 𝕜) {q : ℕ} (hq : q + 1 = krylovGrade A b) (t : ℝ) (d : ℕ) :
    peakExpDefect A b t d = ‖WithLp.toLp 2 b‖ *
      peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t d := by
  apply peakExpDefect_eq_mul_of_forall (norm_nonneg _)
  intro s p
  exact hA.norm_toLp_cfc_mulVec_sub_aeval_mulVec_eq_of_grade_eq
    (fun x => Real.exp (-(s : ℝ) * x)) (p : ℝ[X]) b hq

/-- Multiplication by a nonnegative scalar commutes with the peak-defect supremum. -/
theorem mul_peakExpDefect {γ : ℝ} (hγ : 0 ≤ γ) (A : Matrix n n 𝕜) (b : n → 𝕜)
    (t : ℝ) (d : ℕ) :
    γ * peakExpDefect A b t d = ⨆ s : ↥(Set.Icc 0 t), γ * expDefect A b s d := by
  exact Real.mul_iSup_of_nonneg hγ _

/-- Complete F2--F8 assembly from the raw scalar residual/entry estimates and the pointwise
frame identification of polynomial defects. -/
theorem norm_exp_sub_lanczosFA_le_of_scalar_assembly {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} (hT0 : T.PosSemidef) {b : n → 𝕜} {x : r → 𝕜}
    {γ H Y beta factor : ℝ} (hγ0 : 0 ≤ γ) (hbeta0 : 0 ≤ beta)
    (hfactor0 : 0 ≤ factor) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hbeta : beta ≤ specNorm A) (hfactor : factor ≤ 3 * specNorm A)
    (hE : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤ t * H)
    (hH : H ≤ γ * beta * Y)
    (hY : Y ≤ factor * (t * peakExpDefect T x t (k - 3)))
    (hscale : ∀ (s : ↥(Set.Icc 0 t)) (p : PolyLe (k - 3)),
      expPolyDefect A b s p = γ * expPolyDefect T x s p) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t (k - 3) := by
  have hD0 : 0 ≤ peakExpDefect T x t (k - 3) := peakExpDefect_nonneg hT0 ht x (k - 3)
  have hscalar := dgk_scalar_assembly_scaled ht hγ0 hbeta0 hfactor0 hD0
    hbeta hfactor hE hH hY
  have hpeak : peakExpDefect A b t (k - 3) = γ * peakExpDefect T x t (k - 3) :=
    peakExpDefect_eq_mul_of_forall hγ0 hscale
  rw [hpeak]
  exact hscalar

/-- Interval-supremum version of F2--F8 assembly.  `R` is the residual norm and `z` the
absolute value of the last tridiagonal entry. -/
theorem norm_exp_sub_lanczosFA_le_of_interval_estimates {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix n n 𝕜} {T : Matrix r r 𝕜} (hT0 : T.PosSemidef) {b : n → 𝕜} {x : r → 𝕜}
    {γ beta factor : ℝ} (R z : ℝ → ℝ) (hγ0 : 0 ≤ γ) (hbeta0 : 0 ≤ beta)
    (hfactor0 : 0 ≤ factor) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hbeta : beta ≤ specNorm A) (hfactor : factor ≤ 3 * specNorm A)
    (hE : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤ t * dgkIntervalSup R t)
    (hR : ∀ s : ↥(Set.Icc 0 t), R s = γ * beta * z s)
    (hz : ∀ s : ↥(Set.Icc 0 t), z s ≤ s * (factor * peakExpDefect T x t (k - 3)))
    (hscale : ∀ (s : ↥(Set.Icc 0 t)) (p : PolyLe (k - 3)),
      expPolyDefect A b s p = γ * expPolyDefect T x s p) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t (k - 3) := by
  have hD0 : 0 ≤ peakExpDefect T x t (k - 3) := peakExpDefect_nonneg hT0 ht x (k - 3)
  have hH : dgkIntervalSup R t ≤ γ * beta * dgkIntervalSup z t := by
    apply le_of_eq
    calc
      dgkIntervalSup R t = dgkIntervalSup (fun s => γ * beta * z s) t := iSup_congr hR
      _ = γ * beta * dgkIntervalSup z t :=
        (Real.mul_iSup_of_nonneg (mul_nonneg hγ0 hbeta0) _).symm
  have hY : dgkIntervalSup z t ≤ factor * (t * peakExpDefect T x t (k - 3)) :=
    dgkIntervalSup_le ht (le_const_of_le_time_mul hfactor0 hD0 hz)
  exact norm_exp_sub_lanczosFA_le_of_scalar_assembly hT0 hγ0 hbeta0 hfactor0 ht
    hbeta hfactor hE hH hY hscale

/-- Lanczos-specialized F2--F8 assembly.  The scalar hypotheses about the starting norm, the
Lanczos couplings, and the full compression are proved here; only Duhamel and the F6/F7
comparison remain as inputs. -/
theorem norm_exp_sub_lanczosFA_le_of_lanczos_interval_estimates
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) (R z : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hE : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤ t * dgkIntervalSup R t)
    (hR : ∀ s : ↥(Set.Icc 0 t), R s = ‖WithLp.toLp 2 b‖ *
      (lanczosState A b k).beta * z s)
    (hz : ∀ s : ↥(Set.Icc 0 t), z s ≤ s *
      ((2 * specNorm (lanczosTridiagonal A b (q + 1)) +
        (lanczosState A b (k - 1)).beta) *
        peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t (k - 3))) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t (k - 3) := by
  refine norm_exp_sub_lanczosFA_le_of_interval_estimates
    (hA0.posSemidef_lanczosTridiagonal b (q + 1)) R z
    (norm_nonneg _) (lanczosState_beta_nonneg A b k)
    (add_nonneg (mul_nonneg (by norm_num) (specNorm_nonneg _))
      (lanczosState_beta_nonneg A b (k - 1))) ht
    (hA.lanczosState_beta_le_specNorm b k)
    (two_norm_add_coupling_le (specNorm_nonneg _)
      (hA.specNorm_lanczosTridiagonal_le b (by omega))
      (hA.lanczosState_beta_le_specNorm b (k - 1))) hE hR hz ?_
  intro s p
  exact hA.norm_toLp_cfc_mulVec_sub_aeval_mulVec_eq_of_grade_eq
    (fun x => Real.exp (-(s : ℝ) * x)) (p : ℝ[X]) b hq

/-- The exact-past-grade branch, separated from the substantive `k ≤ krylovGrade` estimate. -/
theorem norm_exp_sub_lanczosFA_le_peak_of_le_of_krylovGrade_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (b : n → 𝕜) {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (hmain : k ≤ krylovGrade A b →
      ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
          lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
        3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t (k - 3)) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k)‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t (k - 3) := by
  rcases le_total (krylovGrade A b) k with hgrade | hgrade
  · have hexact := hA.isHermitian.lanczosFA_eq_cfc_mulVec_of_krylovGrade_le
      (fun x => Real.exp (-t * x)) hgrade
    rw [show cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b k = 0 by rw [hexact, sub_self]]
    simp only [WithLp.toLp_zero, norm_zero]
    exact mul_nonneg (by positivity) (peakExpDefect_nonneg hA ht b (k - 3))
  · exact hmain hgrade

end NLAlib


open Filter MeasureTheory NormedSpace
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NLAlib

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r]

/-- A rectangular matrix as a real continuous linear map between Euclidean spaces. -/
noncomputable def toEuclideanMulVecCLMReal (Q : Matrix n r 𝕜) :
    EuclideanSpace 𝕜 r →L[ℝ] EuclideanSpace 𝕜 n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Q *ᵥ x.ofLp)
      map_add' := by
        intro x y
        simp [Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := by
        intro c x
        simp [Matrix.mulVec_smul, WithLp.toLp_smul] }

omit [DecidableEq n] [DecidableEq r] in
@[simp] theorem toEuclideanMulVecCLMReal_toLp (Q : Matrix n r 𝕜) (x : r → 𝕜) :
    toEuclideanMulVecCLMReal Q (WithLp.toLp 2 x) = WithLp.toLp 2 (Q *ᵥ x) := rfl

omit [DecidableEq n] in
/-- Differentiating an exponential Krylov curve after applying a fixed matrix. -/
theorem hasDerivAt_toLp_mulVec_cfc_exp_neg_mulVec (Q : Matrix n r 𝕜)
    {T : Matrix r r 𝕜} (hT : T.IsHermitian) (x : r → 𝕜) (s : ℝ) :
    HasDerivAt (fun u : ℝ => WithLp.toLp 2
      (Q *ᵥ (cfc (fun y => Real.exp (-u * y)) T *ᵥ x)))
      (-WithLp.toLp 2 (Q *ᵥ (T *ᵥ
        (cfc (fun y => Real.exp (-s * y)) T *ᵥ x)))) s := by
  have h := hT.hasDerivAt_toLp_cfc_exp_neg_mulVec x s
  have hmap := (hasDerivAt_const s (toEuclideanMulVecCLMReal Q)).clm_apply h
  simpa [Matrix.mulVec_neg] using hmap

variable {A : Matrix n n 𝕜}

/-- The starting-normalized Lanczos frame. -/
noncomputable def normalizedLanczosMatrix (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) :
    Matrix n (Fin (j + 1)) 𝕜 :=
  (‖WithLp.toLp 2 b‖ : 𝕜) • lanczosMatrix A b (j + 1)

/-- The tridiagonal action represented in the normalized Lanczos frame. -/
noncomputable def normalizedLanczosAction (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) (s : ℝ) :
    n → 𝕜 :=
  normalizedLanczosMatrix A b j *ᵥ
    (lanczosTridiagonal A b (j + 1) *ᵥ
      (cfc (fun x => Real.exp (-s * x)) (lanczosTridiagonal A b (j + 1)) *ᵥ
        Pi.single 0 1))

/-- The residual `A*u_k` minus its compressed tridiagonal action. -/
noncomputable def lanczosExpResidual (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) (s : ℝ) :
    n → 𝕜 :=
  A *ᵥ lanczosFA A (fun x => Real.exp (-s * x)) b (j + 1) -
    normalizedLanczosAction A b j s

/-- Derivative of the Lanczos-FA exponential approximation. -/
theorem hasDerivAt_toLp_lanczosFA_exp (hA : A.IsHermitian) (b : n → 𝕜) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2
      (lanczosFA A (fun x => Real.exp (-r * x)) b (j + 1)))
      (-WithLp.toLp 2 (normalizedLanczosAction A b j s)) s := by
  have hT := hA.isHermitian_lanczosTridiagonal b (j + 1)
  have h := hasDerivAt_toLp_mulVec_cfc_exp_neg_mulVec
    (normalizedLanczosMatrix A b j) hT (Pi.single 0 1) s
  simpa only [normalizedLanczosAction, normalizedLanczosMatrix, Matrix.smul_mulVec,
    hA.lanczosFA_eq_lanczosMatrix] using h

omit [DecidableEq n] in
/-- Derivative of the normalized tridiagonal action. -/
theorem hasDerivAt_toLp_normalizedLanczosAction (hA : A.IsHermitian) (b : n → 𝕜)
    (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2 (normalizedLanczosAction A b j r))
      (-WithLp.toLp 2 ((normalizedLanczosMatrix A b j *
        lanczosTridiagonal A b (j + 1)) *ᵥ
          (lanczosTridiagonal A b (j + 1) *ᵥ
            (cfc (fun x => Real.exp (-s * x)) (lanczosTridiagonal A b (j + 1)) *ᵥ
              Pi.single 0 1)))) s := by
  have hT := hA.isHermitian_lanczosTridiagonal b (j + 1)
  have h := hasDerivAt_toLp_mulVec_cfc_exp_neg_mulVec
    (normalizedLanczosMatrix A b j * lanczosTridiagonal A b (j + 1)) hT
    (Pi.single 0 1) s
  simpa only [normalizedLanczosAction, ← Matrix.mulVec_mulVec] using h

/-- Derivative of `A` applied to the Lanczos-FA exponential approximation. -/
theorem hasDerivAt_toLp_mulVec_lanczosFA_exp (hA : A.IsHermitian) (b : n → 𝕜)
    (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2
      (A *ᵥ lanczosFA A (fun x => Real.exp (-r * x)) b (j + 1)))
      (-WithLp.toLp 2 (A *ᵥ normalizedLanczosAction A b j s)) s := by
  have h := (hasDerivAt_const s (toEuclideanCLMReal A)).clm_apply
    (hasDerivAt_toLp_lanczosFA_exp hA b j s)
  simpa using h

end NLAlib

namespace NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Derivative of the explicit Lanczos residual curve. -/
theorem hasDerivAt_toLp_lanczosExpResidual (hA : A.IsHermitian) (b : n → 𝕜)
    (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2 (lanczosExpResidual A b j r))
      (-WithLp.toLp 2 (A *ᵥ normalizedLanczosAction A b j s) +
        WithLp.toLp 2 ((normalizedLanczosMatrix A b j *
          lanczosTridiagonal A b (j + 1)) *ᵥ
            (lanczosTridiagonal A b (j + 1) *ᵥ
              (cfc (fun x => Real.exp (-s * x)) (lanczosTridiagonal A b (j + 1)) *ᵥ
                Pi.single 0 1)))) s := by
  have h := (hasDerivAt_toLp_mulVec_lanczosFA_exp hA b j s).sub
    (hasDerivAt_toLp_normalizedLanczosAction hA b j s)
  simpa only [← WithLp.toLp_sub, sub_neg_eq_add] using! h

/-- The explicit Lanczos residual is continuous. -/
theorem continuous_lanczosExpResidual (hA : A.IsHermitian) (b : n → 𝕜) (j : ℕ) :
    Continuous (fun s : ℝ => WithLp.toLp 2 (lanczosExpResidual A b j s)) := by
  apply Differentiable.continuous (𝕜 := ℝ)
  intro s
  exact (hasDerivAt_toLp_lanczosExpResidual hA b j s).differentiableAt

/-- The full exponential error satisfies `e' = -A e - g` for the explicit residual `g`. -/
theorem hasDerivAt_toLp_exp_sub_lanczosFA (hA : A.IsHermitian) (b : n → 𝕜)
    (j : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => WithLp.toLp 2
      (cfc (fun x => Real.exp (-r * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-r * x)) b (j + 1)))
      (-toEuclideanCLMReal A (WithLp.toLp 2
        (cfc (fun x => Real.exp (-s * x)) A *ᵥ b -
          lanczosFA A (fun x => Real.exp (-s * x)) b (j + 1))) -
        WithLp.toLp 2 (lanczosExpResidual A b j s)) s := by
  have h := (hA.hasDerivAt_toLp_cfc_exp_neg_mulVec b s).sub
    (hasDerivAt_toLp_lanczosFA_exp hA b j s)
  have heq : (fun r : ℝ => WithLp.toLp 2
      (cfc (fun x => Real.exp (-r * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-r * x)) b (j + 1))) =ᶠ[𝓝 s]
      ((fun r : ℝ => WithLp.toLp 2 (cfc (fun x => Real.exp (-r * x)) A *ᵥ b)) -
        (fun r : ℝ => WithLp.toLp 2
          (lanczosFA A (fun x => Real.exp (-r * x)) b (j + 1)))) :=
    Filter.Eventually.of_forall fun r => WithLp.toLp_sub 2 _ _
  have h' := h.congr_of_eventuallyEq heq
  apply h'.congr_deriv
  simp only [WithLp.toLp_sub, lanczosExpResidual, map_sub, toEuclideanCLMReal_toLp]
  abel

/-- F5: Duhamel's bound for the exponential Lanczos error. -/
theorem norm_exp_sub_lanczosFA_le_of_residual_bound (hA0 : A.PosSemidef) (b : n → 𝕜)
    (j : ℕ) {C t : ℝ} (hC : ∀ s ∈ Set.Icc 0 t,
      ‖WithLp.toLp 2 (lanczosExpResidual A b j s)‖ ≤ C) (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b (j + 1))‖ ≤ t * C := by
  rw [mul_comm]
  exact norm_le_mul_of_hasDerivAt (toEuclideanCLMReal A)
    (fun s : ℝ => WithLp.toLp 2
      (cfc (fun x => Real.exp (-s * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-s * x)) b (j + 1)))
    (fun s : ℝ => WithLp.toLp 2 (lanczosExpResidual A b j s))
    (fun s => hasDerivAt_toLp_exp_sub_lanczosFA hA0.isHermitian b j s)
    (continuous_lanczosExpResidual hA0.isHermitian b j)
    (by rw [hA0.isHermitian.cfc_exp_neg_sub_lanczosFA_zero b (Nat.succ_pos j),
      WithLp.toLp_zero])
    (fun _ ha => hA0.norm_exp_smul_toEuclideanCLMReal_le_one ha) hC ht

/-- F4: the exact norm of the explicit Lanczos exponential residual. -/
theorem norm_lanczosExpResidual (hA : A.IsHermitian) (b : n → 𝕜) (j : ℕ) (s : ℝ) :
    ‖WithLp.toLp 2 (lanczosExpResidual A b j s)‖ =
      ‖WithLp.toLp 2 b‖ * (lanczosState A b (j + 1)).beta *
        ‖(cfc (fun x => Real.exp (-s * x)) (lanczosTridiagonal A b (j + 1)) *ᵥ
          Pi.single 0 1) (Fin.last j)‖ := by
  simpa only [lanczosExpResidual, normalizedLanczosAction, normalizedLanczosMatrix,
    Matrix.smul_mulVec] using hA.norm_toLp_lanczosFA_residual
      (fun x => Real.exp (-s * x)) b j

end NLAlib


namespace NLAlib

open NLAlib

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜}

/-- Norm of the final coordinate of the compressed exponential Krylov vector. -/
noncomputable def lanczosLastEntryNorm (A : Matrix n n 𝕜) (b : n → 𝕜) (j : ℕ) (s : ℝ) : ℝ :=
  ‖(cfc (fun x => Real.exp (-s * x)) (lanczosTridiagonal A b (j + 1)) *ᵥ
    Pi.single 0 1) (Fin.last j)‖

/-- The full DGK estimate, with F4/F5 already discharged.  Only the F6/F7 entry comparison
remains as a hypothesis. -/
theorem norm_exp_sub_lanczosFA_succ_le_of_entry_bound
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hA0 : A.PosSemidef) (b : n → 𝕜) {q : ℕ}
    (hq : q + 1 = krylovGrade A b) (j : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ s : ↥(Set.Icc 0 t), lanczosLastEntryNorm A b j s ≤ s *
      ((2 * specNorm (lanczosTridiagonal A b (q + 1)) + (lanczosState A b j).beta) *
        peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t
          ((j + 1) - 3))) :
    ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b (j + 1))‖ ≤
      3 * specNorm A ^ 2 * t ^ 2 * peakExpDefect A b t ((j + 1) - 3) := by
  let R : ℝ → ℝ := fun s => ‖WithLp.toLp 2 (lanczosExpResidual A b j s)‖
  let z : ℝ → ℝ := lanczosLastEntryNorm A b j
  have hT0 := hA0.posSemidef_lanczosTridiagonal b (q + 1)
  have hD0 := peakExpDefect_nonneg hT0 ht (Pi.single 0 1) ((j + 1) - 3)
  have hfactor0 : 0 ≤ 2 * specNorm (lanczosTridiagonal A b (q + 1)) +
      (lanczosState A b j).beta :=
    add_nonneg (mul_nonneg (by norm_num) (specNorm_nonneg _))
      (lanczosState_beta_nonneg A b j)
  have hzc : ∀ s : ↥(Set.Icc 0 t), z s ≤
      (2 * specNorm (lanczosTridiagonal A b (q + 1)) + (lanczosState A b j).beta) *
        (t * peakExpDefect (lanczosTridiagonal A b (q + 1)) (Pi.single 0 1) t
          ((j + 1) - 3)) :=
    le_const_of_le_time_mul hfactor0 hD0 hz
  have hR : ∀ s : ↥(Set.Icc 0 t), R s = ‖WithLp.toLp 2 b‖ *
      (lanczosState A b (j + 1)).beta * z s := by
    intro s
    exact norm_lanczosExpResidual hA b j s
  have hE : ‖WithLp.toLp 2 (cfc (fun x => Real.exp (-t * x)) A *ᵥ b -
        lanczosFA A (fun x => Real.exp (-t * x)) b (j + 1))‖ ≤ t * dgkIntervalSup R t := by
    apply norm_exp_sub_lanczosFA_le_of_residual_bound hA0 b j _ ht
    intro s hs
    exact residual_le_dgkIntervalSup (norm_nonneg _)
      (lanczosState_beta_nonneg A b (j + 1)) hR hzc ⟨s, hs⟩
  exact norm_exp_sub_lanczosFA_le_of_lanczos_interval_estimates hA hA0 b hq R z ht hE hR hz

end NLAlib
