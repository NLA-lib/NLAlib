/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.ResidualTest

/-!
# Rounding the GMRES stopping bound

The measured residual test in `NLAlib.Matrix.FinitePrecision.ResidualTest` needs an upper
enclosure of a scalar expression. With a common relative norm error budget $\rho$ and
unit roundoff $u$, evaluate the two nonnegative terms $\nu_r + \eta$ and $\delta\nu_x$,
add them, then multiply by a rounded literal for $1/((1-u)^4(1-\rho))$.
The literal is formed as a rational before conversion to a word. Every contribution
can lose a factor $1-u$ at each of four places, counting the literal and final product.
This also inflates the subtraction allowance $\eta$ by $1/(1-\rho)$.

## Main results

* `NLAlib.Ops.StdModel.le_dec_gmresStopUpper` proves the enclosure including literal rounding.
* `NLAlib.norm_sub_mulVec_le_of_gmresStopUpper_le` bounds the true residual when the decoded
  word passes the comparison. The matrix-vector and subtraction defects and the two measured
  norm contracts are still inputs. This is a scalar calculation under the standard relative
  error model, which excludes overflow and underflow.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

open Ops

variable {K : Type} {M : Machine K} {dec : K → ℝ} {u ρ : ℚ}

/-- The upper word
$\mathsf{gmresStopUpper}(M,u,\rho,\nu_r,\nu_x,\eta,\delta) :=
\mathrm{fl}(\mathrm{fl}(1/((1-u)^4(1-\rho)))\,
\mathrm{fl}(\mathrm{fl}(\nu_r+\eta)+\mathrm{fl}(\delta\nu_x)))$.
Here $u,\rho$ are fixed rational bounds in $[0,1)$. Only the final rational coefficient is
converted to a word. No printed source. -/
def gmresStopUpper (M : Machine K) (u ρ : ℚ) (νr νx η δ : K) : K :=
  M.mul (M.lit (1 / ((1 - u) ^ 4 * (1 - ρ)))) (M.add (M.add νr η) (M.mul δ νx))

/-- A nonnegative exact value loses at most a factor $1-u$ in a rounded operation. -/
private theorem mul_le_of_abs_sub_le {a z u : ℝ} (ha : 0 ≤ a)
    (h : |z - a| ≤ u * |a|) : (1 - u) * a ≤ z := by
  rw [abs_of_nonneg ha] at h
  linarith only [(abs_le.mp h).1]

/-- For nonnegative readings and allowances, the decoded
$\mathsf{gmresStopUpper}(M,u,\rho,\nu_r,\nu_x,\eta,\delta)$ encloses
$\nu_r/(1-\rho)+\eta+\delta\nu_x/(1-\rho)$ under the standard scalar model with
$0 \le u,\rho < 1$. No printed source. -/
theorem Ops.StdModel.le_dec_gmresStopUpper (hM : StdModel u dec M)
    (hu1 : (u : ℝ) < 1) (hρ : 0 ≤ (ρ : ℝ)) (hρ1 : (ρ : ℝ) < 1)
    {νr νx η δ : K} (hr : 0 ≤ dec νr) (hx : 0 ≤ dec νx) (hη : 0 ≤ dec η)
    (hδ : 0 ≤ dec δ) :
    dec νr / (1 - ρ) + dec η + dec δ * (dec νx / (1 - ρ)) ≤
      dec (gmresStopUpper M u ρ νr νx η δ) := by
  let c : ℚ := 1 / ((1 - u) ^ 4 * (1 - ρ))
  have hc : (c : ℝ) = 1 / ((1 - (u : ℝ)) ^ 4 * (1 - (ρ : ℝ))) := by
    dsimp [c]
    push_cast
    rfl
  have hp := sub_pos.mpr hu1
  have hq := sub_pos.mpr hρ1
  have hc0 : 0 ≤ (c : ℝ) := by rw [hc]; positivity
  have hl := mul_le_of_abs_sub_le hc0 (hM.lit c)
  have hl0 := (mul_nonneg hp.le hc0).trans hl
  have ha := mul_le_of_abs_sub_le (add_nonneg hr hη) (hM.add νr η)
  have hb := mul_le_of_abs_sub_le (mul_nonneg hδ hx) (hM.mul δ νx)
  have hab := add_le_add ha hb
  rw [← mul_add] at hab
  have hs0 := (mul_nonneg hp.le (add_nonneg (add_nonneg hr hη) (mul_nonneg hδ hx))).trans hab
  have hs := (mul_le_mul_of_nonneg_left hab hp.le).trans
    (mul_le_of_abs_sub_le hs0 (hM.add _ _))
  have hs' := mul_nonneg hp.le (mul_nonneg hp.le
    (add_nonneg (add_nonneg hr hη) (mul_nonneg hδ hx)))
  have hfinal := mul_le_of_abs_sub_le (mul_nonneg hl0 (hs'.trans hs)) (hM.mul _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (mul_le_mul hl hs hs' hl0) hp.le).trans hfinal)
  rw [hc]
  have hη' : dec η ≤ dec η / (1 - ρ) := by
    apply (le_div_iff₀ hq).mpr
    nlinarith only [mul_nonneg hη hρ]
  refine (add_le_add (add_le_add le_rfl hη') le_rfl).trans_eq ?_
  field_simp

/-- **The rounded residual comparison.** Let the stored residual approximate
$\mathbf{b}-\mathbf{y}$ within $\eta$, where $\mathbf{y}$ approximates
$\mathbf{A}\mathbf{x}$ within $\delta\|\mathbf{x}\|$. Suppose both norm readings have
relative error budgets bounded by $\rho<1$, and the standard scalar model holds with
unit roundoff $u<1$. If the decoded
$\mathsf{gmresStopUpper}(M,u,\rho,\nu_r,\nu_x,\eta,\delta)$ is at most the decoded
tolerance $\tau$, then $\|\mathbf{b}-\mathbf{A}\mathbf{x}\|\le\tau$.
No printed source.
Result: gmres-measured-residual-test
-/
theorem norm_sub_mulVec_le_of_gmresStopUpper_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {x r : ℕ → K} {y b : Fin m → ℝ} {νr νx η δ tol : K} {dr sr dx sx : ℝ}
    (hM : StdModel u dec M) (hu1 : (u : ℝ) < 1) (hρ1 : (ρ : ℝ) < 1)
    (hδ : 0 ≤ dec δ)
    (hmv : ‖WithLp.toLp 2 (A *ᵥ (fun i : Fin n => dec (x i)) - y)‖ ≤
      dec δ * ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖)
    (hsub : ‖WithLp.toLp 2 (b - y - (fun i : Fin m => dec (r i)))‖ ≤ dec η)
    (hr : IsNrm2Err dec dr sr m r νr) (hdr : 0 ≤ dr) (hsr : 0 ≤ sr)
    (herrr : sr * Real.sqrt (1 + dr) + Real.sqrt dr ≤ ρ)
    (hx : IsNrm2Err dec dx sx n x νx) (hdx : 0 ≤ dx) (hsx : 0 ≤ sx)
    (herrx : sx * Real.sqrt (1 + dx) + Real.sqrt dx ≤ ρ)
    (hcmp : dec (gmresStopUpper M u ρ νr νx η δ) ≤ dec tol) :
    ‖WithLp.toLp 2 (b - A *ᵥ (fun i : Fin n => dec (x i)))‖ ≤ dec tol := by
  have hρ := (add_nonneg (mul_nonneg hsr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans herrr
  have hnr := norm_toLp_le_div_of_isNrm2Err hr hdr hsr herrr hρ1
  have hnx := norm_toLp_le_div_of_isNrm2Err hx hdx hsx herrx hρ1
  have hνr : 0 ≤ dec νr := by
    simpa using (le_div_iff₀ (sub_pos.mpr hρ1)).mp ((norm_nonneg _).trans hnr)
  have hνx : 0 ≤ dec νx := by
    simpa using (le_div_iff₀ (sub_pos.mpr hρ1)).mp ((norm_nonneg _).trans hnx)
  exact norm_sub_mulVec_le_of_isNrm2Err hδ hmv hsub hr hdr hsr herrr hρ1 hx hdx hsx herrx hρ1
    (hM.le_dec_gmresStopUpper hu1 hρ hρ1 hνr hνx ((norm_nonneg _).trans hsub) hδ) hcmp

end NLAlib
