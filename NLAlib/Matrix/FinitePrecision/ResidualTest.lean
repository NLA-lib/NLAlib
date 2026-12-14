/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.ForMathlib.Analysis.Real.SqrtPerturbation
public import NLAlib.Matrix.Basic.MatvecOracle
public import NLAlib.Ops.Blas.Dot
public import NLAlib.Ops.Catalog.Operator

/-!
# Residual bounds from computed products and Euclidean norms

The starting residual, the correction to an iterate and the residual audit each need
a normwise error bound. The following estimates apply to arbitrary approximate solutions
of a linear system.

**The norm.** `NLAlib.Ops.nrm2SumRoutine` forms the squares, the sum and the square root; its
judgment `NLAlib.Ops.nrm2SumRoutine_meets` assumes the standard scalar model and a summation
contract with nonnegative error budgets. It gives
`NLAlib.Ops.IsNrm2Err` with the summation error
$e_d = (1 + u)(1 + e_s(n)) - 1$ and the root error $e_s = u$. The relation is
`∃ σ, IsDotErr e_d n x x σ ∧ (0 ≤ dec σ → |dec v - √(dec σ)| ≤ e_s √(dec σ))`, and
`NLAlib.Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le` turns it into a bound on the distance between the
decoded returned word and the Euclidean norm, of the form
$\lvert v - \|\mathbf{x}\|\rvert \le (e_s\sqrt{1 + e_d} + \sqrt{e_d})\|\mathbf{x}\|$.

**The matrix-vector product.** `NLAlib.Ops.matvecErrorRel dec A δ` is the normwise contract of
the operation
`NLAlib.Ops.OperatorOp.matvec`: the decoded output block satisfies
$\|\mathbf{A}\mathbf{x} - \mathbf{y}\| \le \delta\|\mathbf{x}\|$, and
`NLAlib.Ops.IsMatvec` states that the interpretation satisfies it on every input block.
`NLAlib.norm_sub_mulVec_le_of_norm_mulVec_sub_le` composes one such block with the residual audit
of `NLAlib.abs_norm_sub_mulVec_sub_norm_audit_le`: the audited residual
$\mathbf{b} - \mathbf{y}$ is within $\delta\|\mathbf{x}\|$ of the true one, so the audit's
tolerance is $\delta\|\mathbf{x}\|$.

**Stopping with measured norms.** The stored residual block can differ from
$\mathbf{b} - \mathbf{y}$ by up to $\eta$ in Euclidean norm. Each decoded norm reading
$\nu$ with relative error at most $\rho < 1$ gives an upper bound $\nu/(1-\rho)$.
A caller must enclose the sum of the resulting allowances from above when rounding the
test value. Comparing an uncorrected norm against the tolerance can stop too early.

What is *not* here: the step from a judgment (`Routine.Meets`) or a contract
(`Interp.Satisfies`) to the decoded values of one particular call. The relations below hold of
every admissible call of the operation, and a caller that runs one call still has to instantiate
the relation at the block it passed and the block it read, which is the certificate layer of
`docs/contributing/routines.md`. The statements below are what that layer delivers.

## Main results

* `NLAlib.MatvecOracle.norm_sub_sub_mulVec_le`: reconstruction with an oracle product.
* `NLAlib.MatvecOracle.abs_norm_sub_mulVec_sub_norm_le`: the residual gap.

* `NLAlib.Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le`: the `nrm2` relation as a relative error of
  the decoded returned word against the Euclidean norm.
* `NLAlib.Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le_of_sum`: the same at the constants of
  `NLAlib.Ops.nrm2SumRoutine_meets`.
* `NLAlib.norm_sub_mulVec_le_of_norm_mulVec_sub_le`: a decoded matvec output discharges the
  audit defect.
* `NLAlib.norm_sub_mulVec_le_of_norm_audit_le`: the stopping test with exact norms.
* `NLAlib.norm_toLp_le_div_of_isNrm2Err`: an upper bound from a decoded norm reading.
* `NLAlib.norm_sub_mulVec_le_of_isNrm2Err`: the stopping test with two measured norms,
  rounded subtraction and an upper enclosure for the final comparison.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

open Ops

section Oracle

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-! ### The reconstruction defect and the audited residual -/

/-- The reconstruction defect of an oracle product: if the returned iterate is
$\hat{\mathbf{x}} = \mathbf{x}_0 + f(\mathbf{y}) + \mathbf{e}$ with $f$ a matrix-vector oracle
for $\mathbf{V}$ and $\|\mathbf{e}\| \le \delta_a$, then
$$\|\hat{\mathbf{x}} - \mathbf{x}_0 - \mathbf{V}\mathbf{y}\| \le
\varepsilon_{\mathbf{V}}\|\mathbf{V}\|_2\|\mathbf{y}\| + \delta_a \,.$$
The first term is the oracle's relative error, the second the rounding of the additions that
form $\mathbf{x}_0 + \mathbf{V}\mathbf{y}$. -/
theorem MatvecOracle.norm_sub_sub_mulVec_le {p : Type*} [Fintype p] {V : Matrix n p 𝕜}
    (oV : MatvecOracle V) {xhat x₀ : n → 𝕜} {y : p → 𝕜} {e : n → 𝕜} {δa : ℝ}
    (hrec : xhat = x₀ + oV.mulVec y + e) (he : ‖WithLp.toLp 2 e‖ ≤ δa) :
    ‖WithLp.toLp 2 (xhat - x₀ - V *ᵥ y)‖ ≤
      oV.ε * specNorm V * ‖WithLp.toLp 2 y‖ + δa := by
  have hdec : xhat - x₀ - V *ᵥ y = (oV.mulVec y - V *ᵥ y) + e := by
    rw [hrec]; abel
  rw [hdec]
  refine (EuclideanSpace.norm_toLp_add_le _ _).trans ?_
  have h1 : ‖WithLp.toLp 2 (oV.mulVec y - V *ᵥ y)‖ ≤
      oV.ε * specNorm V * ‖WithLp.toLp 2 y‖ := by
    rw [show oV.mulVec y - V *ᵥ y = -(V *ᵥ y - oV.mulVec y) by abel]
    simpa only [WithLp.toLp_neg, norm_neg] using oV.norm_sub_mulVec_le y
  linarith

/-- The audit gap of a computed true residual: if the audited residual r̂ is within δ of
$\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}$, then the two norms differ by at most δ. This is the
statement a true-residual stopping test reads: the audited norm plus its own rounding bounds the
true residual. -/
theorem abs_norm_sub_mulVec_sub_norm_audit_le {A : Matrix n n 𝕜} {b xhat rhat : n → 𝕜} {δ : ℝ}
    (h : ‖WithLp.toLp 2 (rhat - (b - A *ᵥ xhat))‖ ≤ δ) :
    |‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ - ‖WithLp.toLp 2 rhat‖| ≤ δ := by
  have hdec : rhat = (b - A *ᵥ xhat) + (rhat - (b - A *ᵥ xhat)) := by abel
  have hup : ‖WithLp.toLp 2 rhat‖ ≤ ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ + δ := by
    rw [hdec]
    exact (EuclideanSpace.norm_toLp_add_le _ _).trans (by linarith)
  have hdown : ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤ ‖WithLp.toLp 2 rhat‖ + δ := by
    have hsub : b - A *ᵥ xhat = rhat - (rhat - (b - A *ᵥ xhat)) := by abel
    rw [hsub]
    exact (EuclideanSpace.norm_toLp_sub_le _ _).trans (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- **Audit gap with a rounded matrix-vector product**: if the audited residual is
$\hat{\mathbf{r}} = \mathbf{b} - f(\hat{\mathbf{x}})$ with $f$ a matrix-vector oracle for
$\mathbf{A}$, then the audit gap is the oracle's own relative error,
$$\lvert\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| - \|\hat{\mathbf{r}}\|\rvert \le
\varepsilon_{\mathbf{A}}\|\mathbf{A}\|_2\|\hat{\mathbf{x}}\| \,.$$
The subtraction inside the audit is exact in this model; the product is the only rounded step.
No printed source.
Result: gmres-audit-oracle
-/
theorem MatvecOracle.abs_norm_sub_mulVec_sub_norm_le {A : Matrix n n 𝕜} (oA : MatvecOracle A)
    {b xhat : n → 𝕜} :
    |‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ - ‖WithLp.toLp 2 (b - oA.mulVec xhat)‖| ≤
      oA.ε * specNorm A * ‖WithLp.toLp 2 xhat‖ := by
  refine abs_norm_sub_mulVec_sub_norm_audit_le ?_
  have hdec : b - oA.mulVec xhat - (b - A *ᵥ xhat) = A *ᵥ xhat - oA.mulVec xhat := by abel
  rw [hdec]
  exact oA.norm_sub_mulVec_le xhat

end Oracle

variable {K : Type} {n : ℕ}

/-! ### The norm -/

/-- The Euclidean norm of the decoded block is the root of the sum of the decoded squares. -/
private theorem norm_toLp_sq_eq_sum_range (x : ℕ → ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin n => x i)‖ ^ 2 = ∑ k ∈ Finset.range n, (x k) ^ 2 := by
  rw [EuclideanSpace.norm_toLp_sq_eq_sum_sq, Fin.sum_univ_eq_sum_range (fun k => x k ^ 2)]

/-- **The error of the decoded `nrm2` word**: the relation `NLAlib.Ops.IsNrm2Err` of a squared
sum within $e_d$ relative and a root within $e_s$ relative bounds the decoded returned word by
$$\lvert v - \|\mathbf{x}\|\rvert \le (e_s\sqrt{1 + e_d} + \sqrt{e_d})\,\|\mathbf{x}\| \,,$$
with $\mathbf{x}$ the decoded input block and nonnegative error budgets. The additional
hypothesis $e_d \le 1$ ensures the computed sum is nonnegative
(`Real.nonneg_of_abs_sub_le_mul`).
No printed source.
Result: nrm2-decoded-error
-/
theorem Ops.IsNrm2Err.abs_dec_sub_sqrt_sum_sq_le {dec : K → ℝ} {ed es : ℝ} {x : ℕ → K} {ν : K}
    (h : IsNrm2Err dec ed es n x ν) (hed : 0 ≤ ed) (hes : 0 ≤ es) (hed1 : ed ≤ 1) :
    |dec ν - Real.sqrt (∑ k ∈ Finset.range n, (dec (x k)) ^ 2)| ≤
      (es * Real.sqrt (1 + ed) + Real.sqrt ed) *
        Real.sqrt (∑ k ∈ Finset.range n, (dec (x k)) ^ 2) := by
  obtain ⟨σ, hσ, hν⟩ := h
  have hS : 0 ≤ ∑ k ∈ Finset.range n, (dec (x k)) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have habs : ∑ k ∈ Finset.range n, |dec (x k) * dec (x k)| =
      ∑ k ∈ Finset.range n, (dec (x k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by
      rw [← pow_two, abs_of_nonneg (pow_two_nonneg _)]
  have hprod : ∑ k ∈ Finset.range n, dec (x k) * dec (x k) =
      ∑ k ∈ Finset.range n, (dec (x k)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  have hσS : |dec σ - ∑ k ∈ Finset.range n, (dec (x k)) ^ 2| ≤
      ed * ∑ k ∈ Finset.range n, (dec (x k)) ^ 2 := by
    have := hσ
    unfold IsDotErr at this
    rwa [habs, hprod] at this
  have hσ0 := Real.nonneg_of_abs_sub_le_mul hS hσS hed1
  exact Real.abs_sub_sqrt_le_of_abs_sub_le hS hσ0 hσS (hν hσ0) hed hes

/-- The `nrm2` relation against the Euclidean norm: the same bound with the root of the sum of
squares read as the Euclidean norm of the decoded block, which is the form the residual
certificate consumes. -/
theorem Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le {dec : K → ℝ} {ed es : ℝ} {x : ℕ → K} {ν : K}
    (h : IsNrm2Err dec ed es n x ν) (hed : 0 ≤ ed) (hes : 0 ≤ es) (hed1 : ed ≤ 1) :
    |dec ν - ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖| ≤
      (es * Real.sqrt (1 + ed) + Real.sqrt ed) *
        ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖ := by
  have hsum := Ops.IsNrm2Err.abs_dec_sub_sqrt_sum_sq_le h hed hes hed1
  have hS : 0 ≤ ∑ k ∈ Finset.range n, (dec (x k)) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hnorm : ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖ =
      Real.sqrt (∑ k ∈ Finset.range n, (dec (x k)) ^ 2) := by
    rw [← norm_toLp_sq_eq_sum_range (fun k => dec (x k)),
      Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm] at hsum
  exact hsum

/-- **The `nrm2` routine's own constants**: the relation
`NLAlib.Ops.nrm2SumRoutine_meets` proves under the standard scalar model and sum contract is
`NLAlib.Ops.IsNrm2Err` with the summation error $(1 + u)(1 + e_s(n)) - 1$ of the `sum` it calls
and the root error $u$ of one rounded square root. At those constants the decoded returned word
is within $(u\sqrt{(1 + u)(1 + e_s(n))} + \sqrt{(1 + u)(1 + e_s(n)) - 1})$ relative of the
Euclidean norm of the decoded input. This estimate requires nonnegative error budgets and
$(1 + u)(1 + e_s(n)) \le 2$. The latter bounds the accumulated relative error in the
sum of squares. It gives no guarantee about the exponent range of the data.
No printed source.
Result: nrm2-routine-error
-/
theorem Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le_of_sum {dec : K → ℝ} {u : ℝ} {es : ℕ → ℝ} {x : ℕ → K}
    {ν : K} (h : IsNrm2Err dec ((1 + u) * (1 + es n) - 1) u n x ν) (hu : 0 ≤ u)
    (hes : ∀ m, 0 ≤ es m) (hsmall : (1 + u) * (1 + es n) ≤ 2) :
    |dec ν - ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖| ≤
      (u * Real.sqrt ((1 + u) * (1 + es n)) + Real.sqrt ((1 + u) * (1 + es n) - 1)) *
        ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖ := by
  have hge : (1 : ℝ) ≤ (1 + u) * (1 + es n) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + u) * (1 + es n) :=
          mul_le_mul (by linarith) (by linarith [hes n]) (by norm_num) (by linarith)
  have hed : 0 ≤ (1 + u) * (1 + es n) - 1 := by linarith
  have hed1 : (1 + u) * (1 + es n) - 1 ≤ 1 := by linarith
  have := Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le h hed hu hed1
  rwa [show (1 : ℝ) + ((1 + u) * (1 + es n) - 1) = (1 + u) * (1 + es n) by ring] at this

/-! ### The matrix-vector product -/

/-- A decoded matvec output discharges the audit defect: the normwise contract
`NLAlib.Ops.matvecErrorRel` of the operation `NLAlib.Ops.OperatorOp.matvec` says the decoded
returned block $\mathbf{y}$ satisfies $\|\mathbf{A}\mathbf{x} - \mathbf{y}\| \le
\delta\|\mathbf{x}\|$; the audited residual $\mathbf{b} - \mathbf{y}$ is then within
$\delta\|\mathbf{x}\|$ of the true residual $\mathbf{b} - \mathbf{A}\mathbf{x}$, which is exactly
the $\delta$ of `NLAlib.abs_norm_sub_mulVec_sub_norm_audit_le`. -/
theorem norm_sub_mulVec_le_of_norm_mulVec_sub_le {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {δ : ℝ}
    {x : Fin n → ℝ} {y b : Fin m → ℝ}
    (h : ‖WithLp.toLp 2 (A *ᵥ x - y)‖ ≤ δ * ‖WithLp.toLp 2 x‖) :
    ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (b - y)‖ + δ * ‖WithLp.toLp 2 x‖ := by
  have hdec : b - A *ᵥ x = (b - y) - (A *ᵥ x - y) := by abel
  rw [hdec]
  exact (EuclideanSpace.norm_toLp_sub_le _ _).trans (by linarith)

/-- **The audited true-residual stopping test on decoded values**: if the audited residual of a
decoded matvec output, plus that output's allowance $\delta\|\mathbf{x}\|$, fits in the tolerance,
the true residual does. Here the subtraction and both norms are exact. For a rounded
subtraction and measured norms use `NLAlib.norm_sub_mulVec_le_of_isNrm2Err`.
No printed source.
Result: gmres-audit-stopping-test
-/
theorem norm_sub_mulVec_le_of_norm_audit_le {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {δ tol : ℝ}
    {x : Fin n → ℝ} {y b : Fin m → ℝ}
    (h : ‖WithLp.toLp 2 (A *ᵥ x - y)‖ ≤ δ * ‖WithLp.toLp 2 x‖)
    (htol : ‖WithLp.toLp 2 (b - y)‖ + δ * ‖WithLp.toLp 2 x‖ ≤ tol) :
    ‖WithLp.toLp 2 (b - A *ᵥ x)‖ ≤ tol :=
  (norm_sub_mulVec_le_of_norm_mulVec_sub_le h).trans htol

/-! ### Stopping from stored values -/

/-- If the squared sum and square root have nonnegative error budgets $e_d,e_s$ with
$e_s\sqrt{1+e_d}+\sqrt{e_d} \le \rho < 1$, a norm reading $\nu$ gives the upper bound
$\nu/(1-\rho)$ for the Euclidean norm of the decoded input. -/
theorem norm_toLp_le_div_of_isNrm2Err {dec : K → ℝ} {ed es ρ : ℝ} {x : ℕ → K} {ν : K}
    (h : IsNrm2Err dec ed es n x ν) (hed : 0 ≤ ed) (hes : 0 ≤ es)
    (herr : es * Real.sqrt (1 + ed) + Real.sqrt ed ≤ ρ) (hρ : ρ < 1) :
    ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖ ≤ dec ν / (1 - ρ) := by
  have hsqrt : Real.sqrt ed ≤ 1 :=
    (le_add_of_nonneg_left (mul_nonneg hes (Real.sqrt_nonneg (1 + ed)))).trans
      (herr.trans hρ.le)
  have hed1 : ed ≤ 1 := by
    nlinarith [Real.sq_sqrt hed, Real.sqrt_nonneg ed]
  have hrel := Ops.IsNrm2Err.abs_dec_sub_norm_toLp_le h hed hes hed1
  have hlo := (abs_le.mp (hrel.trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _)))).1
  apply (le_div_iff₀ (sub_pos.mpr hρ)).mpr
  linarith only [hlo]

/-- **Stopping with measured norms.** Let the product $\mathbf{y}$ approximate
$\mathbf{A}\mathbf{x}$ within $\delta\|\mathbf{x}\|$ for $\delta \ge 0$ and the stored
residual approximate $\mathbf{b}-\mathbf{y}$ within $\eta$. Suppose the residual and iterate
norm readings $\nu_r,\nu_x$ satisfy the squared-sum and root contracts with nonnegative
budgets giving relative errors at most $\rho_r,\rho_x < 1$. If a stored upper bound $U$
passes the decoded comparison
$$\frac{\nu_r}{1-\rho_r}+\eta+\delta\frac{\nu_x}{1-\rho_x}\le U\le \tau,$$
then $\|\mathbf{b}-\mathbf{A}\mathbf{x}\|\le\tau$. The first inequality accounts for
rounding in the evaluation of the bound. No printed source.
Result: gmres-measured-residual-test
-/
theorem norm_sub_mulVec_le_of_isNrm2Err {m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {dec : K → ℝ} {x r : ℕ → K} {y b : Fin m → ℝ} {νr νx upper tol : K}
    {δ η dr sr dx sx ρr ρx : ℝ}
    (hδ : 0 ≤ δ)
    (hmv : ‖WithLp.toLp 2 (A *ᵥ (fun i : Fin n => dec (x i)) - y)‖ ≤
      δ * ‖WithLp.toLp 2 (fun i : Fin n => dec (x i))‖)
    (hsub : ‖WithLp.toLp 2 (b - y - (fun i : Fin m => dec (r i)))‖ ≤ η)
    (hr : IsNrm2Err dec dr sr m r νr) (hdr : 0 ≤ dr) (hsr : 0 ≤ sr)
    (herrr : sr * Real.sqrt (1 + dr) + Real.sqrt dr ≤ ρr) (hρr : ρr < 1)
    (hx : IsNrm2Err dec dx sx n x νx) (hdx : 0 ≤ dx) (hsx : 0 ≤ sx)
    (herrx : sx * Real.sqrt (1 + dx) + Real.sqrt dx ≤ ρx) (hρx : ρx < 1)
    (hround : dec νr / (1 - ρr) + η + δ * (dec νx / (1 - ρx)) ≤ dec upper)
    (hcmp : dec upper ≤ dec tol) :
    ‖WithLp.toLp 2 (b - A *ᵥ (fun i : Fin n => dec (x i)))‖ ≤ dec tol := by
  have hnr := norm_toLp_le_div_of_isNrm2Err hr hdr hsr herrr hρr
  have hnx := norm_toLp_le_div_of_isNrm2Err hx hdx hsx herrx hρx
  have haudit : ‖WithLp.toLp 2 (b - y)‖ ≤ dec νr / (1 - ρr) + η := by
    have htri := EuclideanSpace.norm_toLp_add_le (fun i : Fin m => dec (r i))
      (b - y - (fun i : Fin m => dec (r i)))
    rw [add_comm (fun i : Fin m => dec (r i)), sub_add_cancel] at htri
    exact htri.trans (add_le_add hnr hsub)
  apply norm_sub_mulVec_le_of_norm_audit_le hmv
  exact (add_le_add haudit (mul_le_mul_of_nonneg_left hnx hδ)).trans (hround.trans hcmp)

end NLAlib
