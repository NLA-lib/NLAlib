/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRESResidualGap
public import NLAlib.Matrix.FinitePrecision.ResidualTest

/-!
# Computed quantities in the GMRES residual certificate

`NLAlib.Krylov.LinearSystems.GMRESResidualGap` bounds the true residual of a GMRES iterate by
the small residual plus three defects: the Arnoldi defect $\mathbf{E}$, the starting-residual
defect $\mathbf{s}$ and the reconstruction defect $\mathbf{d}$. Two of those defects are not
free parameters of a rounded implementation — they are the error of numbers the implementation
computes, and this file turns the computed numbers into the bounds the certificate consumes.

**The starting norm.** The Arnoldi start is the exact unit vector
$\mathbf{u} = \mathbf{V}\mathbf{e}_0 = \mathbf{r}_0/\|\mathbf{r}_0\|$, so a computed
$\beta$ in place of $\|\mathbf{r}_0\|$ leaves
$\mathbf{s} = (\|\mathbf{r}_0\| - \beta)\mathbf{u}$ with
$\|\mathbf{s}\| = \lvert\|\mathbf{r}_0\| - \beta\rvert$.
A squared norm $\sigma$ within
$e_d S$ of the exact $S = \|\mathbf{r}_0\|^2$ and a root $\beta$ within $e_s\sqrt{\sigma}$ of
$\sqrt{\sigma}$ therefore give $\|\mathbf{s}\| \le
(e_s\sqrt{1 + e_d} + \sqrt{e_d})\,\|\mathbf{r}_0\|$
(`Real.abs_sub_sqrt_le_of_abs_sub_le`); the second factor is the standard `nrm2` error and the
first the summation error of the squares.

**The reconstructed vector and the audited residual.** The returned iterate differs from
$\mathbf{x}_0 + \mathbf{V}_q\mathbf{y}$ by the reconstruction defect, which a matrix-vector
oracle for $\mathbf{V}$ and the rounding of the final sum bound
(`NLAlib.MatvecOracle.norm_sub_sub_mulVec_le`). Separately, an implementation that forms
$\hat{\mathbf{r}} = \mathbf{b} - \mathbf{A}\hat{\mathbf{x}}$ with a matrix-vector oracle
(`NLAlib.MatvecOracle`) can test the *true* residual directly; its own rounding enters as
$\delta$ in $\lvert\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| -
\|\hat{\mathbf{r}}\|\rvert \le \delta$
(`NLAlib.MatvecOracle.abs_norm_sub_mulVec_sub_norm_le`).

Nothing here says which program produces $\beta$, $\hat{\mathbf{x}}$ or $\hat{\mathbf{r}}$. The
oracles are the mathematical interfaces (`NLAlib.MatvecOracle`); discharging them from the
arithmetic of a specific routine is the remaining obligation, and
`NLAlib.Matrix.FinitePrecision.ResidualTest` states what an `NLAlib.Ops` judgment supplies.

## Main results

* `NLAlib.norm_sub_mulVec_le_norm_gmresSmallResidual_add_normDefect`: the residual certificate
  with a computed starting norm.
* `NLAlib.norm_sub_mulVec_le_norm_gmresSmallResidual_computed`: the certificate with the
  starting norm and the reconstruction both computed.
* `NLAlib.norm_sub_mulVec_le_of_norm_gmresSmallResidual_computed_le`: the true-residual stopping
  test on computed quantities.
* `NLAlib.norm_sub_mulVec_le_givensResidual_add_defects`: the certificate with the Givens
  residual estimate in place of the small residual norm.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] {q : ℕ}

/-! ### The starting-residual defect of a computed norm -/

/-- The starting defect of a computed norm: if the starting residual is
$\mathbf{r}_0 = c\,\mathbf{u}$ with $\|\mathbf{u}\| = 1$ — the first Arnoldi column — then using
a computed $c$ in place of $\|\mathbf{r}_0\|$ leaves the defect $(c - \beta)\mathbf{u}$ of norm
$\lvert c - \beta\rvert$, with the scalars read in $\Bbbk$. -/
private theorem norm_toLp_sub_smul_of_norm_eq_one {u : n → 𝕜} (hu : ‖WithLp.toLp 2 u‖ = 1)
    {c β : ℝ} :
    ‖WithLp.toLp 2 ((c : 𝕜) • u - (β : 𝕜) • u)‖ = |c - β| := by
  have hsub : (c : 𝕜) • u - (β : 𝕜) • u = ((c - β : ℝ) : 𝕜) • u := by
    rw [← sub_smul, RCLike.ofReal_sub]
  rw [hsub, WithLp.toLp_smul, norm_smul, RCLike.norm_ofReal, hu, mul_one]

/-! ### The certificate on computed quantities -/

/-- **The residual certificate with a computed starting norm**: for a basis $\mathbf{V}$ that is
orthonormal up to $\varepsilon$, the exact Arnoldi start
$\mathbf{b} - \mathbf{A}\mathbf{x}_0 = \|\mathbf{r}_0\|\,\mathbf{V}\mathbf{e}_0$ with
$\|\mathbf{V}\mathbf{e}_0\| = 1$, a computed β within δ of $\|\mathbf{r}_0\|$, the Arnoldi
relation $\mathbf{A}\mathbf{V}_q = \mathbf{V}\underline{\mathbf{H}} + \mathbf{E}$ and the
reconstruction $\hat{\mathbf{x}} = \mathbf{x}_0 + \mathbf{V}_q\mathbf{y} + \mathbf{d}$,
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le
(1 + \varepsilon)\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\| + \delta +
\|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \,.$$
The starting vector of the basis is assumed to be the exact first Arnoldi column
(`hcanon`, `hunit`), so the whole content of the substitution is the norm defect δ — which
`Real.abs_sub_sqrt_le_of_abs_sub_le` supplies from a computed squared norm.
No printed source.
Result: gmres-certificate-computed-norm
-/
theorem norm_sub_mulVec_le_norm_gmresSmallResidual_add_normDefect {A : Matrix n n 𝕜}
    {b x₀ xhat : n → 𝕜} {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜}
    {y : Fin q → 𝕜} {β δ : ℝ} {E : Matrix n (Fin q) 𝕜} {d : n → 𝕜} {ε : ℝ}
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hcanon : b - A *ᵥ x₀ = (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • (V *ᵥ Pi.single 0 1))
    (hunit : ‖WithLp.toLp 2 (V *ᵥ Pi.single 0 1)‖ = 1)
    (hβ : |β - ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖| ≤ δ)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤
      (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ + δ +
        specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ := by
  have hstart : b - A *ᵥ x₀ = (β : 𝕜) • (V *ᵥ Pi.single 0 1) +
      ((‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • (V *ᵥ Pi.single 0 1) -
        (β : 𝕜) • (V *ᵥ Pi.single 0 1)) := by
    conv_lhs => rw [hcanon]
    abel
  have hsnorm : ‖WithLp.toLp 2 ((‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • (V *ᵥ Pi.single 0 1) -
      (β : 𝕜) • (V *ᵥ Pi.single 0 1))‖ = |‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ - β| :=
    norm_toLp_sub_smul_of_norm_eq_one hunit
  have hmain := norm_sub_mulVec_le_norm_gmresSmallResidual_add_defects hV hArnoldi hstart hrec
  rw [hsnorm] at hmain
  have habs : |‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ - β| ≤ δ := by
    rw [abs_sub_comm]; exact hβ
  linarith

/-- **The certificate with the starting norm and the reconstruction both computed**: the
returned iterate is $\mathbf{x}_0 + f(\mathbf{y}) + \mathbf{e}$ with $f$ a matrix-vector oracle
of the leading $q$ columns of $\mathbf{V}$ (the product that applies the basis), and the starting
norm is a computed β within δ of $\|\mathbf{r}_0\|$, so with $\mathbf{d}$ the defect of that
product,
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le (1 + \varepsilon)\|\beta\mathbf{e}_0 -
\underline{\mathbf{H}}\mathbf{y}\| + \delta + \|\mathbf{E}\|_2\|\mathbf{y}\| +
\|\mathbf{A}\|_2\bigl(\varepsilon_{\mathbf{V}}\|\mathbf{V}_q\|_2\|\mathbf{y}\| + \delta_a
\bigr) \,.$$
Every quantity on the right is either computed (β, the small residual) or a rounded-operation
tolerance ($\delta$, $\varepsilon_{\mathbf{V}}$, $\delta_a$); the Arnoldi defect and the loss of
orthonormality remain the inputs of the statement.
No printed source.
Result: gmres-certificate-computed
-/
theorem norm_sub_mulVec_le_norm_gmresSmallResidual_computed {A : Matrix n n 𝕜}
    {b x₀ xhat : n → 𝕜} {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜}
    {y : Fin q → 𝕜} {β δ δa : ℝ} {E : Matrix n (Fin q) 𝕜} {e : n → 𝕜} {ε : ℝ}
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hcanon : b - A *ᵥ x₀ = (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • (V *ᵥ Pi.single 0 1))
    (hunit : ‖WithLp.toLp 2 (V *ᵥ Pi.single 0 1)‖ = 1)
    (hβ : |β - ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖| ≤ δ)
    (oV : MatvecOracle (V.submatrix id Fin.castSucc))
    (hrec : xhat = x₀ + oV.mulVec y + e) (he : ‖WithLp.toLp 2 e‖ ≤ δa)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤
      (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ + δ + specNorm E *
        ‖WithLp.toLp 2 y‖ + specNorm A *
          (oV.ε * specNorm (V.submatrix id Fin.castSucc) * ‖WithLp.toLp 2 y‖ + δa) := by
  have hd := MatvecOracle.norm_sub_sub_mulVec_le (V := V.submatrix id Fin.castSucc) oV hrec he
  have hrec' : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y +
      (xhat - x₀ - V.submatrix id Fin.castSucc *ᵥ y) := by
    rw [hrec]; abel
  have hmain := norm_sub_mulVec_le_norm_gmresSmallResidual_add_normDefect hV hcanon hunit hβ
    hArnoldi hrec'
  have hmul := mul_le_mul_of_nonneg_left hd (specNorm_nonneg A)
  linarith [hmain, hmul]

/-- The true-residual stopping test on computed quantities: if the computed small residual,
the norm defect, the Arnoldi defect and the reconstruction defect fit in the tolerance, the true
residual does. A run evaluates the left-hand side without forming the exact residual, so this is
the condition it may stop on. -/
theorem norm_sub_mulVec_le_of_norm_gmresSmallResidual_computed_le {A : Matrix n n 𝕜}
    {b x₀ xhat : n → 𝕜} {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜}
    {y : Fin q → 𝕜} {β δ tol : ℝ} {E : Matrix n (Fin q) 𝕜} {d : n → 𝕜} {ε : ℝ}
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hcanon : b - A *ᵥ x₀ = (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • (V *ᵥ Pi.single 0 1))
    (hunit : ‖WithLp.toLp 2 (V *ᵥ Pi.single 0 1)‖ = 1)
    (hβ : |β - ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖| ≤ δ)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d)
    (htol : (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ + δ +
      specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ ≤ tol) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤ tol :=
  (norm_sub_mulVec_le_norm_gmresSmallResidual_add_normDefect hV hcanon hunit hβ hArnoldi
    hrec).trans htol

/-- **The certificate with the Givens residual estimate**: the standard implementation does not
form $\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}$ but reads the last entry of the
rotated right-hand side, which for the exact run *is* that norm
(`NLAlib.norm_sub_mulVec_gmresIterate_eq_norm_givensHessenbergQ`). If the computed estimate $g$
is within $\delta_g$ of the small residual norm, then
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le (1 + \varepsilon)(g + \delta_g) + \delta +
\|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \,,$$
so a run may stop on $g$ with the Givens gap $\delta_g$ reserved.
Result: gmres-certificate-givens -/
theorem norm_sub_mulVec_le_givensResidual_add_defects {A : Matrix n n 𝕜} {b x₀ xhat : n → 𝕜}
    {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜} {y : Fin q → 𝕜}
    {β δ δg g : ℝ} {E : Matrix n (Fin q) 𝕜} {d : n → 𝕜} {ε : ℝ} (hε : 0 ≤ ε)
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hcanon : b - A *ᵥ x₀ = (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) • (V *ᵥ Pi.single 0 1))
    (hunit : ‖WithLp.toLp 2 (V *ᵥ Pi.single 0 1)‖ = 1)
    (hβ : |β - ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖| ≤ δ)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d)
    (hg : |g - ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖| ≤ δg) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤
      (1 + ε) * (g + δg) + δ + specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ := by
  have hmain := norm_sub_mulVec_le_norm_gmresSmallResidual_add_normDefect hV hcanon hunit hβ
    hArnoldi hrec
  have hnorm : ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ ≤ g + δg := by
    have := abs_le.mp hg
    linarith [this.2]
  have hmul : (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ ≤ (1 + ε) * (g + δg) :=
    mul_le_mul_of_nonneg_left hnorm (by linarith)
  linarith [hmain, hmul]

end NLAlib
