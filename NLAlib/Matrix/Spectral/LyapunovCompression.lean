/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Norms.Spectral
public import NLAlib.Matrix.Spectral.SVD
public import NLAlib.Matrix.Spectral.LyapunovResidual

/-!
# Compressing a low-rank Lyapunov factor: the residual it adds

A low-rank approximation of the Lyapunov equation
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ is stored as a factor
$\mathbf{Z}$, with $\hat{\mathbf{X}}=\mathbf{Z}\mathbf{Z}^{\mathsf{H}}$; the quantity an
implementation evaluates is the low-rank residual
$\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}) =
\mathbf{A}\mathbf{Z}\mathbf{Z}^{\mathsf{H}} +
\mathbf{Z}\mathbf{Z}^{\mathsf{H}}\mathbf{A}^{\mathsf{H}} + \mathbf{Q}$
(`NLAlib.lowRankResidual`, the residual `NLAlib.lyapunovResidual` of the product).

Dropping the small singular directions of $\mathbf{Z}$ replaces it by $\mathbf{Z}_r$ with
$\mathbf{Z}=\mathbf{Z}_r+\mathbf{E}$. The Gram factor changes by
$$\mathbf{Z}\mathbf{Z}^{\mathsf{H}}-\mathbf{Z}_r\mathbf{Z}_r^{\mathsf{H}} =
\mathbf{Z}_r\mathbf{E}^{\mathsf{H}}+\mathbf{E}\mathbf{Z}_r^{\mathsf{H}}+
\mathbf{E}\mathbf{E}^{\mathsf{H}} = \mathsf{compressionDefect}(\mathbf{Z}_r,\mathbf{E}),$$
(`NLAlib.mul_conjTranspose_add_eq`), so the residual changes by exactly
$\mathbf{A}\mathbf{D}+\mathbf{D}\mathbf{A}^{\mathsf{H}}$
(`NLAlib.lowRankResidual_add_eq`) and in the spectral norm by at most
$2\|\mathbf{A}\|_2\|\mathbf{D}\|_2$, with
$\|\mathbf{D}\|_2 \le 2\|\mathbf{Z}_r\|_2\|\mathbf{E}\|_2+\|\mathbf{E}\|_2^2$
(`NLAlib.specNorm_compressionDefect_le`). This gives the compression budget

$$\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}_r)\|_2 \le
\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z})\|_2 +
2\|\mathbf{A}\|_2\bigl(2\|\mathbf{Z}\|_2\tau+\tau^2\bigr)$$

when the retained norm is at most the original norm and the dropped part is at most $\tau$ in norm
(`NLAlib.specNorm_lowRankResidual_le_add_of_le`), and the relative form
$2\|\mathbf{A}\|_2(2\varepsilon+\varepsilon^2)\|\mathbf{Z}\|_2^2$ when
$\|\mathbf{E}\|_2\le\varepsilon\|\mathbf{Z}\|_2$
(`NLAlib.specNorm_lowRankResidual_le_add_of_le_rel`). The budget is additive in the residual
already at hand, which is what a stopping test needs: if the current residual plus the budget
fits in the tolerance, the compressed factor's residual does
(`NLAlib.specNorm_lowRankResidual_le_of_budget`).

The truncation itself is expressed through the library's thin SVD: for a factor
$\mathbf{Z}=\begin{bmatrix}\mathbf{U}_1&\mathbf{U}_2\end{bmatrix}
\operatorname{diag}(\sigma_1,\sigma_2)\begin{bmatrix}\mathbf{V}_1&
\mathbf{V}_2\end{bmatrix}^{\mathsf{H}}$ with $\sigma_2$ the dropped singular values,
$\mathbf{Z}_r=\mathbf{U}_1\operatorname{diag}(\sigma_1)\mathbf{V}_1^{\mathsf{H}}$ and
$\mathbf{E}=\mathbf{U}_2\operatorname{diag}(\sigma_2)\mathbf{V}_2^{\mathsf{H}}$
(`NLAlib.specNorm_lowRankResidual_le_of_isSVD`). Orthogonality cancels both mixed terms, so dropping
singular values at most $\tau$ increases the residual norm by at most
$2\|\mathbf{A}\|_2\tau^2$.

## Main definitions

* `NLAlib.lowRankResidual`: the Lyapunov residual of a low-rank factor's Gram matrix.
* `NLAlib.compressionDefect`: the change of the Gram factor under compression.

## Main results

* `NLAlib.mul_conjTranspose_add_eq`: the Gram factor splits along `Zr + E`.
* `NLAlib.lyapunovResidual_add`: the residual is affine in the approximation.
* `NLAlib.lowRankResidual_add_eq`: the residual changes by `A D + D Aᴴ`.
* `NLAlib.specNorm_compressionDefect_le`: a bound on the Gram defect.
* `NLAlib.specNorm_lowRankResidual_le_add_compressionDefect`: an upper bound from the Gram defect.
* `NLAlib.specNorm_lowRankResidual_le_add_of_le`: the compression budget at a norm `τ`.
* `NLAlib.specNorm_lowRankResidual_le_add_of_le_rel`: the relative budget at `ε`.
* `NLAlib.specNorm_lowRankResidual_le_of_budget`: the stopping test.
* `NLAlib.specNorm_lowRankResidual_le_of_isSVD`: the budget for an SVD truncation, from
  $\max_i \sigma_{2,i} \le \tau$.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Fintype k]

/-- The Lyapunov residual of a low-rank factor $\mathbf{Z}$: the residual
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}+\mathbf{Q}$ at
$\mathbf{X}=\mathbf{Z}\mathbf{Z}^{\mathsf{H}}$. -/
def lowRankResidual (A Q : Matrix n n 𝕜) (Z : Matrix n k 𝕜) : Matrix n n 𝕜 :=
  lyapunovResidual A (Z * Zᴴ) Q

/-- The Gram defect of the compression $\mathbf{Z}=\mathbf{Z}_r+\mathbf{E}$:
$\mathbf{Z}_r\mathbf{E}^{\mathsf{H}}+\mathbf{E}\mathbf{Z}_r^{\mathsf{H}}+
\mathbf{E}\mathbf{E}^{\mathsf{H}}$, which is $\mathbf{Z}\mathbf{Z}^{\mathsf{H}} -
\mathbf{Z}_r\mathbf{Z}_r^{\mathsf{H}}$. -/
def compressionDefect (Zr E : Matrix n k 𝕜) : Matrix n n 𝕜 :=
  Zr * Eᴴ + E * Zrᴴ + E * Eᴴ

omit [Fintype n] [DecidableEq n] in
/-- The Gram factor splits along $\mathbf{Z}=\mathbf{Z}_r+\mathbf{E}$:
$\mathbf{Z}\mathbf{Z}^{\mathsf{H}} =
\mathbf{Z}_r\mathbf{Z}_r^{\mathsf{H}} + \mathsf{compressionDefect}(\mathbf{Z}_r,\mathbf{E})$. -/
theorem mul_conjTranspose_add_eq (Zr E : Matrix n k 𝕜) :
    (Zr + E) * (Zr + E)ᴴ = Zr * Zrᴴ + compressionDefect Zr E := by
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, compressionDefect]
  abel

omit [DecidableEq n] in
/-- Adding `Y` to the approximation adds
`A Y + Y Aᴴ` to the residual. The exact algebraic step behind every compression estimate. -/
theorem lyapunovResidual_add (A Q X Y : Matrix n n 𝕜) :
    lyapunovResidual A (X + Y) Q = lyapunovResidual A X Q + (A * Y + Y * Aᴴ) := by
  rw [lyapunovResidual, lyapunovResidual, Matrix.mul_add, Matrix.add_mul]
  abel

omit [DecidableEq n] in
/-- The Lyapunov map sends the Gram defect to the residual difference.
$$\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}_r+\mathbf{E}) =
\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}_r) +
\mathbf{A}\mathbf{D}+\mathbf{D}\mathbf{A}^{\mathsf{H}},
\quad \mathbf{D}=\mathsf{compressionDefect}(\mathbf{Z}_r,\mathbf{E}) \,.$$ -/
theorem lowRankResidual_add_eq (A Q : Matrix n n 𝕜) (Zr E : Matrix n k 𝕜) :
    lowRankResidual A Q (Zr + E) =
      lowRankResidual A Q Zr + (A * compressionDefect Zr E + compressionDefect Zr E * Aᴴ) := by
  rw [lowRankResidual, mul_conjTranspose_add_eq, lyapunovResidual_add]
  rfl

omit [DecidableEq n] in
/-- The spectral norm of the Gram defect satisfies
$\|\mathbf{Z}_r\mathbf{E}^{\mathsf{H}}+\mathbf{E}\mathbf{Z}_r^{\mathsf{H}}+
\mathbf{E}\mathbf{E}^{\mathsf{H}}\|_2 \le 2\|\mathbf{Z}_r\|_2\|\mathbf{E}\|_2+
\|\mathbf{E}\|_2^2$. -/
theorem specNorm_compressionDefect_le (Zr E : Matrix n k 𝕜) :
    specNorm (compressionDefect Zr E) ≤ 2 * specNorm Zr * specNorm E + specNorm E ^ 2 := by
  have h1 : specNorm (compressionDefect Zr E) ≤
      specNorm (Zr * Eᴴ + E * Zrᴴ) + specNorm (E * Eᴴ) := by
    rw [compressionDefect]
    exact specNorm_add_le _ _
  have h1' : specNorm (Zr * Eᴴ + E * Zrᴴ) ≤ specNorm (Zr * Eᴴ) + specNorm (E * Zrᴴ) :=
    specNorm_add_le _ _
  have h2 : specNorm (Zr * Eᴴ) ≤ specNorm Zr * specNorm E := by
    simpa only [specNorm_conjTranspose] using specNorm_mul_le Zr Eᴴ
  have h3 : specNorm (E * Zrᴴ) ≤ specNorm E * specNorm Zr := by
    simpa only [specNorm_conjTranspose] using specNorm_mul_le E Zrᴴ
  have h4 : specNorm (E * Eᴴ) ≤ specNorm E * specNorm E := by
    simpa only [specNorm_conjTranspose, pow_two] using specNorm_mul_le E Eᴴ
  have hid : 2 * specNorm Zr * specNorm E + specNorm E ^ 2 =
      specNorm Zr * specNorm E + specNorm E * specNorm Zr + specNorm E * specNorm E := by
    ring
  linarith [h1, h1', h2, h3, h4, hid]

omit [DecidableEq n] in
/-- For
$\mathbf{Z}=\mathbf{Z}_r+\mathbf{E}$,
$$\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}_r)\|_2 \le
\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z})\|_2 +
2\|\mathbf{A}\|_2\,\|\mathsf{compressionDefect}(\mathbf{Z}_r,\mathbf{E})\|_2 \,.$$
The equality of `lowRankResidual_add_eq` is transported by the triangle inequality; no smallness
hypothesis is used here. -/
theorem specNorm_lowRankResidual_le_add_compressionDefect (A Q : Matrix n n 𝕜)
    {Z Zr E : Matrix n k 𝕜}
    (hZ : Z = Zr + E) :
    specNorm (lowRankResidual A Q Zr) ≤
      specNorm (lowRankResidual A Q Z) + 2 * specNorm A * specNorm (compressionDefect Zr E) := by
  have hD := lowRankResidual_add_eq A Q Zr E
  have hsub : lowRankResidual A Q Zr =
      lowRankResidual A Q Z - (A * compressionDefect Zr E + compressionDefect Zr E * Aᴴ) := by
    rw [hZ, hD]
    abel
  rw [hsub]
  refine (specNorm_sub_le _ _).trans ?_
  have h1 : specNorm (A * compressionDefect Zr E + compressionDefect Zr E * Aᴴ) ≤
      specNorm A * specNorm (compressionDefect Zr E)
        + specNorm (compressionDefect Zr E) * specNorm A := by
    refine (specNorm_add_le _ _).trans ?_
    have hm1 : specNorm (A * compressionDefect Zr E)
        ≤ specNorm A * specNorm (compressionDefect Zr E) :=
      specNorm_mul_le A _
    have hm2 : specNorm (compressionDefect Zr E * Aᴴ)
        ≤ specNorm (compressionDefect Zr E) * specNorm A := by
      simpa only [specNorm_conjTranspose] using specNorm_mul_le (compressionDefect Zr E) Aᴴ
    linarith
  have hid : 2 * specNorm A * specNorm (compressionDefect Zr E) =
      specNorm A * specNorm (compressionDefect Zr E)
        + specNorm (compressionDefect Zr E) * specNorm A := by
    ring
  linarith [h1, hid]

omit [DecidableEq n] in
/-- If the dropped part has spectral norm at
most $\tau$ and the kept factor is no larger than $\mathbf{Z}$,
$$\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}_r)\|_2 \le
\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z})\|_2 +
2\|\mathbf{A}\|_2\bigl(2\|\mathbf{Z}\|_2\,\tau+\tau^2\bigr) \,.$$ -/
theorem specNorm_lowRankResidual_le_add_of_le (A Q : Matrix n n 𝕜) {Z Zr E : Matrix n k 𝕜}
    (hZ : Z = Zr + E) {τ : ℝ} (hE : specNorm E ≤ τ) (hZr : specNorm Zr ≤ specNorm Z) :
    specNorm (lowRankResidual A Q Zr) ≤
      specNorm (lowRankResidual A Q Z) + 2 * specNorm A * (2 * specNorm Z * τ + τ ^ 2) := by
  have h0 : 0 ≤ specNorm Z := specNorm_nonneg Z
  have hτ0 : 0 ≤ τ := (specNorm_nonneg E).trans hE
  have hD : specNorm (compressionDefect Zr E) ≤ 2 * specNorm Z * τ + τ ^ 2 := by
    refine (specNorm_compressionDefect_le Zr E).trans ?_
    have h1 : specNorm Zr * specNorm E ≤ specNorm Z * τ :=
      mul_le_mul hZr hE (specNorm_nonneg E) h0
    have h2 : specNorm E ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (specNorm_nonneg E) hE 2
    linarith
  refine (specNorm_lowRankResidual_le_add_compressionDefect A Q hZ).trans ?_
  have hA : 0 ≤ 2 * specNorm A := by have := specNorm_nonneg A; linarith
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hD hA)

omit [DecidableEq n] in
/-- If the dropped part is at most
$\varepsilon\|\mathbf{Z}\|_2$ in spectral norm and the kept factor is no larger than
$\mathbf{Z}$,
$$\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z}_r)\|_2 \le
\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z})\|_2 +
2\|\mathbf{A}\|_2\bigl(2\varepsilon+\varepsilon^2\bigr)\|\mathbf{Z}\|_2^2 \,.$$ -/
theorem specNorm_lowRankResidual_le_add_of_le_rel (A Q : Matrix n n 𝕜) {Z Zr E : Matrix n k 𝕜}
    (hZ : Z = Zr + E) {ε : ℝ} (hE : specNorm E ≤ ε * specNorm Z)
    (hZr : specNorm Zr ≤ specNorm Z) :
    specNorm (lowRankResidual A Q Zr) ≤
      specNorm (lowRankResidual A Q Z) + 2 * specNorm A * ((2 * ε + ε ^ 2) * specNorm Z ^ 2) := by
  have h0 : 0 ≤ specNorm Z := specNorm_nonneg Z
  have hε : specNorm E ≤ ε * specNorm Z := hE
  have hD : specNorm (compressionDefect Zr E) ≤ (2 * ε + ε ^ 2) * specNorm Z ^ 2 := by
    refine (specNorm_compressionDefect_le Zr E).trans ?_
    have h1 : 2 * specNorm Zr * specNorm E ≤ 2 * specNorm Z * (ε * specNorm Z) := by
      have h2 : 2 * specNorm Zr ≤ 2 * specNorm Z := by linarith
      exact mul_le_mul h2 hε (specNorm_nonneg E) (by linarith)
    have h3 : specNorm E ^ 2 ≤ (ε * specNorm Z) ^ 2 := by
      have := specNorm_nonneg E
      exact pow_le_pow_left₀ this hε 2
    have hid : 2 * specNorm Z * (ε * specNorm Z) + (ε * specNorm Z) ^ 2 =
        (2 * ε + ε ^ 2) * specNorm Z ^ 2 := by ring
    linarith [h1, h3, hid]
  refine (specNorm_lowRankResidual_le_add_compressionDefect A Q hZ).trans ?_
  have hA : 0 ≤ 2 * specNorm A := by have := specNorm_nonneg A; linarith
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hD hA)

omit [DecidableEq n] in
/-- If the residual of the full factor plus the compression
budget at $\tau$ fits in the tolerance, the residual of the compressed factor does. This is the
additive test an implementation may use to decide that a truncation is safe. -/
theorem specNorm_lowRankResidual_le_of_budget (A Q : Matrix n n 𝕜) {Z Zr E : Matrix n k 𝕜}
    (hZ : Z = Zr + E) {τ tol : ℝ} (hE : specNorm E ≤ τ) (hZr : specNorm Zr ≤ specNorm Z)
    (hbudget : specNorm (lowRankResidual A Q Z)
        + 2 * specNorm A * (2 * specNorm Z * τ + τ ^ 2) ≤ tol) :
    specNorm (lowRankResidual A Q Zr) ≤ tol :=
  (specNorm_lowRankResidual_le_add_of_le A Q hZ hE hZr).trans hbudget

section Truncation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq n] in
/-- Let
$\mathbf{Z}=\begin{bmatrix}\mathbf{U}_1&\mathbf{U}_2\end{bmatrix}
\operatorname{diag}(\sigma_1,\sigma_2)\begin{bmatrix}\mathbf{V}_1&
\mathbf{V}_2\end{bmatrix}^{\mathsf{H}}$ be a thin SVD of the factor, and drop the second block,
whose singular values are all at most $\tau$. Then
$$\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},
\mathbf{U}_1\operatorname{diag}(\sigma_1)\mathbf{V}_1^{\mathsf{H}})\|_2 \le
\|\mathsf{lowRankResidual}(\mathbf{A},\mathbf{Q},\mathbf{Z})\|_2 +
2\|\mathbf{A}\|_2\tau^2.$$
Orthogonality of the two blocks of right singular vectors cancels the mixed terms. -/
theorem specNorm_lowRankResidual_le_of_isSVD (A Q : Matrix n n 𝕜) {Z : Matrix n k 𝕜}
    {U₁ : Matrix n ι 𝕜} {U₂ : Matrix n κ 𝕜} {V₁ : Matrix k ι 𝕜} {V₂ : Matrix k κ 𝕜}
    {σ₁ : ι → ℝ} {σ₂ : κ → ℝ}
    (h : IsSVD Z (Matrix.fromCols U₁ U₂) (Sum.elim σ₁ σ₂) (Matrix.fromCols V₁ V₂))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ i, σ₂ i ≤ τ) :
    specNorm (lowRankResidual A Q
        (U₁ * Matrix.diagonal (fun i => ((σ₁ i : ℝ) : 𝕜)) * V₁ᴴ)) ≤
      specNorm (lowRankResidual A Q Z) + 2 * specNorm A * τ ^ 2 := by
  set Zr : Matrix n k 𝕜 := U₁ * Matrix.diagonal (fun i => ((σ₁ i : ℝ) : 𝕜)) * V₁ᴴ with hZrdef
  set E : Matrix n k 𝕜 := U₂ * Matrix.diagonal (fun i => ((σ₂ i : ℝ) : 𝕜)) * V₂ᴴ with hEdef
  have hZ : Z = Zr + E := by
    rw [hZrdef, hEdef]
    exact h.eq_add
  have hEsvd : IsSVD E U₂ σ₂ V₂ := by
    rw [hEdef]
    exact h.fromCols_right
  have hspec : specNorm E = ‖σ₂‖ := hEsvd.specNorm_eq
  have hnorm : specNorm E ≤ τ := by
    rw [hspec]
    refine (pi_norm_le_iff_of_nonneg hτ0).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hEsvd.nonneg i)]
    exact hτ i
  have horth := (hasOrthonormalCols_fromCols_iff.mp h.hasOrthonormalCols_right).2.2
  have hcross : Zr * Eᴴ = 0 := by
    rw [hZrdef, hEdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ V₁ᴴ V₂, horth, Matrix.mul_zero, Matrix.zero_mul]
  have hrev : E * Zrᴴ = 0 := by
    simpa using congrArg Matrix.conjTranspose hcross
  have hd : specNorm (compressionDefect Zr E) ≤ τ ^ 2 := by
    rw [compressionDefect, hcross, hrev, zero_add, zero_add]
    refine (specNorm_mul_le _ _).trans ?_
    rw [specNorm_conjTranspose, ← sq]
    exact pow_le_pow_left₀ (specNorm_nonneg _) hnorm 2
  exact (specNorm_lowRankResidual_le_add_compressionDefect A Q hZ).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hd
      (mul_nonneg (by norm_num) (specNorm_nonneg A))) _)

end Truncation

end NLAlib
