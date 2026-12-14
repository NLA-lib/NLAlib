/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRES

/-!
# Preconditioned GMRES

A preconditioner $\mathbf{M}$, applied as $\mathbf{M}$ and approximating
$\mathbf{A}^{-1}$ as in `NLAlib.pcgIterate`, is a change of the operator the iteration sees. The
two placements give different residuals. Our $\mathbf{M}$ acts as the inverse of Saad's
preconditioner [Saad2003, §§9.3.1–9.3.2] when that preconditioner is invertible.

**Left preconditioning** iterates on $\mathbf{M}\mathbf{A}\mathbf{x} = \mathbf{M}\mathbf{b}$:
$\mathsf{gmresLeftPreconditionedIterate}(\mathbf{A}, \mathbf{M}, \mathbf{b}, \mathbf{x}_0, q) =
\mathsf{gmresIterate}(\mathbf{M}\mathbf{A}, \mathbf{M}\mathbf{b}, \mathbf{x}_0, q)$. Its residual
is the *transformed* residual $\mathbf{M}(\mathbf{b} - \mathbf{A}\hat{\mathbf{x}})$, not the
residual of the problem, so a bound on it transfers to the true residual only through the norms
of $\mathbf{M}$ and $\mathbf{M}^{-1}$
(`norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow_mul`).

**Right preconditioning** iterates on $\mathbf{A}\mathbf{M}\mathbf{u} = \mathbf{b}$ and returns
$\hat{\mathbf{x}} = \mathbf{M}\hat{\mathbf{u}}$. It is the placement that preserves the residual:
$\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}$ *is* the residual of the preconditioned operator at
$\hat{\mathbf{u}}$ (`sub_mulVec_gmresRightPreconditionedIterate`), so every bound on the
preconditioned system holds verbatim for the true residual, with no factor of the
preconditioner.

Both definitions are the exact mathematical iterate; the accumulated effect of a rounded
preconditioner application on the residual is outside this file (see
`NLAlib.Krylov.LinearSystems.GMRESResidualGap`).

## Main definitions

* `NLAlib.gmresLeftPreconditionedIterate`: GMRES on $\mathbf{M}\mathbf{A}$, $\mathbf{M}\mathbf{b}$.
* `NLAlib.gmresRightPreconditionedIterate`: GMRES on $\mathbf{A}\mathbf{M}$, returned through
  $\mathbf{M}$.

## Main results

* `NLAlib.sub_mulVec_gmresLeftPreconditionedIterate`: the transformed residual is
  $\mathbf{M}$ applied to the true one.
* `NLAlib.norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow`: the
  field-of-values bound for the transformed residual.
* `NLAlib.norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow_mul`: the same
  as a true-residual bound, at the price of $\|\mathbf{M}^{-1}\|_2\|\mathbf{M}\|_2$.
* `NLAlib.sub_mulVec_gmresRightPreconditionedIterate`: the true residual equals the residual of
  the preconditioned operator.
* `NLAlib.norm_sub_mulVec_gmresRightPreconditionedIterate_le_sqrt_one_sub_sq_pow`: the
  field-of-values bound for the true residual, with no preconditioner factor.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Left preconditioning -/

/-- **Left-preconditioned GMRES**: $q$ GMRES steps on the transformed system
$\mathbf{M}\mathbf{A}\mathbf{x} = \mathbf{M}\mathbf{b}$ from $\mathbf{x}_0$,
$\mathsf{gmresLeftPreconditionedIterate}(\mathbf{A}, \mathbf{M}, \mathbf{b}, \mathbf{x}_0, q) =
\mathsf{gmresIterate}(\mathbf{M}\mathbf{A}, \mathbf{M}\mathbf{b}, \mathbf{x}_0, q)$. The Krylov
space is $\mathcal{K}_q(\mathbf{M}\mathbf{A}, \mathbf{M}\mathbf{r}_0)$, and the minimised
quantity is the transformed residual norm, not $\|\mathbf{b} - \mathbf{A}\mathbf{x}\|$.
[Saad2003, §9.3.1]. -/
noncomputable def gmresLeftPreconditionedIterate (A M : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    n → 𝕜 :=
  gmresIterate (M * A) (M *ᵥ b) x₀ q

/-- For the identity preconditioner,
$\mathsf{gmresLeftPreconditionedIterate}(\mathbf{A},\mathbf{I},\mathbf{b},\mathbf{x}_0,q)
=\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,q)$. -/
@[simp]
theorem gmresLeftPreconditionedIterate_one (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    gmresLeftPreconditionedIterate A 1 b x₀ q = gmresIterate A b x₀ q := by
  rw [gmresLeftPreconditionedIterate, Matrix.one_mul, Matrix.one_mulVec]

/-- **The residual of left-preconditioned GMRES is the transformed residual**: for every
$\mathbf{M}$,
$\mathbf{M}\mathbf{b} - \mathbf{M}\mathbf{A}\,
\mathsf{gmresLeftPreconditionedIterate}(\mathbf{A}, \mathbf{M}, \mathbf{b}, \mathbf{x}_0, q) =
\mathbf{M}(\mathbf{b} - \mathbf{A}\hat{\mathbf{x}})$. [Saad2003, §9.3.1]. -/
theorem sub_mulVec_gmresLeftPreconditionedIterate (A M : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    M *ᵥ b - (M * A) *ᵥ gmresLeftPreconditionedIterate A M b x₀ q =
      M *ᵥ (b - A *ᵥ gmresLeftPreconditionedIterate A M b x₀ q) := by
  rw [gmresLeftPreconditionedIterate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]

/-- **The transformed residual of left-preconditioned GMRES satisfies the field-of-values
bound** of the preconditioned operator: if the Hermitian part of $\mathbf{M}\mathbf{A}$ has
spectrum in $[a, \infty)$, $0 < a$, and $\|\mathbf{M}\mathbf{A}\|_2 \le a'$, then
$$\|\mathbf{M}(\mathbf{b} - \mathbf{A}\hat{\mathbf{x}})\| \le
\Bigl(1 - \frac{a^2}{a'^2}\Bigr)^{q/2}\|\mathbf{M}\mathbf{r}_0\| \,.$$
Here $\hat{\mathbf{x}}=
\mathsf{gmresLeftPreconditionedIterate}(\mathbf{A},\mathbf{M},\mathbf{b},\mathbf{x}_0,q)$
minimises the transformed residual norm.
[EisenstatElmanSchultz1983, Theorem 3.3]; [Saad2003, §9.3.1]; locators to verify. -/
theorem norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow {A M : Matrix n n 𝕜}
    {a a' : ℝ} (ha : 0 < a) (hs : spectrum ℝ (hermitianPart (M * A)) ⊆ Set.Ici a)
    (hA : specNorm (M * A) ≤ a') (b x₀ : n → 𝕜) (q : ℕ) :
    ‖WithLp.toLp 2 (M *ᵥ b - (M * A) *ᵥ gmresLeftPreconditionedIterate A M b x₀ q)‖ ≤
      Real.sqrt (1 - (a / a') ^ 2) ^ q * ‖WithLp.toLp 2 (M *ᵥ (b - A *ᵥ x₀))‖ := by
  have hstart : M *ᵥ b - (M * A) *ᵥ x₀ = M *ᵥ (b - A *ᵥ x₀) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  have hres := norm_sub_mulVec_gmresIterate_le_sqrt_one_sub_sq_pow ha hs hA (M *ᵥ b) x₀ q
  rw [hstart] at hres
  rwa [gmresLeftPreconditionedIterate]

/-- **The true residual of left-preconditioned GMRES**: for invertible $\mathbf{M}$, the bound
on the transformed residual gives
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le \|\mathbf{M}^{-1}\|_2\|\mathbf{M}\|_2\,
\Bigl(1 - \frac{a^2}{a'^2}\Bigr)^{q/2}\|\mathbf{r}_0\| \,,$$
with $\hat{\mathbf{x}} = \mathsf{gmresLeftPreconditionedIterate}(\mathbf{A}, \mathbf{M},
\mathbf{b}, \mathbf{x}_0, q)$ and the same hypotheses on $\mathbf{M}\mathbf{A}$ as in
`norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow`. The true residual is
$\mathbf{M}^{-1}$ times the transformed one, and the initial transformed residual is
$\mathbf{M}\mathbf{r}_0$; both factors are explicit. The minimisation is over the transformed
norm, so the true residual need not be minimal — the factor is one-sided, and it is the honest
price of the placement. [Saad2003, §9.3.1]; [Greenbaum1997, §3]; locators to verify. -/
theorem norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow_mul
    {A M : Matrix n n 𝕜} {a a' : ℝ} (hM : IsUnit M) (ha : 0 < a)
    (hs : spectrum ℝ (hermitianPart (M * A)) ⊆ Set.Ici a) (hA : specNorm (M * A) ≤ a')
    (b x₀ : n → 𝕜) (q : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresLeftPreconditionedIterate A M b x₀ q)‖ ≤
      specNorm M⁻¹ * specNorm M * Real.sqrt (1 - (a / a') ^ 2) ^ q *
        ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hpre := norm_sub_mulVec_gmresLeftPreconditionedIterate_le_sqrt_one_sub_sq_pow ha hs hA
    b x₀ q
  have hsplit : b - A *ᵥ gmresLeftPreconditionedIterate A M b x₀ q =
      M⁻¹ *ᵥ (M *ᵥ b - (M * A) *ᵥ gmresLeftPreconditionedIterate A M b x₀ q) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hstart : ‖WithLp.toLp 2 (M *ᵥ (b - A *ᵥ x₀))‖ ≤
      specNorm M * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := norm_toLp_mulVec_le _ _
  rw [hsplit]
  refine (norm_toLp_mulVec_le (M⁻¹) _).trans ?_
  have hρ : 0 ≤ specNorm M⁻¹ := specNorm_nonneg M⁻¹
  have hρ' : 0 ≤ Real.sqrt (1 - (a / a') ^ 2) ^ q := pow_nonneg (Real.sqrt_nonneg _) q
  have h1 : specNorm M⁻¹ * ‖WithLp.toLp 2 (M *ᵥ b -
      (M * A) *ᵥ gmresLeftPreconditionedIterate A M b x₀ q)‖ ≤
      specNorm M⁻¹ * (Real.sqrt (1 - (a / a') ^ 2) ^ q *
        (specNorm M * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖)) := by
    refine mul_le_mul_of_nonneg_left (hpre.trans ?_) hρ
    exact mul_le_mul_of_nonneg_left hstart hρ'
  nlinarith [h1, hρ, hρ', specNorm_nonneg M, norm_nonneg (WithLp.toLp 2 (b - A *ᵥ x₀))]

/-! ### Right preconditioning -/

/-- **Right-preconditioned GMRES**: $q$ GMRES steps on $\mathbf{A}\mathbf{M}\mathbf{u} =
\mathbf{b}$ from $\mathbf{u}_0 = \mathbf{M}^{-1}\mathbf{x}_0$, returned as
$\mathbf{M}\hat{\mathbf{u}}$:
$\mathsf{gmresRightPreconditionedIterate}(\mathbf{A}, \mathbf{M}, \mathbf{b}, \mathbf{x}_0, q) =
\mathbf{M}\,\mathsf{gmresIterate}(\mathbf{A}\mathbf{M}, \mathbf{b}, \mathbf{M}^{-1}
\mathbf{x}_0, q)$. The Krylov space is $\mathcal{K}_q(\mathbf{A}\mathbf{M}, \mathbf{r}_0)$
with $\mathbf{r}_0 = \mathbf{b} - \mathbf{A}\mathbf{M}\mathbf{u}_0$. For invertible
$\mathbf{M}$ this is the residual at $\mathbf{x}_0$. For singular $\mathbf{M}$ the total
inverse is zero, so the transformed system starts at zero regardless of the supplied guess.
[Saad2003, §9.3.2]. -/
noncomputable def gmresRightPreconditionedIterate (A M : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    n → 𝕜 :=
  M *ᵥ gmresIterate (A * M) b (M⁻¹ *ᵥ x₀) q

/-- **The residual of right-preconditioned GMRES is the residual of the preconditioned
operator**: for every $\mathbf{M}$,
$\mathbf{b} - \mathbf{A}\,\mathsf{gmresRightPreconditionedIterate}(\mathbf{A}, \mathbf{M},
\mathbf{b}, \mathbf{x}_0, q) = \mathbf{b} - \mathbf{A}\mathbf{M}\,\hat{\mathbf{u}}$ with
$\hat{\mathbf{u}}=\mathsf{gmresIterate}(\mathbf{A}\mathbf{M},\mathbf{b},
\mathbf{M}^{-1}\mathbf{x}_0,q)$. The residuals agree for every $\mathbf{M}$, so a bound
for the transformed residual is already a bound
for the true residual. [Saad2003, §9.3.2]. -/
theorem sub_mulVec_gmresRightPreconditionedIterate (A M : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    b - A *ᵥ gmresRightPreconditionedIterate A M b x₀ q =
      b - (A * M) *ᵥ gmresIterate (A * M) b (M⁻¹ *ᵥ x₀) q := by
  rw [gmresRightPreconditionedIterate, Matrix.mulVec_mulVec]

/-- For the identity preconditioner,
$\mathsf{gmresRightPreconditionedIterate}(\mathbf{A},\mathbf{I},\mathbf{b},\mathbf{x}_0,q)
=\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,q)$. -/
@[simp]
theorem gmresRightPreconditionedIterate_one (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    gmresRightPreconditionedIterate A 1 b x₀ q = gmresIterate A b x₀ q := by
  simp [gmresRightPreconditionedIterate]

/-- **The true residual of right-preconditioned GMRES satisfies the field-of-values bound of
the preconditioned operator**: if the Hermitian part of $\mathbf{A}\mathbf{M}$ has spectrum in
$[a, \infty)$, $0 < a$, $\|\mathbf{A}\mathbf{M}\|_2 \le a'$, and $\mathbf{M}$ is invertible,
then
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le
\Bigl(1 - \frac{a^2}{a'^2}\Bigr)^{q/2}\|\mathbf{r}_0\|$$
with $\hat{\mathbf{x}} = \mathsf{gmresRightPreconditionedIterate}(\mathbf{A}, \mathbf{M},
\mathbf{b}, \mathbf{x}_0, q)$. The right-hand side is the *true* initial residual norm
$\|\mathbf{b} - \mathbf{A}\mathbf{x}_0\|$: the preconditioner costs nothing in the bound, which
is the reason right preconditioning is used when the residual itself is the stopping quantity.
Invertibility of $\mathbf{M}$ enters only in identifying
$\mathbf{b} - \mathbf{A}\mathbf{M}\mathbf{M}^{-1}\mathbf{x}_0$ with
$\mathbf{b} - \mathbf{A}\mathbf{x}_0$. [Saad2003, §9.3.2]. -/
theorem norm_sub_mulVec_gmresRightPreconditionedIterate_le_sqrt_one_sub_sq_pow
    {A M : Matrix n n 𝕜} (hM : IsUnit M) {a a' : ℝ} (ha : 0 < a)
    (hs : spectrum ℝ (hermitianPart (A * M)) ⊆ Set.Ici a) (hA : specNorm (A * M) ≤ a')
    (b x₀ : n → 𝕜) (q : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresRightPreconditionedIterate A M b x₀ q)‖ ≤
      Real.sqrt (1 - (a / a') ^ 2) ^ q * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h1 : (A * M) *ᵥ (M⁻¹ *ᵥ x₀) = A *ᵥ (M *ᵥ (M⁻¹ *ᵥ x₀)) :=
    (Matrix.mulVec_mulVec (M⁻¹ *ᵥ x₀) A M).symm
  have h2 : M *ᵥ (M⁻¹ *ᵥ x₀) = (M * M⁻¹) *ᵥ x₀ := Matrix.mulVec_mulVec x₀ M M⁻¹
  have hstart : b - A *ᵥ x₀ = b - (A * M) *ᵥ (M⁻¹ *ᵥ x₀) := by
    rw [h1, h2, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  rw [sub_mulVec_gmresRightPreconditionedIterate, hstart]
  exact norm_sub_mulVec_gmresIterate_le_sqrt_one_sub_sq_pow ha hs hA b (M⁻¹ *ᵥ x₀) q

end NLAlib
