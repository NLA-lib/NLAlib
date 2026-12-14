/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.LyapunovAdi

/-!
# A posteriori error certificate for the ADI iterate

Under strict dissipativity,
$\tfrac12(\mathbf{A}+\mathbf{A}^{\mathsf{H}})\preceq-a\mathbf{I}$ with $a>0$, the Lyapunov
operator $\mathbf{E}\mapsto\mathbf{A}\mathbf{E}+\mathbf{E}\mathbf{A}^{\mathsf{H}}$ has a bounded
inverse. The residual bounds the error in every unitarily invariant norm,
$$\|\hat{\mathbf{X}}-\mathbf{X}\|_{\Phi}\le
\frac{\|\mathbf{A}\hat{\mathbf{X}}+\hat{\mathbf{X}}\mathbf{A}^{\mathsf{H}}+
\mathbf{Q}\|_{\Phi}}{2a}.$$
The residual is what the ADI iteration can evaluate, so the bound is computable a posteriori.
For the iterate itself the residual factors as
$\mathbf{S}_k\mathbf{Q}\mathbf{S}_k^{\mathsf{H}}$ by `NLAlib.lyapunovResidual_adiIterate`.
For $\mathbf{Q}=\mathbf{B}\mathbf{B}^{\mathsf{H}}$, the residual thus has a factor
$\mathbf{S}_k\mathbf{B}$ with as few columns as $\mathbf{B}$.

## Main results

* `NLAlib.SymmetricGauge.matrixNorm_adiIterate_sub_le`: the same bound for the ADI iterate, with
  the residual replaced by the Cayley-product factor.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Certificate for the ADI iterate. Suppose the Hermitian part of $\mathbf{A}$ is
bounded above by $-a\mathbf{I}$ with $a>0$ and
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{B}\mathbf{B}^{\mathsf{H}}$.
After $k$ sweeps from zero, every symmetric gauge $\Phi$ gives
$$\|\mathbf{X}_k-\mathbf{X}\|_{\Phi}\le
\frac{\|\mathbf{S}_k\mathbf{B}\mathbf{B}^{\mathsf{H}}\mathbf{S}_k^{\mathsf{H}}\|_{\Phi}}{2a}.$$
No printed source. -/
theorem SymmetricGauge.matrixNorm_adiIterate_sub_le (Phi : SymmetricGauge)
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {a : ℝ} (ha : 0 < a)
    (hA : hermitianPart A ≤ (-a) • (1 : Matrix n n 𝕜)) (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    Phi.matrixNorm (adiIterate A (B * Bᴴ) s k - X)
      ≤ Phi.matrixNorm (adiCayleyProduct A s k * (B * Bᴴ) * (adiCayleyProduct A s k)ᴴ)
        / (2 * a) := by
  have h := SymmetricGauge.matrixNorm_sub_le_of_lyapunovResidual Phi ha hA hX
    (Y := adiIterate A (B * Bᴴ) s k)
  rw [← neg_sub, Phi.matrixNorm_neg]
  rwa [lyapunovResidual_adiIterate s hX k] at h

/-- Under strict dissipativity the Lyapunov solution exists, so after $k$ sweeps with forcing
$\mathbf{B}\mathbf{B}^{\mathsf{H}}$ the rank is at most $k\operatorname{rank}\mathbf{B}$.
No printed source. -/
theorem rank_adiIterate_le_of_hermitianPart_le {A : Matrix n n 𝕜} {B : Matrix n m 𝕜}
    (s : AdiShift A) {a : ℝ} (ha : 0 < a)
    (hA : hermitianPart A ≤ (-a) • (1 : Matrix n n 𝕜)) (k : ℕ) :
    (adiIterate A (B * Bᴴ) s k).rank ≤ k * B.rank := by
  obtain ⟨X, hX, _⟩ := existsUnique_mul_add_mul_conjTranspose_eq_neg ha hA (B * Bᴴ)
  exact rank_adiIterate_le s hX k

end NLAlib
