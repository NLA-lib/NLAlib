/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRES
public import NLAlib.Krylov.LinearSystems.GMRESArnoldi
public import NLAlib.Matrix.Basic.Orthonormal

/-!
# The residual gap of a computed GMRES cycle

A GMRES implementation does not return the mathematical iterate. It returns
$\hat{\mathbf{x}} = \mathbf{x}_0 + \mathbf{V}_q\mathbf{y} + \mathbf{d}$, where $\mathbf{V}_q$ is
the basis it computed, $\mathbf{y}$ the coefficients its small least-squares solve produced, and
$\mathbf{d}$ the accumulated reconstruction error; and the basis and Hessenberg matrix it
computed satisfy the Arnoldi relation only up to a defect,
$\mathbf{A}\mathbf{V}_q = \mathbf{V}\underline{\mathbf{H}} + \mathbf{E}$. The quantity a
stopping test evaluates from the recurrence is the **small residual**
$\mathsf{gmresSmallResidual}(\underline{\mathbf{H}}, \mathbf{y}, \beta) =
\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}$; the quantity a stopping test must compare
against its tolerance is the **true residual** $\mathbf{b} -
\mathbf{A}\hat{\mathbf{x}}$. This file bounds the difference, the *residual gap*, from the three
defects explicitly:
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le
(1 + \varepsilon)\bigl(\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\| + \eta\bigr) +
\|\mathbf{s}\| + \|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \,,$$
with $\mathbf{s}$ the defect of the starting residual ($\mathbf{r}_0$ versus
$\beta\mathbf{V}\mathbf{e}_0$), $\mathbf{E}$ the Arnoldi defect, $\mathbf{d}$ the reconstruction
defect, $\eta$ the least-squares defect, and $\varepsilon$ the loss of
$\mathbf{V}$ from orthonormality. With $\mathbf{V}$ exactly orthonormal
(`NLAlib.HasOrthonormalCols.abs_norm_sub_mulVec_sub_norm_gmresSmallResidual_le`) the same hypotheses
give the two-sided gap with $\varepsilon = 0$ and norms of the exact small residual,
$$|\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| -
\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\|| \le
\|\mathbf{s}\| + \|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \,.$$

These are statements about a *given* iterate and *given* defect bounds. They certify a
stopping rule — under the bound a run may stop on the small residual, with the tolerance reduced
by the defects — and they are what an execution composition has to supply: bounding
$\mathbf{s}$, $\mathbf{E}$, $\mathbf{d}$, $\eta$ and $\varepsilon$ from the arithmetic of an
`NLAlib.Ops` program is a separate obligation, and nothing here asserts that any program
achieves such bounds. The exact iterate satisfies all of them with zero defects, which
`NLAlib.sub_mulVec_gmresIterate_eq_mulVec_gmresSmallResidual` records, and
`NLAlib.conjTranspose_arnoldiMatrix_mulVec_self` with `NLAlib.mul_arnoldiMatrix` are the two
identities that make all three vanish.

## Main definitions

* `NLAlib.gmresSmallResidual`: $\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}$.

## Main results

* `NLAlib.sub_mulVec_eq_mulVec_gmresSmallResidual_add_defects`: the true residual is the
  transported small residual plus the defects.
* `NLAlib.HasOrthonormalCols.abs_norm_sub_mulVec_sub_norm_gmresSmallResidual_le`: the two-sided
  residual gap.
* `NLAlib.norm_sub_mulVec_le_norm_gmresSmallResidual_add_defects`: the one-sided certificate,
  with the loss of orthonormality and the least-squares defect.
* `NLAlib.norm_sub_mulVec_le_of_norm_gmresSmallResidual_add_defects_le`: the stopping test that
  the certificate justifies.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] {q : ℕ}

/-- The **small residual** of a computed GMRES cycle: $\beta\mathbf{e}_0 -
\underline{\mathbf{H}}\mathbf{y}$, with $\underline{\mathbf{H}}$ the $(q + 1) \times q$
Hessenberg matrix the Arnoldi process computed, $\mathbf{y}$ the coefficients the small
least-squares solve returned and $\beta$ the norm of the starting residual. Its Euclidean norm
is what a stopping test reads off the recurrence. -/
noncomputable def gmresSmallResidual (H : Matrix (Fin (q + 1)) (Fin q) 𝕜) (y : Fin q → 𝕜)
    (β : ℝ) : Fin (q + 1) → 𝕜 :=
  (β : 𝕜) • Pi.single 0 1 - H *ᵥ y

/-! ### The identity behind the gap -/

/-- **The true residual is the transported small residual plus the defects**: if the computed
basis and Hessenberg matrix satisfy $\mathbf{A}\mathbf{V}_q = \mathbf{V}\underline{\mathbf{H}} +
\mathbf{E}$, the starting residual satisfies $\mathbf{b} - \mathbf{A}\mathbf{x}_0 =
\beta\mathbf{V}\mathbf{e}_0 + \mathbf{s}$, and the returned iterate is
$\hat{\mathbf{x}} = \mathbf{x}_0 + \mathbf{V}_q\mathbf{y} + \mathbf{d}$, then
$$\mathbf{b} - \mathbf{A}\hat{\mathbf{x}} =
\mathbf{V}\,\mathsf{gmresSmallResidual}(\underline{\mathbf{H}}, \mathbf{y}, \beta) +
\mathbf{s} - \mathbf{E}\mathbf{y} - \mathbf{A}\mathbf{d} \,.$$
No orthonormality, invertibility or size hypothesis: the defects are exactly the perturbation of
the Arnoldi relation, of the starting residual, and of the reconstruction.
[Greenbaum1997, §3]; [Saad2003, §6.5.1]; locators to verify. -/
theorem sub_mulVec_eq_mulVec_gmresSmallResidual_add_defects {A : Matrix n n 𝕜} {b x₀ xhat : n → 𝕜}
    {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜} {y : Fin q → 𝕜}
    {β : ℝ} {E : Matrix n (Fin q) 𝕜} {s d : n → 𝕜}
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hstart : b - A *ᵥ x₀ = (β : 𝕜) • (V *ᵥ Pi.single 0 1) + s)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d) :
    b - A *ᵥ xhat = V *ᵥ gmresSmallResidual H y β + s - E *ᵥ y - A *ᵥ d := by
  have hAy : A *ᵥ (V.submatrix id Fin.castSucc *ᵥ y) = V *ᵥ (H *ᵥ y) + E *ᵥ y := by
    rw [Matrix.mulVec_mulVec, hArnoldi, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have hstep : A *ᵥ (x₀ + V.submatrix id Fin.castSucc *ᵥ y + d) =
      A *ᵥ x₀ + (V *ᵥ (H *ᵥ y) + E *ᵥ y) + A *ᵥ d := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hAy]
  have hL : b - A *ᵥ xhat = (b - A *ᵥ x₀) - (V *ᵥ (H *ᵥ y) + E *ᵥ y) - A *ᵥ d := by
    rw [hrec, hstep]
    abel
  have hR : V *ᵥ gmresSmallResidual H y β + s - E *ᵥ y - A *ᵥ d =
      ((β : 𝕜) • (V *ᵥ Pi.single 0 1) + s) - (V *ᵥ (H *ᵥ y) + E *ᵥ y) - A *ᵥ d := by
    rw [gmresSmallResidual, Matrix.mulVec_sub, Matrix.mulVec_smul]
    abel
  rw [hL, hR, ← hstart]

/-! ### The gap from the norm of the small residual -/

/-- **The two-sided residual gap**: for a computed basis $\mathbf{V}$ with orthonormal columns,
the norms of the true residual and of the small residual differ by at most the defects,
$$|\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| -
\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\|| \le \|\mathbf{s}\| +
\|\mathbf{E}\mathbf{y}\| + \|\mathbf{A}\mathbf{d}\| \,.$$
With orthonormal columns the transport by $\mathbf{V}$ is an isometry. The right-hand side is what
a true-residual stopping test has to reserve on top of the small-residual estimate.
[Greenbaum1997, §3]; locators to verify. -/
theorem HasOrthonormalCols.abs_norm_sub_mulVec_sub_norm_gmresSmallResidual_le
    {A : Matrix n n 𝕜} {b x₀ xhat : n → 𝕜}
    {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜} {y : Fin q → 𝕜}
    {β : ℝ} {E : Matrix n (Fin q) 𝕜} {s d : n → 𝕜} (hV : HasOrthonormalCols V)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hstart : b - A *ᵥ x₀ = (β : 𝕜) • (V *ᵥ Pi.single 0 1) + s)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d) :
    |‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ -
        ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖| ≤
      ‖WithLp.toLp 2 s‖ + ‖WithLp.toLp 2 (E *ᵥ y)‖ + ‖WithLp.toLp 2 (A *ᵥ d)‖ := by
  have hdec : b - A *ᵥ xhat = V *ᵥ gmresSmallResidual H y β + (s - E *ᵥ y - A *ᵥ d) := by
    rw [sub_mulVec_eq_mulVec_gmresSmallResidual_add_defects hArnoldi hstart hrec]
    abel
  have hg : ‖WithLp.toLp 2 (s - E *ᵥ y - A *ᵥ d)‖ ≤
      ‖WithLp.toLp 2 s‖ + ‖WithLp.toLp 2 (E *ᵥ y)‖ + ‖WithLp.toLp 2 (A *ᵥ d)‖ := by
    refine (EuclideanSpace.norm_toLp_sub_le (s - E *ᵥ y) (A *ᵥ d)).trans ?_
    have h := EuclideanSpace.norm_toLp_sub_le s (E *ᵥ y)
    linarith
  have hupper : ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤
      ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ +
        (‖WithLp.toLp 2 s‖ + ‖WithLp.toLp 2 (E *ᵥ y)‖ + ‖WithLp.toLp 2 (A *ᵥ d)‖) := by
    rw [hdec]
    refine (EuclideanSpace.norm_toLp_add_le _ _).trans ?_
    rw [hV.norm_toLp_mulVec]
    linarith
  have hlower : ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ ≤
      ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ +
        (‖WithLp.toLp 2 s‖ + ‖WithLp.toLp 2 (E *ᵥ y)‖ + ‖WithLp.toLp 2 (A *ᵥ d)‖) := by
    have hVw : V *ᵥ gmresSmallResidual H y β = (b - A *ᵥ xhat) - (s - E *ᵥ y - A *ᵥ d) := by
      rw [hdec]
      abel
    calc ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖
        = ‖WithLp.toLp 2 (V *ᵥ gmresSmallResidual H y β)‖ := (hV.norm_toLp_mulVec _).symm
      _ = ‖WithLp.toLp 2 ((b - A *ᵥ xhat) - (s - E *ᵥ y - A *ᵥ d))‖ := by rw [hVw]
      _ ≤ ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ + ‖WithLp.toLp 2 (s - E *ᵥ y - A *ᵥ d)‖ :=
            EuclideanSpace.norm_toLp_sub_le _ _
      _ ≤ _ := by linarith
  rw [abs_le]
  constructor <;> linarith

/-- **The one-sided residual certificate**: the same identity with a basis that is orthonormal
only up to $\varepsilon$, and with the defects written through the norms of
$\underline{\mathbf{H}}$'s defect and of $\mathbf{A}$,
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le
(1 + \varepsilon)\,\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\| +
\|\mathbf{s}\| + \|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \,.$$
This is the form a rounded implementation uses: $\varepsilon$ measures how far the computed basis
is from orthonormal, and the three defect bounds are what its arithmetic analysis must supply.
[Greenbaum1997, §3]; locators to verify. -/
theorem norm_sub_mulVec_le_norm_gmresSmallResidual_add_defects {A : Matrix n n 𝕜}
    {b x₀ xhat : n → 𝕜} {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜}
    {y : Fin q → 𝕜} {β : ℝ} {E : Matrix n (Fin q) 𝕜} {s d : n → 𝕜} {ε : ℝ}
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hstart : b - A *ᵥ x₀ = (β : 𝕜) • (V *ᵥ Pi.single 0 1) + s)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤
      (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ + ‖WithLp.toLp 2 s‖ +
        specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ := by
  have hdec : b - A *ᵥ xhat = V *ᵥ gmresSmallResidual H y β + (s - E *ᵥ y - A *ᵥ d) := by
    rw [sub_mulVec_eq_mulVec_gmresSmallResidual_add_defects hArnoldi hstart hrec]
    abel
  have hE : ‖WithLp.toLp 2 (E *ᵥ y)‖ ≤ specNorm E * ‖WithLp.toLp 2 y‖ :=
    norm_toLp_mulVec_le _ _
  have hA : ‖WithLp.toLp 2 (A *ᵥ d)‖ ≤ specNorm A * ‖WithLp.toLp 2 d‖ :=
    norm_toLp_mulVec_le _ _
  have hg : ‖WithLp.toLp 2 (s - E *ᵥ y - A *ᵥ d)‖ ≤
      ‖WithLp.toLp 2 s‖ + specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ := by
    have h1 := EuclideanSpace.norm_toLp_sub_le (s - E *ᵥ y) (A *ᵥ d)
    have h2 := EuclideanSpace.norm_toLp_sub_le s (E *ᵥ y)
    linarith
  have hle := hV (gmresSmallResidual H y β)
  rw [hdec]
  refine (EuclideanSpace.norm_toLp_add_le _ _).trans ?_
  linarith

/-- The residual certificate with the least-squares defect: if the coefficients
$\mathbf{y}$ are $\eta$-suboptimal for the small problem, that is
$\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\| \le
\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\bar{\mathbf{y}}\| + \eta$ for a reference
$\bar{\mathbf{y}}$, then
$$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le (1 + \varepsilon)\bigl(
\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\bar{\mathbf{y}}\| + \eta\bigr) + \|\mathbf{s}\| +
\|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \,.$$
The reference solves the small problem to higher accuracy — for the exact Arnoldi basis the
pseudoinverse gives it, and the small residual is then the GMRES residual estimate
(`NLAlib.sub_mulVec_gmresIterate_eq_mulVec_gmresSmallResidual`). This separates the three
defects a program controls: the Arnoldi and reconstruction defects, and the accuracy of its
small solve. -/
theorem norm_sub_mulVec_le_norm_gmresSmallResidual_add_defects_of_le_add {A : Matrix n n 𝕜}
    {b x₀ xhat : n → 𝕜} {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜}
    {y ybar : Fin q → 𝕜} {β : ℝ} {E : Matrix n (Fin q) 𝕜} {s d : n → 𝕜} {ε η : ℝ}
    (hε : 0 ≤ ε)
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hstart : b - A *ᵥ x₀ = (β : 𝕜) • (V *ᵥ Pi.single 0 1) + s)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d)
    (hls : ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ ≤
      ‖WithLp.toLp 2 (gmresSmallResidual H ybar β)‖ + η) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤
      (1 + ε) * (‖WithLp.toLp 2 (gmresSmallResidual H ybar β)‖ + η) + ‖WithLp.toLp 2 s‖ +
        specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ := by
  refine (norm_sub_mulVec_le_norm_gmresSmallResidual_add_defects hV hArnoldi hstart hrec).trans ?_
  have h1 : (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ ≤
      (1 + ε) * (‖WithLp.toLp 2 (gmresSmallResidual H ybar β)‖ + η) :=
    mul_le_mul_of_nonneg_left hls (by linarith)
  linarith

/-- **The true-residual stopping test**: if the small residual, the loss of orthonormality and
the three defects fit into the tolerance, the true residual does. A run that evaluates
$\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\|$ may therefore stop when
$$(1 + \varepsilon)\,\|\beta\mathbf{e}_0 - \underline{\mathbf{H}}\mathbf{y}\| + \|\mathbf{s}\| +
\|\mathbf{E}\|_2\|\mathbf{y}\| + \|\mathbf{A}\|_2\|\mathbf{d}\| \le \tau \,,$$
for the tolerance $\tau$ (`tol` in the statement), and the theorem returns
$\|\mathbf{b} - \mathbf{A}\hat{\mathbf{x}}\| \le \tau$ for the iterate it holds. The
inequalities are the certificate; the arithmetic bounds they consume are not part of this
statement. [Greenbaum1997, §3]; locators to verify. -/
theorem norm_sub_mulVec_le_of_norm_gmresSmallResidual_add_defects_le {A : Matrix n n 𝕜}
    {b x₀ xhat : n → 𝕜} {V : Matrix n (Fin (q + 1)) 𝕜} {H : Matrix (Fin (q + 1)) (Fin q) 𝕜}
    {y : Fin q → 𝕜} {β : ℝ} {E : Matrix n (Fin q) 𝕜} {s d : n → 𝕜} {ε tol : ℝ}
    (hV : ∀ w : Fin (q + 1) → 𝕜, ‖WithLp.toLp 2 (V *ᵥ w)‖ ≤ (1 + ε) * ‖WithLp.toLp 2 w‖)
    (hArnoldi : A * V.submatrix id Fin.castSucc = V * H + E)
    (hstart : b - A *ᵥ x₀ = (β : 𝕜) • (V *ᵥ Pi.single 0 1) + s)
    (hrec : xhat = x₀ + V.submatrix id Fin.castSucc *ᵥ y + d)
    (htol : (1 + ε) * ‖WithLp.toLp 2 (gmresSmallResidual H y β)‖ + ‖WithLp.toLp 2 s‖ +
      specNorm E * ‖WithLp.toLp 2 y‖ + specNorm A * ‖WithLp.toLp 2 d‖ ≤ tol) :
    ‖WithLp.toLp 2 (b - A *ᵥ xhat)‖ ≤ tol :=
  (norm_sub_mulVec_le_norm_gmresSmallResidual_add_defects hV hArnoldi hstart hrec).trans htol

/-! ### The exact Arnoldi run has no gap -/

/-- **The exact Arnoldi run has no residual gap**: with the canonical Arnoldi basis
$\mathbf{V} = \mathsf{arnoldiMatrix}(\mathbf{A}, \mathbf{r}_0, q + 1)$, the Hessenberg matrix
$\mathbf{V}_{q+1}^{\mathsf{H}}\mathbf{A}\mathbf{V}_q$ it defines and the pseudoinverse's small
solution, the true residual at $\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,q)$
equals the transported small residual. The Arnoldi, starting-residual and reconstruction
defects all vanish. This is
`NLAlib.sub_mulVec_eq_mulVec_gmresSmallResidual_add_defects` instantiated with
`NLAlib.mul_arnoldiMatrix`, `NLAlib.conjTranspose_arnoldiMatrix_mulVec_self` and
`NLAlib.gmresIterate_eq_arnoldiMatrix`. See [Saad2003, §6.5.1] for the exact algorithm. -/
theorem sub_mulVec_gmresIterate_eq_mulVec_gmresSmallResidual [DecidableEq n]
    (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (q : ℕ) :
    b - A *ᵥ gmresIterate A b x₀ q =
      arnoldiMatrix A (b - A *ᵥ x₀) (q + 1) *ᵥ
        gmresSmallResidual
          ((arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))ᴴ * A * arnoldiMatrix A (b - A *ᵥ x₀) q)
          ((‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) •
            (pinv ((arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))ᴴ * A *
              arnoldiMatrix A (b - A *ᵥ x₀) q) *ᵥ Pi.single 0 1))
          ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  have hsub : (arnoldiMatrix A (b - A *ᵥ x₀) (q + 1)).submatrix id Fin.castSucc =
      arnoldiMatrix A (b - A *ᵥ x₀) q :=
    arnoldiMatrix_submatrix_castLE A (b - A *ᵥ x₀) (Nat.le_succ q)
  have hArnoldi : A * (arnoldiMatrix A (b - A *ᵥ x₀) (q + 1)).submatrix id Fin.castSucc =
      arnoldiMatrix A (b - A *ᵥ x₀) (q + 1) *
        ((arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))ᴴ * A *
          arnoldiMatrix A (b - A *ᵥ x₀) q) + 0 := by
    rw [add_zero, hsub]
    exact mul_arnoldiMatrix A _ q
  have hstart : b - A *ᵥ x₀ = (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) •
      ((arnoldiMatrix A (b - A *ᵥ x₀) (q + 1)) *ᵥ Pi.single 0 1) + 0 := by
    rw [add_zero, ← Matrix.mulVec_smul, ← conjTranspose_arnoldiMatrix_mulVec_self A _ q,
      Matrix.mulVec_mulVec, arnoldiMatrix, gramSchmidtQ_mul_conjTranspose]
    exact (rangeProjector_mulVec_eq_self_iff.mpr
      (self_mem_krylovSpace A (b - A *ᵥ x₀) (Nat.succ_pos q))).symm
  have hrec : gmresIterate A b x₀ q =
      x₀ + (arnoldiMatrix A (b - A *ᵥ x₀) (q + 1)).submatrix id Fin.castSucc *ᵥ
        ((‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) •
          (pinv ((arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))ᴴ * A *
            arnoldiMatrix A (b - A *ᵥ x₀) q) *ᵥ Pi.single 0 1)) + 0 := by
    rw [add_zero, gmresIterate_eq_arnoldiMatrix, hsub, Matrix.mulVec_smul]
  have key := sub_mulVec_eq_mulVec_gmresSmallResidual_add_defects (A := A) (b := b) (x₀ := x₀)
    (xhat := gmresIterate A b x₀ q)
    (V := arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))
    (H := (arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))ᴴ * A * arnoldiMatrix A (b - A *ᵥ x₀) q)
    (y := (‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ : 𝕜) •
      (pinv ((arnoldiMatrix A (b - A *ᵥ x₀) (q + 1))ᴴ * A *
        arnoldiMatrix A (b - A *ᵥ x₀) q) *ᵥ Pi.single 0 1))
    (β := ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖) (E := 0) (s := 0) (d := 0)
    hArnoldi hstart hrec
  simpa using key

end NLAlib
