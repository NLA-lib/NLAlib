/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import NLAlib.ForMathlib.LinearAlgebra.Matrix.Rank
public import NLAlib.Matrix.Spectral.LyapunovResidual

/-!
# Low-rank ADI for the continuous Lyapunov equation

The alternating direction implicit (ADI) iteration for
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ with real positive shifts.
One sweep at a shift $p$ is two shifted solves,
$$(\mathbf{A}-p\mathbf{I})\mathbf{Y}=-\mathbf{Q}-\mathbf{X}(\mathbf{A}^{\mathsf{H}}+p\mathbf{I}),
\qquad
\mathbf{X}'(\mathbf{A}^{\mathsf{H}}-p\mathbf{I})=-\mathbf{Q}-(\mathbf{A}+p\mathbf{I})\mathbf{Y},$$
so only matrices of the form $\mathbf{A}-p\mathbf{I}$ have to be factorised. The shift enters the
error through the Cayley transform
$\mathbf{C}_p=(\mathbf{A}+p\mathbf{I})(\mathbf{A}-p\mathbf{I})^{-1}$, which maps the open left
half plane into the open unit disc: for $\operatorname{Re}\lambda<0$ and $p>0$ the eigenvalue
$\lambda$ becomes $(\lambda+p)/(\lambda-p)$, of modulus below one. For real data and
$\mathbf{Q}=\mathbf{B}\mathbf{B}^{\mathsf{T}}$, this sweep uses the negative shift $-p$ in
[BennerLiPenzl2008, Equation (11)], with the second equation transposed.

The sweep is affine in the current iterate, its linear part is the congruence
$\mathbf{E}\mapsto\mathbf{C}_p\mathbf{E}\mathbf{C}_p^{\mathsf{H}}$, and an exact solution is a
fixed point. Hence the error after $k$ sweeps from $\mathbf{X}_0=0$ is
$-\mathbf{S}_k\mathbf{X}\mathbf{S}_k^{\mathsf{H}}$, with $\mathbf{S}_k$ the product of the first
$k$ Cayley transforms. The residual $\mathbf{S}_k\mathbf{Q}\mathbf{S}_k^{\mathsf{H}}$ has rank
at most $\operatorname{rank}\mathbf{Q}$. For $\mathbf{Q}=\mathbf{B}\mathbf{B}^{\mathsf{H}}$ the
residual is positive semidefinite and the iterate itself is a sum of
`k` low-rank outer products, so its rank is at most $k\operatorname{rank}\mathbf{B}$.

`LyapunovAdiCertificate` turns the residual into a rigorous a posteriori error bound under strict
dissipativity, and `LyapunovAdiConvergence` estimates the Cayley product for Hermitian negative
definite $\mathbf{A}$ on a spectral interval.

## Main definitions

* `NLAlib.adiCayley`: the Cayley transform
  $(\mathbf{A}+p\mathbf{I})(\mathbf{A}-p\mathbf{I})^{-1}$ at a real shift.
* `NLAlib.AdiShift`: a sequence of real positive shifts with invertible shifted matrices.
* `NLAlib.adiHalfStep`, `NLAlib.adiSecondHalfStep`, `NLAlib.adiStep`: the two shifted solves of a
  sweep and the sweep itself.
* `NLAlib.adiIterate`: $k$ sweeps from $\mathbf{X}_0=0$.
* `NLAlib.adiCayleyProduct`, `NLAlib.adiColumn`: the Cayley product and the low-rank columns.

## Main results

* `NLAlib.adiCayley_lyapunov_eq`: a solution `X` satisfies
  $\mathbf{X}-\mathbf{C}_p\mathbf{X}\mathbf{C}_p^{\mathsf{H}}=
  (\mathbf{A}-p\mathbf{I})^{-1}(2p\mathbf{Q})(\mathbf{A}^{\mathsf{H}}-p\mathbf{I})^{-1}$.
* `NLAlib.adiStep_fixed`, `NLAlib.adiStep_sub`: a sweep is affine, and the exact solution is a
  fixed point of it.
* `NLAlib.lyapunovResidual_adiIterate`: the residual-factor identity
  $\mathbf{A}\mathbf{X}_k+\mathbf{X}_k\mathbf{A}^{\mathsf{H}}+\mathbf{Q}
  =\mathbf{S}_k\mathbf{Q}\mathbf{S}_k^{\mathsf{H}}$.
* `NLAlib.adiIterate_error`:
  $\mathbf{X}_k-\mathbf{X}=-\mathbf{S}_k\mathbf{X}\mathbf{S}_k^{\mathsf{H}}$.
* `NLAlib.adiIterate_eq_sum`: $\mathbf{X}_k=\sum_{i<k}\mathbf{V}_i\mathbf{V}_i^{\mathsf{H}}$.
* `NLAlib.rank_adiIterate_le`: $\operatorname{rank}\mathbf{X}_k\le k\operatorname{rank}\mathbf{B}$.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n]

/-! ### The Cayley transform at a real shift -/

/-- The **Cayley transform** of a matrix at a real shift:
$$\mathbf{C}_p=(\mathbf{A}+p\mathbf{I})(\mathbf{A}-p\mathbf{I})^{-1}.$$
If $p>0$ and $\mathbf{A}-p\mathbf{I}$ is invertible, an eigenvalue $\lambda$ of $\mathbf{A}$
maps to $(\lambda+p)/(\lambda-p)$, of modulus below one exactly when
$\operatorname{Re}\lambda<0$. It is a rational function of $\mathbf{A}$, so it commutes with
$\mathbf{A}$. Invertibility of $\mathbf{A}-p\mathbf{I}$ is a hypothesis of the lemmas below, not
part of the definition. No printed source. -/
noncomputable def adiCayley (A : Matrix n n 𝕜) (p : ℝ) : Matrix n n 𝕜 :=
  (A + (p : 𝕜) • 1) * (A - (p : 𝕜) • 1)⁻¹

omit [Fintype n] in
/-- The conjugate transpose of a shifted matrix is the shifted matrix of the conjugate transpose,
the shift being real. -/
theorem conjTranspose_sub_smul_one (A : Matrix n n 𝕜) (p : ℝ) :
    (A - (p : 𝕜) • 1)ᴴ = Aᴴ - (p : 𝕜) • 1 := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    Matrix.conjTranspose_one]

omit [Fintype n] in
/-- The conjugate transpose of a shifted matrix is the shifted matrix of the conjugate transpose,
for the plus sign. -/
theorem conjTranspose_add_smul_one (A : Matrix n n 𝕜) (p : ℝ) :
    (A + (p : 𝕜) • 1)ᴴ = Aᴴ + (p : 𝕜) • 1 := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    Matrix.conjTranspose_one]

/-- An invertible shifted matrix has an invertible conjugate-transpose shift. -/
theorem isUnit_conjTranspose_sub_smul_one {A : Matrix n n 𝕜} {p : ℝ}
    (h : IsUnit (A - (p : 𝕜) • 1)) : IsUnit (Aᴴ - (p : 𝕜) • 1) := by
  rw [← conjTranspose_sub_smul_one, ← Matrix.star_eq_conjTranspose]
  exact h.star

/-- A scalar multiple of the identity commutes with every matrix. -/
theorem commute_smul_one (c : 𝕜) (M : Matrix n n 𝕜) : Commute (c • (1 : Matrix n n 𝕜)) M := by
  have h : c • (1 : Matrix n n 𝕜) = algebraMap 𝕜 (Matrix n n 𝕜) c :=
    (Algebra.algebraMap_eq_smul_one c).symm
  rw [h]
  exact Algebra.commutes c M

/-- Two shifted matrices commute, with the two signs. -/
theorem commute_add_sub_smul_one (A : Matrix n n 𝕜) (p q : ℝ) :
    Commute (A + (p : 𝕜) • 1) (A - (q : 𝕜) • 1) :=
  ((Commute.refl A).sub_right (commute_smul_one (c := (q : 𝕜)) A).symm).add_left
    (commute_smul_one (c := (p : 𝕜)) (A - (q : 𝕜) • 1))

/-- Two shifted matrices commute, with the two signs. -/
theorem commute_sub_add_smul_one (A : Matrix n n 𝕜) (p q : ℝ) :
    Commute (A - (p : 𝕜) • 1) (A + (q : 𝕜) • 1) :=
  ((Commute.refl A).add_right (commute_smul_one (c := (q : 𝕜)) A).symm).sub_left
    (commute_smul_one (c := (p : 𝕜)) (A + (q : 𝕜) • 1))

/-- Two shifted matrices commute, with the two signs. -/
theorem commute_sub_sub_smul_one (A : Matrix n n 𝕜) (p q : ℝ) :
    Commute (A - (p : 𝕜) • 1) (A - (q : 𝕜) • 1) :=
  ((Commute.refl A).sub_right (commute_smul_one (c := (q : 𝕜)) A).symm).sub_left
    (commute_smul_one (c := (p : 𝕜)) (A - (q : 𝕜) • 1))

/-- Two shifted matrices commute, with the two signs. -/
theorem commute_add_add_smul_one (A : Matrix n n 𝕜) (p q : ℝ) :
    Commute (A + (p : 𝕜) • 1) (A + (q : 𝕜) • 1) :=
  ((Commute.refl A).add_right (commute_smul_one (c := (q : 𝕜)) A).symm).add_left
    (commute_smul_one (c := (p : 𝕜)) (A + (q : 𝕜) • 1))

/-- The inverse of an invertible matrix commutes with everything the matrix commutes with. -/
theorem Commute.inv_of_isUnit {M N : Matrix n n 𝕜} (h : Commute M N) (hM : IsUnit M) :
    Commute M⁻¹ N := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  change M⁻¹ * N = N * M⁻¹
  calc M⁻¹ * N = M⁻¹ * N * (M * M⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = M⁻¹ * (N * M) * M⁻¹ := by noncomm_ring
    _ = M⁻¹ * (M * N) * M⁻¹ := by rw [h.eq]
    _ = M⁻¹ * M * N * M⁻¹ := by noncomm_ring
    _ = N * M⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Everything commuting with an invertible matrix commutes with its inverse. -/
theorem Commute.inv_right_of_isUnit {M N : Matrix n n 𝕜} (h : Commute M N) (hN : IsUnit N) :
    Commute M N⁻¹ :=
  (Commute.inv_of_isUnit h.symm hN).symm

/-- A scalar multiple of the identity commutes with every matrix. -/
theorem smul_one_mul_comm (p : ℝ) (X : Matrix n n 𝕜) :
    (p : 𝕜) • (1 : Matrix n n 𝕜) * X = X * ((p : 𝕜) • (1 : Matrix n n 𝕜)) :=
  (commute_smul_one (p : 𝕜) X).eq

/-- The two shifts of a sweep commute: both are polynomials in `A` and in the scalar identity. -/
theorem sub_smul_one_mul_add_smul_one (A : Matrix n n 𝕜) (p : ℝ) :
    (A - (p : 𝕜) • 1) * (A + (p : 𝕜) • 1) = (A + (p : 𝕜) • 1) * (A - (p : 𝕜) • 1) :=
  (commute_sub_add_smul_one A p p).eq

/-- The Cayley transform solves the shifted equation from the left:
$(\mathbf{A}-p\mathbf{I})\mathbf{C}_p=\mathbf{A}+p\mathbf{I}$. -/
theorem sub_smul_one_mul_adiCayley {A : Matrix n n 𝕜} {p : ℝ}
    (h : IsUnit (A - (p : 𝕜) • 1)) : (A - (p : 𝕜) • 1) * adiCayley A p = A + (p : 𝕜) • 1 := by
  have hdet : IsUnit (A - (p : 𝕜) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [adiCayley, ← Matrix.mul_assoc, sub_smul_one_mul_add_smul_one, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- The Cayley transform solves the shifted equation from the right:
$\mathbf{C}_p(\mathbf{A}-p\mathbf{I})=\mathbf{A}+p\mathbf{I}$. -/
theorem adiCayley_mul_sub_smul_one {A : Matrix n n 𝕜} {p : ℝ}
    (h : IsUnit (A - (p : 𝕜) • 1)) : adiCayley A p * (A - (p : 𝕜) • 1) = A + (p : 𝕜) • 1 := by
  have hdet : IsUnit (A - (p : 𝕜) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [adiCayley, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- The resolvent of a shifted matrix commutes with any other shift of `A`. -/
theorem mul_nonsing_inv_sub_smul_one_mul_add_smul_one {A : Matrix n n 𝕜} {p : ℝ}
    (h : IsUnit (A - (p : 𝕜) • 1)) (q : ℝ) :
    (A - (p : 𝕜) • 1)⁻¹ * (A + (q : 𝕜) • 1)
      = (A + (q : 𝕜) • 1) * (A - (p : 𝕜) • 1)⁻¹ :=
  (Commute.inv_of_isUnit (commute_sub_add_smul_one A p q) h).eq

/-- The resolvent of a shifted matrix commutes with the other shift of the same `p`. -/
theorem mul_nonsing_inv_sub_smul_one_add_smul_one {A : Matrix n n 𝕜} {p : ℝ}
    (h : IsUnit (A - (p : 𝕜) • 1)) :
    (A - (p : 𝕜) • 1)⁻¹ * (A + (p : 𝕜) • 1)
      = (A + (p : 𝕜) • 1) * (A - (p : 𝕜) • 1)⁻¹ :=
  mul_nonsing_inv_sub_smul_one_mul_add_smul_one h p

/-- Cayley transforms of one matrix commute, both being rational functions of `A`. -/
theorem adiCayley_mul_comm {A : Matrix n n 𝕜} {p q : ℝ} (hp : IsUnit (A - (p : 𝕜) • 1))
    (hq : IsUnit (A - (q : 𝕜) • 1)) :
    adiCayley A p * adiCayley A q = adiCayley A q * adiCayley A p := by
  have h1 : Commute (A + (p : 𝕜) • 1) (A + (q : 𝕜) • 1) := commute_add_add_smul_one A p q
  have h2 : Commute (A + (p : 𝕜) • 1) ((A - (q : 𝕜) • 1)⁻¹) :=
    Commute.inv_right_of_isUnit (commute_add_sub_smul_one A p q) hq
  have h3 : Commute ((A - (p : 𝕜) • 1)⁻¹) (A + (q : 𝕜) • 1) :=
    Commute.inv_of_isUnit (commute_sub_add_smul_one A p q) hp
  have h4 : Commute ((A - (p : 𝕜) • 1)⁻¹) ((A - (q : 𝕜) • 1)⁻¹) :=
    Commute.inv_of_isUnit
      (Commute.inv_right_of_isUnit (commute_sub_sub_smul_one A p q) hq) hp
  rw [adiCayley, adiCayley]
  exact ((h1.mul_left h3).mul_right (h2.mul_left h4)).eq

/-- The Cayley transform commutes with `A`. -/
theorem commute_adiCayley {A : Matrix n n 𝕜} {p : ℝ} (h : IsUnit (A - (p : 𝕜) • 1)) :
    A * adiCayley A p = adiCayley A p * A := by
  have h1 := sub_smul_one_mul_adiCayley h
  have h2 := adiCayley_mul_sub_smul_one h
  calc A * adiCayley A p
      = ((A - (p : 𝕜) • 1) + (p : 𝕜) • 1) * adiCayley A p := by rw [sub_add_cancel]
    _ = (A - (p : 𝕜) • 1) * adiCayley A p + (p : 𝕜) • 1 * adiCayley A p := by rw [Matrix.add_mul]
    _ = (A + (p : 𝕜) • 1) + adiCayley A p * ((p : 𝕜) • 1) := by rw [h1, smul_one_mul_comm]
    _ = adiCayley A p * ((A - (p : 𝕜) • 1) + (p : 𝕜) • 1) := by rw [Matrix.mul_add, h2]
    _ = adiCayley A p * A := by rw [sub_add_cancel]

/-! ### The residual and the two half steps of a sweep -/

/-- The **first half step** of an ADI sweep at the real shift $p$: the solution
$\mathbf{Y}$ of $(\mathbf{A}-p\mathbf{I})\mathbf{Y}=-\mathbf{Q}-\mathbf{X}(\mathbf{A}^{\mathsf{H}}
+p\mathbf{I})$. Only $\mathbf{A}-p\mathbf{I}$ is inverted. No printed source. -/
noncomputable def adiHalfStep (A Q : Matrix n n 𝕜) (p : ℝ) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (A - (p : 𝕜) • 1)⁻¹ * (-Q - X * (Aᴴ + (p : 𝕜) • 1))

/-- The **second half step** of an ADI sweep at the real shift $p$: the solution $\mathbf{X}'$ of
$\mathbf{X}'(\mathbf{A}^{\mathsf{H}}-p\mathbf{I})=-\mathbf{Q}-(\mathbf{A}+p\mathbf{I})\mathbf{Y}$.
Only $\mathbf{A}^{\mathsf{H}}-p\mathbf{I}$ is inverted. No printed source. -/
noncomputable def adiSecondHalfStep (A Q : Matrix n n 𝕜) (p : ℝ) (Y : Matrix n n 𝕜) :
    Matrix n n 𝕜 :=
  (-Q - (A + (p : 𝕜) • 1) * Y) * (Aᴴ - (p : 𝕜) • 1)⁻¹

/-- One **ADI sweep** at the real shift $p$: the two half steps composed. No printed source. -/
noncomputable def adiStep (A Q : Matrix n n 𝕜) (p : ℝ) (X : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  adiSecondHalfStep A Q p (adiHalfStep A Q p X)

/-- Ring bookkeeping for the first half step. -/
private theorem adiHalfStep_sub_ring {R : Type*} [Ring R] (e q x y n : R) :
    e * (-q - x * n) - e * (-q - y * n) = -(e * ((x - y) * n)) := by
  noncomm_ring

/-- Ring bookkeeping for the second half step. -/
private theorem adiSecondHalfStep_sub_ring {R : Type*} [Ring R] (q a x y d : R) :
    (-q - a * x - (-q - a * y)) * d = -(a * (x - y) * d) := by
  noncomm_ring

/-- The first half step is affine: the difference of two of its values is the shift-free
expression on the difference. It inverts nothing, so it needs no hypothesis. -/
theorem adiHalfStep_sub (A Q : Matrix n n 𝕜) (p : ℝ) (X Y : Matrix n n 𝕜) :
    adiHalfStep A Q p X - adiHalfStep A Q p Y
      = -((A - (p : 𝕜) • 1)⁻¹ * ((X - Y) * (Aᴴ + (p : 𝕜) • 1))) := by
  simp only [adiHalfStep]
  exact adiHalfStep_sub_ring (R := Matrix n n 𝕜) _ _ _ _ _

/-- The second half step is affine, with right multiplication by the shifted resolvent. -/
theorem adiSecondHalfStep_sub (A Q : Matrix n n 𝕜) (p : ℝ) (X Y : Matrix n n 𝕜) :
    adiSecondHalfStep A Q p X - adiSecondHalfStep A Q p Y
      = -((A + (p : 𝕜) • 1) * (X - Y) * (Aᴴ - (p : 𝕜) • 1)⁻¹) := by
  simp only [adiSecondHalfStep]
  rw [← Matrix.sub_mul]
  exact adiSecondHalfStep_sub_ring (R := Matrix n n 𝕜) _ _ _ _ _

/-- One sweep has the exact solution as a fixed point. If
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ then one ADI sweep at a shift
$p$ with $\mathbf{A}-p\mathbf{I}$ invertible returns $\mathbf{X}$ unchanged. No printed source. -/
theorem adiStep_fixed {A Q X : Matrix n n 𝕜} {p : ℝ} (hE : IsUnit (A - (p : 𝕜) • 1))
    (hX : A * X + X * Aᴴ = -Q) : adiStep A Q p X = X := by
  have hD := isUnit_conjTranspose_sub_smul_one hE
  have hdetE : IsUnit (A - (p : 𝕜) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hE
  have hdetD : IsUnit (Aᴴ - (p : 𝕜) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hPX : ((p : 𝕜) • 1) * X = X * ((p : 𝕜) • 1) := smul_one_mul_comm p X
  have hAX : A * X = -Q - X * Aᴴ := by rw [← hX]; abel
  have hXA : X * Aᴴ = -Q - A * X := by rw [← hX]; abel
  have hMX : (A - (p : 𝕜) • 1) * X = -Q - X * (Aᴴ + (p : 𝕜) • 1) := by
    calc (A - (p : 𝕜) • 1) * X = A * X - ((p : 𝕜) • 1) * X := by rw [Matrix.sub_mul]
      _ = (-Q - X * Aᴴ) - X * ((p : 𝕜) • 1) := by rw [hAX, hPX]
      _ = -Q - X * (Aᴴ + (p : 𝕜) • 1) := by rw [Matrix.mul_add]; abel
  have hM : adiHalfStep A Q p X = X := by
    rw [adiHalfStep, ← hMX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetE, Matrix.one_mul]
  have hX2 : -Q - (A + (p : 𝕜) • 1) * X = X * (Aᴴ - (p : 𝕜) • 1) := by
    calc -Q - (A + (p : 𝕜) • 1) * X = -Q - (A * X + ((p : 𝕜) • 1) * X) := by rw [Matrix.add_mul]
      _ = -Q - A * X - X * ((p : 𝕜) • 1) := by rw [hPX]; abel
      _ = X * Aᴴ - X * ((p : 𝕜) • 1) := by rw [hXA]
      _ = X * (Aᴴ - (p : 𝕜) • 1) := by rw [Matrix.mul_sub]
  have hinvD : (Aᴴ - (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetD
  simp only [adiStep, adiSecondHalfStep]
  rw [hM, hX2]
  simp only [Matrix.mul_assoc, hinvD, Matrix.mul_one]

/-- For a real shift, the Cayley transform of the conjugate transpose is the conjugate transpose
of the Cayley transform. -/
theorem adiCayley_conjTranspose {A : Matrix n n 𝕜} {p : ℝ}
    (h : IsUnit (A - (p : 𝕜) • 1)) : (adiCayley A p)ᴴ = adiCayley Aᴴ p := by
  have hD : IsUnit (Aᴴ - (p : 𝕜) • 1) := isUnit_conjTranspose_sub_smul_one h
  rw [adiCayley, adiCayley, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    conjTranspose_sub_smul_one, conjTranspose_add_smul_one]
  exact mul_nonsing_inv_sub_smul_one_add_smul_one hD

/-- Ring bookkeeping: the two associations of a product of five factors agree, with the shift
atoms kept opaque. -/
private theorem mul_mul_mul_mul_assoc {R : Type*} [Ring R] (a b c d e : R) :
    a * (b * (c * d)) * e = (a * b) * c * (d * e) := by
  noncomm_ring

/-- Ring bookkeeping: two signs cancel in a product. -/
private theorem neg_mul_neg_mul_mul {R : Type*} [Ring R] (a b e : R) :
    -((a * (-b) * e)) = a * b * e := by
  noncomm_ring

/-- One sweep is **affine**, with the Cayley congruence as its linear part:
$$\mathsf{adiStep}(\mathbf{X})-\mathsf{adiStep}(\mathbf{Y})
=\mathbf{C}_p(\mathbf{X}-\mathbf{Y})\mathbf{C}_p^{\mathsf{H}}.$$
The hypothesis is invertibility of the shifted matrix, needed to identify the two resolvents of
the half steps with the Cayley transform. -/
theorem adiStep_sub {A Q : Matrix n n 𝕜} {p : ℝ} (hE : IsUnit (A - (p : 𝕜) • 1))
    (X Y : Matrix n n 𝕜) :
    adiStep A Q p X - adiStep A Q p Y
      = adiCayley A p * (X - Y) * (adiCayley A p)ᴴ := by
  have h1 := adiSecondHalfStep_sub A Q p (adiHalfStep A Q p X) (adiHalfStep A Q p Y)
  have h2 := adiHalfStep_sub A Q p X Y
  have hc : (adiCayley A p)ᴴ = (Aᴴ + (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹ := by
    rw [adiCayley_conjTranspose hE, adiCayley]
  simp only [adiStep]
  rw [h1, h2, hc, neg_mul_neg_mul_mul, adiCayley, mul_mul_mul_mul_assoc]

/-- Ring bookkeeping for the one-step identity: a Cayley congruence applied to a difference of
the form `x - c x d` splits into the two products, the shift `f` being an atom. -/
private theorem mul_sub_mul_mul {R : Type*} [Ring R] (f g x c d : R) :
    f * (x - c * x * d) * g = f * x * g - (f * c) * x * (d * g) := by
  noncomm_ring

omit [DecidableEq n] in
/-- A scalar slides out of a product of three matrices. -/
theorem mul_smul_mul (c : 𝕜) (S M T : Matrix n n 𝕜) :
    S * (c • M) * T = c • (S * M * T) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The one-step Lyapunov identity. If $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}
=-\mathbf{Q}$, then the Cayley congruence moves the solution by a shift correction whose two
factors are the shifted resolvents:
$$\mathbf{X}-\mathbf{C}_p\mathbf{X}\mathbf{C}_p^{\mathsf{H}}
=(\mathbf{A}-p\mathbf{I})^{-1}(2p\mathbf{Q})(\mathbf{A}^{\mathsf{H}}-p\mathbf{I})^{-1}.$$
No printed source. -/
theorem adiCayley_lyapunov_eq {A Q X : Matrix n n 𝕜} {p : ℝ} (hE : IsUnit (A - (p : 𝕜) • 1))
    (hX : A * X + X * Aᴴ = -Q) :
    X - adiCayley A p * X * (adiCayley A p)ᴴ
      = (A - (p : 𝕜) • 1)⁻¹ * (((2 * p : ℝ) : 𝕜) • Q) * (Aᴴ - (p : 𝕜) • 1)⁻¹ := by
  have hD : IsUnit (Aᴴ - (p : 𝕜) • 1) := isUnit_conjTranspose_sub_smul_one hE
  have hdetE : IsUnit (A - (p : 𝕜) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hE
  have hdetD : IsUnit (Aᴴ - (p : 𝕜) • 1).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hinvE : (A - (p : 𝕜) • 1)⁻¹ * (A - (p : 𝕜) • 1) = 1 := Matrix.nonsing_inv_mul _ hdetE
  have hinvD : (Aᴴ - (p : 𝕜) • 1)⁻¹ * (Aᴴ - (p : 𝕜) • 1) = 1 := Matrix.nonsing_inv_mul _ hdetD
  have hinvD' : (Aᴴ - (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetD
  have h1 : (A - (p : 𝕜) • 1) * adiCayley A p = A + (p : 𝕜) • 1 :=
    sub_smul_one_mul_adiCayley hE
  have hC' : (adiCayley A p)ᴴ = (Aᴴ + (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹ := by
    rw [adiCayley_conjTranspose hE, adiCayley]
  have h2 : (adiCayley A p)ᴴ * (Aᴴ - (p : 𝕜) • 1) = Aᴴ + (p : 𝕜) • 1 := by
    rw [hC', Matrix.mul_assoc, hinvD, Matrix.mul_one]
  have hQ : Q = -(A * X + X * Aᴴ) := by rw [hX, neg_neg]
  have key : (A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ)
      * (Aᴴ - (p : 𝕜) • 1) = ((2 * p : ℝ) : 𝕜) • Q := by
    rw [mul_sub_mul_mul, h1, h2, hQ]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
    module
  have step : (A - (p : 𝕜) • 1)⁻¹
        * ((A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ))
        * (Aᴴ - (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹
      = (A - (p : 𝕜) • 1)⁻¹
        * ((A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ)) := by
    rw [Matrix.mul_assoc, hinvD', Matrix.mul_one]
  calc X - adiCayley A p * X * (adiCayley A p)ᴴ
      = (A - (p : 𝕜) • 1)⁻¹
          * ((A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ)) := by
        rw [← Matrix.mul_assoc, hinvE, Matrix.one_mul]
    _ = (A - (p : 𝕜) • 1)⁻¹
          * ((A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ))
          * (Aᴴ - (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹ := by
        rw [step]
    _ = (A - (p : 𝕜) • 1)⁻¹ * (((2 * p : ℝ) : 𝕜) • Q) * (Aᴴ - (p : 𝕜) • 1)⁻¹ := by
        rw [show (A - (p : 𝕜) • 1)⁻¹
              * ((A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ))
              * (Aᴴ - (p : 𝕜) • 1) * (Aᴴ - (p : 𝕜) • 1)⁻¹
            = (A - (p : 𝕜) • 1)⁻¹
              * ((A - (p : 𝕜) • 1) * (X - adiCayley A p * X * (adiCayley A p)ᴴ)
                * (Aᴴ - (p : 𝕜) • 1)) * (Aᴴ - (p : 𝕜) • 1)⁻¹ from by noncomm_ring,
          key]

/-! ### Shift families, the iteration, and its low-rank structure -/

/-- A **family of ADI shifts** admissible for a matrix: real, positive, and each shifted matrix
$\mathbf{A}-p_k\mathbf{I}$ invertible, so that both half steps of every sweep are solvable.
Positivity is what makes the low-rank columns real and the Cayley factors contractive; the sum
$\mathbf{X}_k=\sum_{i<k}\mathbf{V}_i\mathbf{V}_i^{\mathsf{H}}$ uses it, the affine identities of a
single sweep do not. No printed source. -/
structure AdiShift (A : Matrix n n 𝕜) where
  /-- The shift of the `k`-th sweep. -/
  shift : ℕ → ℝ
  /-- Every shift is positive. -/
  pos : ∀ k, 0 < shift k
  /-- Every shifted matrix is invertible. -/
  isUnit : ∀ k, IsUnit (A - (shift k : 𝕜) • 1)

/-- The **ADI iteration** from $\mathbf{X}_0=0$: after `k` sweeps,
`adiIterate A Q s k` is $\mathbf{X}_k$. No printed source. -/
noncomputable def adiIterate (A Q : Matrix n n 𝕜) (s : AdiShift A) : ℕ → Matrix n n 𝕜
  | 0 => 0
  | k + 1 => adiStep A Q (s.shift k) (adiIterate A Q s k)

/-- The product of the first `k` Cayley transforms, the newest sweep on the left. No printed
source. -/
noncomputable def adiCayleyProduct (A : Matrix n n 𝕜) (s : AdiShift A) : ℕ → Matrix n n 𝕜
  | 0 => 1
  | k + 1 => adiCayley A (s.shift k) * adiCayleyProduct A s k

/-- The `k`-th iterate is one sweep applied to the `k`-th. -/
theorem adiIterate_succ (A Q : Matrix n n 𝕜) (s : AdiShift A) (k : ℕ) :
    adiIterate A Q s (k + 1) = adiStep A Q (s.shift k) (adiIterate A Q s k) := rfl

/-- The `(k+1)`-st Cayley product is the `k`-th times one more factor on the left. -/
theorem adiCayleyProduct_succ (A : Matrix n n 𝕜) (s : AdiShift A) (k : ℕ) :
    adiCayleyProduct A s (k + 1) = adiCayley A (s.shift k) * adiCayleyProduct A s k := rfl

/-- Every Cayley product commutes with `A`, each factor being a rational function of `A`. -/
theorem commute_adiCayleyProduct (A : Matrix n n 𝕜) (s : AdiShift A) (k : ℕ) :
    A * adiCayleyProduct A s k = adiCayleyProduct A s k * A := by
  induction k with
  | zero => rw [adiCayleyProduct, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    rw [adiCayleyProduct_succ]
    calc A * (adiCayley A (s.shift k) * adiCayleyProduct A s k)
        = (A * adiCayley A (s.shift k)) * adiCayleyProduct A s k := by rw [Matrix.mul_assoc]
      _ = (adiCayley A (s.shift k) * A) * adiCayleyProduct A s k := by
          rw [commute_adiCayley (s.isUnit k)]
      _ = adiCayley A (s.shift k) * (A * adiCayleyProduct A s k) := by rw [Matrix.mul_assoc]
      _ = adiCayley A (s.shift k) * (adiCayleyProduct A s k * A) := by rw [ih]
      _ = adiCayley A (s.shift k) * adiCayleyProduct A s k * A := by rw [← Matrix.mul_assoc]

/-- The error of the ADI iteration. After $k$ sweeps from $\mathbf{X}_0=0$, the error is the
solution conjugated by the Cayley product:
$$\mathbf{X}_k-\mathbf{X}=-\mathbf{S}_k\mathbf{X}\mathbf{S}_k^{\mathsf{H}}.$$
No printed source. -/
theorem adiIterate_error {A Q : Matrix n n 𝕜} (s : AdiShift A) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -Q) (k : ℕ) :
    adiIterate A Q s k - X
      = -(adiCayleyProduct A s k * X * (adiCayleyProduct A s k)ᴴ) := by
  induction k with
  | zero => simp [adiIterate, adiCayleyProduct]
  | succ k ih =>
    have hfix : adiStep A Q (s.shift k) X = X :=
      adiStep_fixed (s.isUnit k) hX
    have hstep : adiStep A Q (s.shift k) (adiIterate A Q s k) - X
        = adiCayley A (s.shift k) * (adiIterate A Q s k - X)
          * (adiCayley A (s.shift k))ᴴ := by
      conv_lhs => rw [← hfix]
      exact adiStep_sub (s.isUnit k) (adiIterate A Q s k) X
    rw [adiIterate_succ, hstep, ih, adiCayleyProduct_succ, Matrix.conjTranspose_mul]
    noncomm_ring

/-- Residual factorization. Given a solution of
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$, the residual after $k$
sweeps from $\mathbf{X}_0=0$ satisfies
$$\mathbf{A}\mathbf{X}_k+\mathbf{X}_k\mathbf{A}^{\mathsf{H}}+\mathbf{Q}
=\mathbf{S}_k\mathbf{Q}\mathbf{S}_k^{\mathsf{H}}.$$
For $\mathbf{Q}=\mathbf{B}\mathbf{B}^{\mathsf{H}}$ this factors as
$(\mathbf{S}_k\mathbf{B})(\mathbf{S}_k\mathbf{B})^{\mathsf{H}}$.
No printed source. -/
theorem lyapunovResidual_adiIterate {A Q : Matrix n n 𝕜} (s : AdiShift A) {X : Matrix n n 𝕜}
    (hX : A * X + X * Aᴴ = -Q) (k : ℕ) :
    lyapunovResidual A (adiIterate A Q s k) Q
      = adiCayleyProduct A s k * Q * (adiCayleyProduct A s k)ᴴ := by
  set S := adiCayleyProduct A s k with hS
  have herr := adiIterate_error s hX k
  have hcomm : A * S = S * A := commute_adiCayleyProduct A s k
  have hadj : Sᴴ * Aᴴ = Aᴴ * Sᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm]
  have h1 : A * (S * X * Sᴴ) = S * (A * X) * Sᴴ := by
    calc A * (S * X * Sᴴ) = (A * S) * X * Sᴴ := by noncomm_ring
      _ = (S * A) * X * Sᴴ := by rw [hcomm]
      _ = S * (A * X) * Sᴴ := by noncomm_ring
  have h2 : S * X * Sᴴ * Aᴴ = S * (X * Aᴴ) * Sᴴ := by
    calc S * X * Sᴴ * Aᴴ = S * X * (Sᴴ * Aᴴ) := by noncomm_ring
      _ = S * X * (Aᴴ * Sᴴ) := by rw [hadj]
      _ = S * (X * Aᴴ) * Sᴴ := by noncomm_ring
  have hXk : adiIterate A Q s k = X - S * X * Sᴴ := by
    rw [eq_sub_iff_add_eq]
    have h := herr
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel
  have hQ' : Q = -(A * X + X * Aᴴ) := by rw [hX, neg_neg]
  have htot : A * (X - S * X * Sᴴ) + (X - S * X * Sᴴ) * Aᴴ + Q = S * Q * Sᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, hQ']
    noncomm_ring
  rw [lyapunovResidual, hXk, htot]

/-- The `k`-th **low-rank column** of the ADI iteration: the `k`-th generator of the Gramian
factor, a matrix with as many columns as $\mathbf{B}$. With it the iterate is a sum of outer
products, `adiIterate_eq_sum`. No printed source. -/
noncomputable def adiColumn (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (s : AdiShift A) (k : ℕ) :
    Matrix n m 𝕜 :=
  (Real.sqrt (2 * s.shift k) : 𝕜)
    • (adiCayleyProduct A s k * ((A - (s.shift k : 𝕜) • 1)⁻¹ * B))

variable [Fintype m]

/-- The low-rank column's outer product is the shift correction of the one-step identity, the
real scalar `sqrt (2 p)` squaring to `2 p`. No printed source. -/
theorem adiColumn_mul_conjTranspose (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (s : AdiShift A)
    (k : ℕ) :
    adiColumn A B s k * (adiColumn A B s k)ᴴ
      = ((2 * s.shift k : ℝ) : 𝕜)
        • (adiCayleyProduct A s k * ((A - (s.shift k : 𝕜) • 1)⁻¹ * (B * Bᴴ)
            * (Aᴴ - (s.shift k : 𝕜) • 1)⁻¹) * (adiCayleyProduct A s k)ᴴ) := by
  rw [adiColumn, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, conjTranspose_sub_smul_one, RCLike.star_def,
    RCLike.conj_ofReal]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (Real.sqrt (2 * s.shift k) : 𝕜) * (Real.sqrt (2 * s.shift k) : 𝕜)
      = ((2 * s.shift k : ℝ) : 𝕜) by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by linarith [s.pos k])]]
  simp only [Matrix.mul_assoc]

/-- A Cayley transform commutes with every product of Cayley transforms. -/
theorem commute_adiCayley_adiCayleyProduct (A : Matrix n n 𝕜) (s : AdiShift A) (j k : ℕ) :
    Commute (adiCayley A (s.shift j)) (adiCayleyProduct A s k) := by
  induction k with
  | zero => rw [adiCayleyProduct]; exact Commute.one_right _
  | succ k ih =>
    rw [adiCayleyProduct_succ]
    have h : Commute (adiCayley A (s.shift j)) (adiCayley A (s.shift k)) :=
      adiCayley_mul_comm (s.isUnit j) (s.isUnit k)
    exact h.mul_right ih

/-- Ring bookkeeping for one low-rank update, the Cayley transform commuting with the Cayley
product. -/
private theorem adi_shift_step_ring {R : Type*} [Ring R] (s x d c e : R) (h1 : c * s = s * c)
    (h2 : d * e = e * d) :
    s * x * d - (c * s) * x * (d * e) = s * (x - c * x * e) * d := by
  rw [h1, h2]
  noncomm_ring

/-- The low-rank update. One more sweep adds one outer product of the low-rank columns:
$$\mathbf{X}_{k+1}=\mathbf{X}_k+\mathbf{V}_k\mathbf{V}_k^{\mathsf{H}}.$$
No printed source. -/
theorem adiIterate_succ_eq_add_adiColumn_mul_conjTranspose
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    adiIterate A (B * Bᴴ) s (k + 1)
      = adiIterate A (B * Bᴴ) s k + adiColumn A B s k * (adiColumn A B s k)ᴴ := by
  have e1 := adiIterate_error (Q := B * Bᴴ) s hX (k + 1)
  have e2 := adiIterate_error (Q := B * Bᴴ) s hX k
  have hW := adiCayley_lyapunov_eq (Q := B * Bᴴ) (X := X) (s.isUnit k) hX
  have hV := adiColumn_mul_conjTranspose (A := A) (B := B) s k
  have hdiff : adiIterate A (B * Bᴴ) s (k + 1) - adiIterate A (B * Bᴴ) s k
      = adiColumn A B s k * (adiColumn A B s k)ᴴ := by
    rw [hV]
    have hsplit : adiIterate A (B * Bᴴ) s (k + 1) - adiIterate A (B * Bᴴ) s k
        = (adiIterate A (B * Bᴴ) s (k + 1) - X) - (adiIterate A (B * Bᴴ) s k - X) := by abel
    calc adiIterate A (B * Bᴴ) s (k + 1) - adiIterate A (B * Bᴴ) s k
        = -(adiCayleyProduct A s (k + 1) * X * (adiCayleyProduct A s (k + 1))ᴴ)
            - -(adiCayleyProduct A s k * X * (adiCayleyProduct A s k)ᴴ) := by rw [hsplit, e1, e2]
      _ = adiCayleyProduct A s k * X * (adiCayleyProduct A s k)ᴴ
            - adiCayleyProduct A s (k + 1) * X * (adiCayleyProduct A s (k + 1))ᴴ := by abel
      _ = adiCayleyProduct A s k
            * (X - adiCayley A (s.shift k) * X * (adiCayley A (s.shift k))ᴴ)
            * (adiCayleyProduct A s k)ᴴ := by
          rw [adiCayleyProduct_succ, Matrix.conjTranspose_mul]
          exact adi_shift_step_ring (R := Matrix n n 𝕜) _ _ _ _ _
            (commute_adiCayley_adiCayleyProduct A s k k)
            (by rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
              commute_adiCayley_adiCayleyProduct A s k k])
      _ = adiCayleyProduct A s k
            * ((A - (s.shift k : 𝕜) • 1)⁻¹ * (((2 * s.shift k : ℝ) : 𝕜) • (B * Bᴴ))
              * (Aᴴ - (s.shift k : 𝕜) • 1)⁻¹) * (adiCayleyProduct A s k)ᴴ := by rw [hW]
      _ = ((2 * s.shift k : ℝ) : 𝕜)
            • (adiCayleyProduct A s k * ((A - (s.shift k : 𝕜) • 1)⁻¹ * (B * Bᴴ)
              * (Aᴴ - (s.shift k : 𝕜) • 1)⁻¹) * (adiCayleyProduct A s k)ᴴ) := by
          rw [mul_smul_mul, mul_smul_mul]
  have h := hdiff
  rw [sub_eq_iff_eq_add] at h
  rw [h, add_comm]

/-- The iterate is a sum of low-rank outer products:
$$\mathbf{X}_k=\sum_{i<k}\mathbf{V}_i\mathbf{V}_i^{\mathsf{H}},$$
so it is positive semidefinite and its columns span an at most
$k\operatorname{rank}\mathbf{B}$-dimensional space. No printed source. -/
theorem adiIterate_eq_sum {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    adiIterate A (B * Bᴴ) s k
      = ∑ i ∈ Finset.range k, adiColumn A B s i * (adiColumn A B s i)ᴴ := by
  induction k with
  | zero => simp [adiIterate]
  | succ k ih =>
    rw [adiIterate_succ_eq_add_adiColumn_mul_conjTranspose s hX k, ih, Finset.sum_range_succ]

/-- Each column block is a left multiple of $\mathbf{B}$, so its outer product has rank at
most $\operatorname{rank}\mathbf{B}$. The Cayley product may be singular. -/
theorem rank_adiColumn_mul_conjTranspose_le (A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (s : AdiShift A) (k : ℕ) : (adiColumn A B s k * (adiColumn A B s k)ᴴ).rank ≤ B.rank := by
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [adiColumn,
    show ((Real.sqrt (2 * s.shift k) : 𝕜))
        • (adiCayleyProduct A s k * ((A - (s.shift k : 𝕜) • 1)⁻¹ * B))
      = (((Real.sqrt (2 * s.shift k) : 𝕜)) • (1 : Matrix n n 𝕜))
        * (adiCayleyProduct A s k * ((A - (s.shift k : 𝕜) • 1)⁻¹ * B)) by
      rw [Matrix.smul_mul, Matrix.one_mul]]
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  exact Matrix.rank_mul_le_right _ _

/-- The rank bound: after $k$ sweeps the iterate has rank at most
$k\operatorname{rank}\mathbf{B}$, one column block per sweep. No printed source. -/
theorem rank_adiIterate_le {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} (s : AdiShift A)
    {X : Matrix n n 𝕜} (hX : A * X + X * Aᴴ = -(B * Bᴴ)) (k : ℕ) :
    (adiIterate A (B * Bᴴ) s k).rank ≤ k * B.rank := by
  induction k with
  | zero => simp [adiIterate]
  | succ k ih =>
    rw [adiIterate_succ_eq_add_adiColumn_mul_conjTranspose s hX k]
    calc (adiIterate A (B * Bᴴ) s k + adiColumn A B s k * (adiColumn A B s k)ᴴ).rank
        ≤ (adiIterate A (B * Bᴴ) s k).rank
            + (adiColumn A B s k * (adiColumn A B s k)ᴴ).rank := Matrix.rank_add_le _ _
      _ ≤ k * B.rank + B.rank := add_le_add ih (rank_adiColumn_mul_conjTranspose_le A B s k)
      _ = (k + 1) * B.rank := by ring

end NLAlib
