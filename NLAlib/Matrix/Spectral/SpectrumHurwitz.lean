/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.HurwitzStability
public import NLAlib.Matrix.Spectral.LyapunovEquation
public import NLAlib.Matrix.Spectral.SylvesterEquation

/-!
# The Hurwitz Lyapunov equation as a coprime Sylvester equation

The Lyapunov equation $\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$ is the
Sylvester equation with $\mathbf{B}=-\mathbf{A}^{\mathsf{H}}$. Hurwitz stability makes the pair
coprime: a common eigenvalue would be an eigenvalue of $\mathbf{A}$ whose real part is both
negative and positive. The Sylvester interface of `NLAlib.Matrix.Spectral.SylvesterEquation` then
gives uniqueness and unique solvability for every forcing.

## Main results

* `NLAlib.mem_spectrum_neg_iff`, `NLAlib.mem_spectrum_conjTranspose_iff`: spectra under negation
  and adjunction.
* `NLAlib.IsHurwitzStable.isCoprime_charpoly_neg_conjTranspose`.
* `NLAlib.IsHurwitzStable.eq_zero_of_mul_add_mul_conjTranspose_eq_zero`.
* `NLAlib.IsHurwitzStable.existsUnique_mul_add_mul_conjTranspose_eq_neg`.
-/

@[expose] public section

open scoped Matrix MatrixOrder ComplexOrder

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectrum changes sign under negation. -/
theorem mem_spectrum_neg_iff {A : Matrix n n ℂ} {z : ℂ} :
    z ∈ spectrum ℂ (-A) ↔ -z ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have h : (algebraMap ℂ (Matrix n n ℂ) (-z) - A) =
      -(algebraMap ℂ (Matrix n n ℂ) z - (-A)) := by
    rw [map_neg, neg_sub]
    abel
  rw [h]
  constructor
  · intro hq hu
    exact hq (by simpa using hu.neg)
  · intro hq hu
    exact hq (by simpa using hu.neg)

/-- The spectrum of the adjoint is the conjugate spectrum. -/
theorem mem_spectrum_conjTranspose_iff {A : Matrix n n ℂ} {z : ℂ} :
    z ∈ spectrum ℂ Aᴴ ↔ star z ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have hstar : star (algebraMap ℂ (Matrix n n ℂ) z) = algebraMap ℂ (Matrix n n ℂ) (star z) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
  have h : (algebraMap ℂ (Matrix n n ℂ) (star z) - A) =
      star (algebraMap ℂ (Matrix n n ℂ) z - Aᴴ) := by
    simp only [star_sub, hstar, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [h]
  constructor
  · intro hq hu
    exact hq (by simpa using hu.star)
  · intro hq hu
    exact hq (by simpa using hu.star)

set_option backward.isDefEq.respectTransparency false in
/-- Hurwitz stability makes the Lyapunov equation a coprime Sylvester equation: the
characteristic polynomials of $\mathbf{A}$ and $-\mathbf{A}^{\mathsf{H}}$ share no root, since a
common root would have real part both negative and positive.
[HornJohnson2013, Theorem 2.4.4.1] is the Sylvester criterion applied here. -/
theorem IsHurwitzStable.isCoprime_charpoly_neg_conjTranspose {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) : IsCoprime A.charpoly (-Aᴴ).charpoly := by
  rw [isCoprime_charpoly_iff_disjoint_spectrum]
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have hzA : star (-z) ∈ spectrum ℂ A :=
    mem_spectrum_conjTranspose_iff.mp (mem_spectrum_neg_iff.mp hz')
  have h1 : z.re < 0 := hA z hz
  have h2 : (star (-z)).re < 0 := hA _ hzA
  have h2' : (star (-z)).re = -z.re := by simp
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness for the Hurwitz Lyapunov equation: no nonzero matrix satisfies
$\mathbf{A}\mathbf{E}+\mathbf{E}\mathbf{A}^{\mathsf{H}}=\mathbf{0}$.
This is the injective half of the Sylvester criterion for $(\mathbf{A},-\mathbf{A}^{\mathsf{H}})$.
[HornJohnson2013, Theorem 2.4.4.1]. -/
theorem IsHurwitzStable.eq_zero_of_mul_add_mul_conjTranspose_eq_zero {A E : Matrix n n ℂ}
    (hA : IsHurwitzStable A) (hE : A * E + E * Aᴴ = 0) : E = 0 := by
  have h' : A * E = E * (-Aᴴ) := by
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left hE
  exact eq_zero_of_mul_eq_mul_of_isCoprime_charpoly hA.isCoprime_charpoly_neg_conjTranspose h'

set_option backward.isDefEq.respectTransparency false in
/-- **Hurwitz Lyapunov equation, unique solvability.** For a Hurwitz stable matrix and every
forcing there is exactly one solution of
$\mathbf{A}\mathbf{X}+\mathbf{X}\mathbf{A}^{\mathsf{H}}=-\mathbf{Q}$.
[HornJohnson2013, Theorem 2.4.4.1] via `NLAlib.existsUnique_mul_sub_mul_eq_of_isCoprime_charpoly`.
Result: lyapunov-equation -/
theorem IsHurwitzStable.existsUnique_mul_add_mul_conjTranspose_eq_neg {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) (Q : Matrix n n ℂ) :
    ∃! X : Matrix n n ℂ, A * X + X * Aᴴ = -Q := by
  obtain ⟨X, hX, huniq⟩ :=
    existsUnique_mul_sub_mul_eq_of_isCoprime_charpoly A (-Aᴴ)
      hA.isCoprime_charpoly_neg_conjTranspose (-Q)
  refine ⟨X, ?_, ?_⟩
  · change A * X - X * (-Aᴴ) = -Q at hX
    rwa [Matrix.mul_neg, sub_neg_eq_add] at hX
  · intro Y hY
    apply huniq
    change A * Y - Y * (-Aᴴ) = -Q
    rw [Matrix.mul_neg, sub_neg_eq_add]
    exact hY

end NLAlib
