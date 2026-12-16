/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.MINRESRecurrence
public import NLAlib.Krylov.Oracle.LeastSquares

/-!
# Short MINRES in exact real arithmetic

Specialize the preconditioned Paige–Saunders recurrence to one Lanczos vector
per step, a real dot product, and a guarded reciprocal of the Givens pivot.

## Main results

* `NLAlib.Krylov.OracleSolvers.shortState_eq` identifies the Paige–Saunders state.
* `NLAlib.Krylov.OracleSolvers.shortState_x_eq_gmresIterate` gives the GMRES iterate.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open scoped Matrix

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)

/-- The real update with the two stored rotations and directions. -/
noncomputable def shortStep (s : MINRESState ℝ (Fin n)) : MINRESState ℝ (Fin n) :=
  let v := s.lanczos.cur
  let w := A *ᵥ v - s.lanczos.beta • s.lanczos.prev
  let a := v ⬝ᵥ w
  let z := w - a • v
  let y := s.c₂ * s.lanczos.beta
  let t := s.c₁ * y + s.s₁ * a
  let g := s.c₁ * a + -(s.s₁ * y)
  let (c, sn) := givensCoeffs g (magnitude z)
  let r := pivot g (magnitude z)
  let d := (if 0 < r then 1 / r else 0) •
    (v - (s.s₂ * s.lanczos.beta) • s.d₂ - t • s.d₁)
  ⟨⟨v, unitVector z, unitVector z, magnitude z⟩, c, sn, s.c₁, s.s₁,
    -(sn * s.phi), d, s.d₁, s.x + (c * s.phi) • d⟩

/-- Exact zero-start recurrence with no preconditioner. -/
noncomputable def shortState : ℕ → MINRESState ℝ (Fin n)
  | 0 => ⟨⟨0, unitVector b, unitVector b, 0⟩, 1, 0, 1, 0, magnitude b, 0, 0, 0⟩
  | k + 1 => shortStep A (shortState k)

private theorem reciprocal (u v : ℝ) :
    (if 0 < pivot u v then 1 / pivot u v else 0) =
      ((givensCoeffs u v).1 * u + (givensCoeffs u v).2 * v)⁻¹ := by
  rw [givensCoeffs_fst_mul_add]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq]
  simp only [pow_two, pivot, one_div]
  split
  · rfl
  · rw [le_antisymm (le_of_not_gt ‹_›) (Real.sqrt_nonneg _), inv_zero]

private theorem shortStep_eq (s : MINRESState ℝ (Fin n)) (hz : s.lanczos.z = s.lanczos.cur) :
    shortStep A s = minresStep A 1 s := by
  have he (x y : ℝ) : x + -y = -y + x := add_comm _ _
  simp only [shortStep, reciprocal, minresStep, preconditionedLanczosStep,
    preconditionedLanczosAlpha, hz, Matrix.one_mulVec, star_trivial, RCLike.ofReal_real_eq_id,
    RCLike.re_to_real, id_eq, neg_mul, he, unitVector, magnitude]

/-- Agreement with the library recurrence holds even at a zero pivot. -/
theorem shortState_eq (k : ℕ) : shortState A b k = minresState A 1 b 0 k := by
  induction k with
  | zero =>
    simp [shortState, minresState, preconditionedLanczosState, unitVector, magnitude, quadForm]
  | succ k ih =>
    rw [shortState, minresState, shortStep_eq, ih]
    cases k <;> rfl

/-- For symmetric invertible systems the short recurrence returns the GMRES iterate. -/
theorem shortState_x_eq_gmresIterate (hA : A.IsHermitian) (hu : IsUnit A) (k : ℕ) :
    (shortState A b k).x = gmresIterate A b 0 k := by
  rw [shortState_eq, hA.minresState_x_eq_gmresIterate hu]

end NLAlib.Krylov.OracleSolvers
