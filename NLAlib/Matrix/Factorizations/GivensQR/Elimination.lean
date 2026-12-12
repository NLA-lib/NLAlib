/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.GivensLog

/-!
# One packed QR elimination

The scalar routine computes its Givens coefficients from the two pivot words, rotates
the trailing columns, clears the lower pivot, and rotates the full basis on the right.
The earlier columns already have zeros in the two affected rows.

## Main results

* `NLAlib.GivensQR.eliminationRows_error`
  bounds error in the stored row update, including pivot clearing.
-/

@[expose] public section
namespace NLAlib.GivensQR
open Ops
open scoped Matrix

variable {m n : ℕ}

/-- Trailing row update before the two zero writes at the lower pivot. -/
def eliminationSweep (M : Machine ℝ) (i j : Fin m) (c s : ℂ) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  machineRowRotationOn M i j c s k (n - k) A

/-- Stored triangular factor after the trailing row update and forced pivot zero. -/
noncomputable def eliminationRows (M : Machine ℝ) (i j : Fin m) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  let cs := roundedGivensCoeffs M (A i k) (A j k)
  Matrix.of fun r q => if r = j ∧ q = k then 0 else eliminationSweep M i j cs.1 cs.2 k A r q

/-- Stored basis after the adjoint rotation on every row. -/
noncomputable def eliminationBasis (M : Machine ℝ) (i j : Fin m) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  let cs := roundedGivensCoeffs M (A i k) (A j k)
  machineColRotationOn M i j cs.1 cs.2 0 m U

/-- The lower pivot is cleared even when the input pivot pair is zero. -/
@[simp] theorem eliminationRows_pivot (M : Machine ℝ) (i j : Fin m) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) : eliminationRows M i j k A j k = 0 := by
  simp [eliminationRows]

/-- Every column before the pivot column keeps its stored entries. -/
theorem eliminationRows_prefix (M : Machine ℝ) (i j : Fin m) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) (r : Fin m) {q : Fin n} (hq : q < k) :
    eliminationRows M i j k A r q = A r q := by
  simp [eliminationRows, eliminationSweep, machineRowRotationOn, hq.ne,
    not_le.mpr hq]

/-- Rows outside the elimination plane keep all their stored entries. -/
theorem eliminationRows_other (M : Machine ℝ) (i j : Fin m) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) {r : Fin m} (q : Fin n) (hi : r ≠ i) (hj : r ≠ j) :
    eliminationRows M i j k A r q = A r q := by
  simp [eliminationRows, eliminationSweep, machineRowRotationOn, machineRowRotation, hi, hj]

/-- Skipping a prefix of zero row pairs incurs no error relative to the full rotation. -/
private theorem sweep_error {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 100) {i j : Fin m} (hij : i ≠ j) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) (hprefix : ∀ q < k, A i q = 0 ∧ A j q = 0) :
    let cs := roundedGivensCoeffs M (A i k) (A j k)
    let g := givensCoeffs (A i k) (A j k)
    IsRoundedRowRotation (12 * u) i j g.1 g.2 A (eliminationSweep M i j cs.1 cs.2 k A) := by
  have all := isRoundedRowRotation_machineRowRotation hM hu hu' hij (A i k) (A j k) A
  constructor
  · intro r q hi hj
    simp [eliminationSweep, machineRowRotationOn, machineRowRotation, hi, hj]
  · intro q
    by_cases hq : q < k
    · obtain ⟨hi, hj⟩ := hprefix q hq
      simp [eliminationSweep, machineRowRotationOn, not_le.mpr hq,
        givens_mul_apply_left hij, givens_mul_apply_right hij, hi, hj]
    · have h : (k : ℕ) ≤ q ∧ (q : ℕ) < k + (n - k) := by
        have := q.isLt
        have := k.isLt
        exact ⟨Nat.le_of_not_gt hq, by omega⟩
      simpa only [eliminationSweep, machineRowRotationOn, Matrix.of_apply, if_pos h] using all.2 q

/-- The complete stored row update, including the forced zero, has pairwise error at most
$12u$ relative to the exact pivot rotation. -/
theorem eliminationRows_error {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 100) {i j : Fin m} (hij : i ≠ j) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) (hprefix : ∀ q < k, A i q = 0 ∧ A j q = 0) :
    let g := givensCoeffs (A i k) (A j k)
    IsRoundedRowRotation (12 * u) i j g.1 g.2 A (eliminationRows M i j k A) := by
  apply (sweep_error hM hu hu' hij k A hprefix).zero_eliminated k hij
  rw [givens_mul_apply_right hij]
  exact neg_star_givensCoeffs_snd_mul_add _ _

/-- The stored column update has pairwise error at most $12u$ relative to the adjoint
of the same exact pivot rotation. -/
theorem eliminationBasis_error {M : Machine ℝ} {u : ℝ} (hM : StdModel u id M)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 100) {i j : Fin m} (hij : i ≠ j) (k : Fin n)
    (A : Matrix (Fin m) (Fin n) ℂ) (U : Matrix (Fin m) (Fin m) ℂ) :
    let g := givensCoeffs (A i k) (A j k)
    IsRoundedColRotation (12 * u) i j g.1 g.2 U (eliminationBasis M i j k A U) := by
  have all := isRoundedColRotation_machineColRotation hM hu hu' hij (A i k) (A j k) U
  let cs := roundedGivensCoeffs M (A i k) (A j k)
  have H : eliminationBasis M i j k A U = machineColRotation M i j cs.1 cs.2 U := by
    ext r q : 1
    simp [eliminationBasis, machineColRotationOn, cs]
  exact H.symm ▸ all

end NLAlib.GivensQR
