/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.LU.Routine
public import NLAlib.Matrix.Factorizations.LUGeneral

/-!
# The LU factorization with zero pivots whose active column vanishes

`NLAlib.LU.factorSpec` requires every canonical pivot to be nonzero, so its routine certificate
`NLAlib.LU.factor_meets` does not apply to a singular matrix, although the program is zero-safe
and `NLAlib.isLU_luLower_luUpper_of_forall_eq_zero` factors every matrix whose zero pivots have
zeros below them. This file states that weaker domain as the named predicate
`NLAlib.IsZeroPivotCompatible`, gives it the same postcondition as `factorSpec`
(`NLAlib.LU.factorSpecZeroPivot`), and proves the routine certificate for it
(`NLAlib.LU.factor_meets_zeroPivot`). The old declarations are unchanged: the old domain is
contained in the new one (`NLAlib.LU.factorSpec_pre_zeroPivot`), and the postcondition is the
same term, so the old certificate is the restriction of the new one.

The singular all-ones matrix of order two is the worked case
(`NLAlib.LU.isZeroPivotCompatible_onesTwo`, `NLAlib.LU.isLU_onesTwo`): its second canonical pivot
is zero, so the old domain rejects it, and its canonical factors are `!![1,0;1,1]` and
`!![1,1;0,0]`.

## Main definitions

* `NLAlib.IsZeroPivotCompatible`: every canonical zero pivot has zeros below it.
* `NLAlib.LU.factorSpecZeroPivot`: `NLAlib.LU.factorSpec` with that domain.

## Main results

* `NLAlib.LU.factor_meets_zeroPivot`: the fixed routine meets the wider specification.
* `NLAlib.IsZeroPivotCompatible.isLU`: such a matrix is factored by its canonical factors.
* `NLAlib.LU.factorSpec_pre_zeroPivot`: the old domain is contained in the new one.
-/

@[expose] public section

namespace NLAlib

section

variable {K : Type*} [Field K] {N : ℕ}

/-- The zero pivots of elimination have zeros below them. For every index `j < i`, if the
`j`-th canonical pivot of `A` vanishes then the entry below it in column `j` vanishes too. This
is sufficient for `NLAlib.eq_luLower_mul_luUpper` to reconstruct the input from its canonical
factors, including when the input is singular. -/
def IsZeroPivotCompatible (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ j i : Fin N, j < i → gaussState A j j j = 0 → gaussState A j i j = 0

namespace IsZeroPivotCompatible

/-- A matrix whose zero pivots have zeros below them is factored by its canonical factors:
`A = luLower A * luUpper A`, with no nonzero-pivot assumption. This is
`NLAlib.isLU_luLower_luUpper_of_forall_eq_zero` read through the predicate. -/
theorem isLU {A : Matrix (Fin N) (Fin N) K} (h : IsZeroPivotCompatible A) :
    IsLU A (luLower A) (luUpper A) :=
  isLU_luLower_luUpper_of_forall_eq_zero h

/-- A matrix with no zero canonical pivot is zero-pivot compatible: the domain of
`NLAlib.LU.factorSpec` is contained in the domain of `NLAlib.LU.factorSpecZeroPivot`. -/
theorem of_forall_ne_zero {A : Matrix (Fin N) (Fin N) K}
    (h : ∀ i : Fin N, gaussState A i i i ≠ 0) : IsZeroPivotCompatible A :=
  fun _ _ _ hzero => absurd hzero (h _)

end IsZeroPivotCompatible

end

namespace LU

open Ops

variable {K Op Tst : Type} [Inhabited K] [Has ScalarOp Op] [Has CmpTst Tst]

/-- The canonical factors on the zero-compatible domain. The postcondition is the term of
`NLAlib.LU.factorSpec` itself; only the precondition changes, to
`NLAlib.IsZeroPivotCompatible` of the decoded input, under the same shape guard on the
dimensions and the block read. [GolubVanLoan2013, §3.2]. -/
def factorSpecZeroPivot (dec : K → ℝ) : Routine.Spec K :=
  { factorSpec dec with
    pre := fun d _ X => match d, X with
      | [n], [as] => IsZeroPivotCompatible (decodeMatrix dec n n as)
      | _, _ => False }

/-- A nonzero-pivot input satisfies the
zero-compatible precondition of `NLAlib.LU.factorSpecZeroPivot`, whose postcondition is that of
`NLAlib.LU.factorSpec`. So `NLAlib.LU.factor_meets` is the restriction of
`NLAlib.LU.factor_meets_zeroPivot` to the smaller domain. -/
theorem factorSpec_pre_zeroPivot {dec : K → ℝ} {n : ℕ} {as : List K} {τ : Tape K}
    (h : (factorSpec dec).pre [n] τ [as]) : (factorSpecZeroPivot dec).pre [n] τ [as] := by
  simpa only [factorSpec, factorSpecZeroPivot] using
    IsZeroPivotCompatible.of_forall_ne_zero (A := decodeMatrix dec n n as) h

/-- The routine returns canonical factors throughout the zero-compatible domain.
`NLAlib.IsZeroPivotCompatible.isLU` supplies reconstruction from the input condition. -/
theorem factor_meets_zeroPivot {M : Machine K} {I : Interp Op Tst K} {dec : K → ℝ}
    (hI : IsScalar M I) (hcmp : IsCmp dec I) (hM : ExactModel dec M) :
    (factor (Op := Op) (Tst := Tst)).Meets I (factorSpecZeroPivot dec) :=
  factor_meets_of_pre hI hcmp hM fun n as =>
    IsZeroPivotCompatible (decodeMatrix dec n n as)

/-! ### The singular all-ones matrix of order two -/

/-- The all-ones matrix of order two, `!![1,1;1,1]`: rank one, so its second canonical pivot
vanishes. -/
def onesTwo : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- The second canonical pivot of the all-ones matrix is zero, so the domain of
`NLAlib.LU.factorSpec` does not admit it. -/
theorem gaussState_onesTwo : gaussState onesTwo 1 1 1 = 0 := by
  rw [gaussState_succ onesTwo (by norm_num : 0 < 2), gaussState_zero, eliminationStep_apply]
  norm_num [onesTwo]

/-- The all-ones matrix satisfies the zero-compatible domain: its only zero pivot is the last
one, whose active column has no entry below it. -/
theorem isZeroPivotCompatible_onesTwo : IsZeroPivotCompatible onesTwo := by
  intro j i hji hzero
  fin_cases j <;> fin_cases i <;>
    first
      | exact absurd hji (by decide)
      | simp [gaussState_zero, onesTwo] at hzero

/-- The old domain rejects the all-ones matrix: its pivots are not all nonzero. -/
theorem not_forall_gaussState_onesTwo_ne_zero :
    ¬ ∀ i : Fin 2, gaussState onesTwo i i i ≠ 0 := by
  intro h
  exact h 1 (by simpa using gaussState_onesTwo)

/-- The canonical lower factor of the all-ones matrix. -/
theorem luLower_onesTwo : luLower onesTwo = !![1, 0; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [luLower, onesTwo, gaussState_zero]

/-- The canonical upper factor of the all-ones matrix. -/
theorem luUpper_onesTwo : luUpper onesTwo = !![1, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [luUpper, gaussState_zero, gaussState_onesTwo] <;> norm_num [onesTwo]

/-- The singular all-ones matrix is factored by its canonical factors, `!![1,0;1,1]` and
`!![1,1;0,0]`, through the zero-compatible domain. -/
theorem isLU_onesTwo : IsLU onesTwo (luLower onesTwo) (luUpper onesTwo) :=
  isZeroPivotCompatible_onesTwo.isLU

/-- The factorization checked as a product: the canonical factors of the all-ones matrix
multiply back to it. -/
theorem onesTwo_eq_mul : onesTwo = luLower onesTwo * luUpper onesTwo :=
  isLU_onesTwo.eq_mul

section OnesTwo

/-- The packed block of the all-ones matrix satisfies the zero-compatible precondition at order
two, so the routine certificate `NLAlib.LU.factor_meets_zeroPivot` applies to it. -/
theorem factorSpecZeroPivot_pre_onesTwo (τ : Tape ℝ) :
    (factorSpecZeroPivot (K := ℝ) id).pre [2] τ
      [(EntryCodec.scalar ℝ).packFinMatrix onesTwo] := by
  change IsZeroPivotCompatible (decodeMatrix id 2 2 ((EntryCodec.scalar ℝ).packFinMatrix onesTwo))
  simp only [decodeMatrix, EntryCodec.matrix_packFinMatrix, Matrix.map_id]
  exact isZeroPivotCompatible_onesTwo

/-- The all-ones matrix is outside the old precondition at order two. -/
theorem not_factorSpec_pre_onesTwo (τ : Tape ℝ) :
    ¬ (factorSpec (K := ℝ) id).pre [2] τ
      [(EntryCodec.scalar ℝ).packFinMatrix onesTwo] := by
  intro h
  refine not_forall_gaussState_onesTwo_ne_zero fun i => ?_
  have hp := h i
  simp only [decodeMatrix, EntryCodec.matrix_packFinMatrix, Matrix.map_id] at hp
  exact hp

/-- The zero-compatible postcondition holds at the singular all-ones matrix: the pair of
packed canonical factors satisfies it at order two. So the wider specification is not vacuous on a
singular input; `NLAlib.LU.factor_meets_zeroPivot` derives exactly this from the run of the
routine. [GolubVanLoan2013, §3.2]. -/
theorem factorSpecZeroPivot_post_onesTwo (τ : Tape ℝ) :
    (factorSpecZeroPivot (K := ℝ) id).post [2] τ
      [(EntryCodec.scalar ℝ).packFinMatrix onesTwo]
      [(EntryCodec.scalar ℝ).packFinMatrix (luLower onesTwo),
        (EntryCodec.scalar ℝ).packFinMatrix (luUpper onesTwo)] := by
  constructor <;>
    · simp only [decodeMatrix, EntryCodec.matrix_packFinMatrix, Matrix.map_id]

end OnesTwo

end LU

end NLAlib
