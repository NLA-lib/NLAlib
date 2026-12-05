/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundoff
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Packed rectangular states in the rounded LAPACK LU loop

Each iteration exchanges whole rows and changes a multiplier column and a trailing
rectangle. The indices below are zero based. The matrix has its actual caller dimensions,
including empty shapes. Algorithms and array sections follow Reference LAPACK 3.12.1 DGETF2.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

/-- The active LAPACK rectangle, with rational values for finite data. -/
abbrev Rect (m n : Nat) := Matrix (Fin m) (Fin n) ℚ

variable {m n : Nat}

/-- Row index of a diagonal stage. -/
def stageRow (k : Fin (min m n)) : Fin m := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left ..)⟩

/-- Column index of a diagonal stage. -/
def stageCol (k : Fin (min m n)) : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_right ..)⟩

/-- The relative IDAMAX result, translated to an absolute LAPACK row index. -/
structure StagePivot (a : Rect m n) (k : Fin (min m n)) (p : Fin m) : Prop where
  /-- The returned index belongs to the column section. -/
  active : k.val ≤ p.val
  /-- A largest magnitude over the entire active column. -/
  maximal : ∀ i : Fin m, k.val ≤ i.val → |a i (stageCol k)| ≤ |a p (stageCol k)|
  /-- Equal magnitudes choose the earliest index. -/
  first : ∀ i : Fin m, k.val ≤ i.val → i < p → |a i (stageCol k)| < |a p (stageCol k)|

/-- If the selected pivot vanishes, all remaining column entries vanish and the
first-maximum rule chooses the current row. -/
theorem StagePivot.zero_column {a : Rect m n} {k : Fin (min m n)} {p : Fin m}
    (h : StagePivot a k p) (hz : a p (stageCol k) = 0) :
    p = stageRow k ∧ ∀ i : Fin m, k.val ≤ i.val → a i (stageCol k) = 0 := by
  have hc (i : Fin m) (hi : k.val ≤ i.val) : a i (stageCol k) = 0 := by
    simpa [hz] using h.maximal i hi
  refine ⟨?_, hc⟩
  by_contra hn
  have hlt : stageRow k < p := lt_of_le_of_ne h.active (Ne.symm hn)
  have hlt' := h.first (stageRow k) (by rfl) hlt
  rw [hz, abs_zero] at hlt'
  exact (not_lt_of_ge (abs_nonneg _)) hlt'

/-- Row exchange applied to all columns, including previously stored multipliers. -/
def swapRows (a : Rect m n) (k : Fin (min m n)) (p : Fin m) : Rect m n :=
  fun i j => a (Equiv.swap (stageRow k) p i) j

@[simp] theorem swapRows_self (a : Rect m n) (k : Fin (min m n)) :
    swapRows a k (stageRow k) = a := by ext i j; simp [swapRows]

/-- Scalar divisions already executed in the inner DO loop through iteration `t`. -/
def dividePrefix (op : RoundedOps) (a : Rect m n) (k : Fin (min m n)) (t : Nat) : Rect m n :=
  fun i j => if j = stageCol k ∧ k.val < i.val ∧ i.val ≤ k.val + t then
    op.divide (a i j) (a (stageRow k) (stageCol k)) else a i j

/-- The next assignment of the scalar division loop, after `t` completed divisions. -/
def divideEntry (op : RoundedOps) (a : Rect m n) (k : Fin (min m n)) (t : Nat) : Rect m n :=
  fun i j => if j = stageCol k ∧ i.val = k.val + t + 1 then
    op.divide (a i j) (a (stageRow k) (stageCol k)) else a i j

@[simp] theorem dividePrefix_zero (op : RoundedOps) (a : Rect m n) (k : Fin (min m n)) :
    dividePrefix op a k 0 = a := by
  ext i j
  simp [dividePrefix]

/-- The next scalar division extends exactly the prefix of initialized multipliers. -/
theorem dividePrefix_succ (op : RoundedOps) (a : Rect m n) (k : Fin (min m n)) (t : Nat) :
    divideEntry op (dividePrefix op a k t) k t = dividePrefix op a k (t + 1) := by
  ext i j
  simp only [divideEntry, dividePrefix, stageRow, lt_self_iff_false, false_and, and_false,
    ↓reduceIte]
  by_cases hj : j = stageCol k <;> simp only [hj, true_and, false_and, ↓reduceIte]
  all_goals split_ifs <;> first | rfl | omega

/-- Stored multipliers below the current pivot after full-column scaling or direct division. -/
def roundedColumn (op : RoundedOps) (sf : ℚ) (a : Rect m n) (k : Fin (min m n)) : Rect m n :=
  fun i j =>
    if j = stageCol k ∧ k.val < i.val ∧ a (stageRow k) (stageCol k) ≠ 0 then
      op.multiplier sf (a (stageRow k) (stageCol k)) (a i j) else a i j

/-- A zero pivot leaves the multiplier column untouched. -/
theorem roundedColumn_zero (op : RoundedOps) (sf : ℚ) (a : Rect m n) (k : Fin (min m n))
    (hz : a (stageRow k) (stageCol k) = 0) : roundedColumn op sf a k = a := by
  ext i j
  simp [roundedColumn, hz]

/-- The last row has no rows left to scale. -/
theorem roundedColumn_empty (op : RoundedOps) (sf : ℚ) (a : Rect m n) (k : Fin (min m n))
    (h : k.val + 1 = m) : roundedColumn op sf a k = a := by
  ext i j
  simp [roundedColumn, show ¬k.val < i.val by omega]

/-- The complete direct division loop supplies the rounded column on the small-pivot path. -/
theorem dividePrefix_full (op : RoundedOps) (sf : ℚ) (a : Rect m n) (k : Fin (min m n))
    (hn : a (stageRow k) (stageCol k) ≠ 0)
    (hs : |a (stageRow k) (stageCol k)| < sf) :
    dividePrefix op a k (m - 1 - k.val) = roundedColumn op sf a k := by
  ext i j
  have hi : i.val ≤ k.val + (m - 1 - k.val) := by omega
  simp [dividePrefix, roundedColumn, RoundedOps.multiplier, hn, not_le.mpr hs, hi]

/-- One DGER call updates precisely the trailing submatrix of the scaled matrix. -/
def roundedGer (op : RoundedOps) (a : Rect m n) (k : Fin (min m n)) : Rect m n :=
  fun i j => if k.val < i.val ∧ k.val < j.val then
    op.update (a i j) (a i (stageCol k)) (a (stageRow k) j) else a i j

/-- Empty trailing sections can skip DGER. -/
theorem roundedGer_empty (op : RoundedOps) (a : Rect m n) (k : Fin (min m n))
    (he : k.val + 1 = m ∨ k.val + 1 = n) : roundedGer op a k = a := by
  ext i j
  simp [roundedGer, show ¬(k.val < i.val ∧ k.val < j.val) by omega]

/-- The packed state after a pivot exchange, multiplier formation, and rank-one update. -/
def roundedStep (op : RoundedOps) (sf : ℚ) (a : Rect m n) (k : Fin (min m n)) (p : Fin m) :
    Rect m n := roundedGer op (roundedColumn op sf (swapRows a k p) k) k

end NLAlib.Fortran.Lu
