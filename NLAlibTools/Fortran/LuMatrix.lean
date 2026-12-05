/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring

/-!
# Exact rectangular first-step operations for DGETF2

A matrix with `m+1` rows and `n+1` columns has a first column even when one
of its trailing dimensions is zero. The transformations specify individual
BLAS effects in row and column coordinates. A column's entries below its
pivot hold the multipliers in LAPACK's packed representation.

## Main results

* `FirstMaximum.zero_column` treats an exactly zero selected pivot.
* `divideRow_prefix` advances the small-pivot scalar division loop.
* `ger_packed` identifies the final rank-one update with the packed Schur step.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

/-- Exact finite data of a nonempty rectangular input, indexed from zero. -/
abbrev Panel (m n : Nat) := Matrix (Fin (m + 1)) (Fin (n + 1)) ℚ

/-- IDAMAX selects the earliest maximizer of the absolute first-column entries.
This is the finite rational specialization of the partial-pivot selector contract. -/
structure FirstMaximum {m n : Nat} (a : Panel m n) (p : Fin (m + 1)) : Prop where
  /-- All magnitudes in this column are at most the selected one. -/
  maximal : ∀ i, |a i 0| ≤ |a p 0|
  /-- Earlier indices have strictly smaller magnitude. -/
  first : ∀ i, i < p → |a i 0| < |a p 0|

variable {m n : Nat}

/-- A maximum with value zero forces the entire column to vanish and ties select row zero. -/
theorem FirstMaximum.zero_column {a : Panel m n} {p : Fin (m + 1)} (h : FirstMaximum a p)
    (hz : a p 0 = 0) : p = 0 ∧ ∀ i, a i 0 = 0 := by
  have hc (i : Fin (m + 1)) : a i 0 = 0 := by
    have := h.maximal i
    simpa [hz] using this
  refine ⟨?_, hc⟩
  by_contra hp
  have hpos : (0 : Fin (m + 1)) < p := Fin.pos_iff_ne_zero.mpr hp
  have hs := h.first 0 hpos
  simp [hc] at hs

/-- Swap the complete pivot rows, as a strided DSWAP through all active columns. -/
def swap (a : Panel m n) (p : Fin (m + 1)) : Panel m n := fun i j =>
  a (Equiv.swap 0 p i) j

/-- Scale all entries below the pivot in column zero, leaving all other entries alone. -/
def scal (a : Panel m n) (α : ℚ) : Panel m n := fun i j =>
  if j = 0 ∧ i ≠ 0 then α * a i j else a i j

/-- Divide exactly the first `t` entries below the pivot, as in the source scalar loop. -/
def columnPrefix (a : Panel m n) (t : Nat) : Panel m n := fun i j =>
  if j = 0 ∧ 0 < i.val ∧ i.val ≤ t then a i j / a 0 0 else a i j

/-- One assignment to the row at zero-based index `r` in the first column. -/
def divideRow (a : Panel m n) (r : Nat) : Panel m n := fun i j =>
  if i.val = r ∧ j = 0 then a i j / a 0 0 else a i j

/-- The rank-one DGER on the trailing block, using its supplied scalar coefficient. -/
def ger (a : Panel m n) (α : ℚ) : Panel m n := fun i j =>
  if i ≠ 0 ∧ j ≠ 0 then a i j + α * a i 0 * a 0 j else a i j

/-- Mathematically specified packed first LU step of a previously row-swapped matrix.
The scalar pivot, the top row, the multiplier column and the Schur block are explicit. -/
def packed (a : Panel m n) : Panel m n := fun i j =>
  if i = 0 then a i j else if j = 0 then a i 0 / a 0 0
  else a i j - (a i 0 / a 0 0) * a 0 j

@[simp] theorem prefix_zero (a : Panel m n) : columnPrefix a 0 = a := by
  ext i j
  simp [columnPrefix]
  grind

/-- A single in-place division extends precisely the columnPrefix of already scaled entries. -/
theorem divideRow_prefix (a : Panel m n) (t : Nat) :
    divideRow (columnPrefix a t) (t + 1) = columnPrefix a (t + 1) := by
  ext i j
  by_cases hj : j = 0
  · subst j
    simp only [divideRow, columnPrefix, true_and, and_true, Fin.val_zero, lt_self_iff_false,
      false_and, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · simp [divideRow, columnPrefix, hj]

/-- Exact DSCAL by the reciprocal and element-by-element division give the same column. -/
theorem scal_reciprocal (a : Panel m n) : scal a (1 / a 0 0) = columnPrefix a m := by
  ext i j
  have hm : i.val ≤ m := by omega
  have hp : 0 < i.val ↔ i ≠ 0 := Fin.pos_iff_ne_zero
  by_cases hj : j = 0 <;> by_cases hi : i = 0 <;>
    simp_all [scal, columnPrefix, div_eq_mul_inv, mul_comm]

/-- Applying the trailing rank-one update to the multipliers realizes the packed Schur step. -/
theorem ger_packed (a : Panel m n) : ger (columnPrefix a m) (-1) = packed a := by
  ext i j
  have hm : i.val ≤ m := by omega
  have hp : 0 < i.val ↔ i ≠ 0 := Fin.pos_iff_ne_zero
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp_all [ger, columnPrefix, packed, sub_eq_add_neg]

/-- If a trailing dimension is empty then the source can omit DGER. -/
theorem ger_empty (a : Panel m n) (h : m = 0 ∨ n = 0) (α : ℚ) : ger a α = a := by
  ext i j
  have hz : i = 0 ∨ j = 0 := by
    rcases h with hm | hn
    · left; apply Fin.ext; simp; omega
    · right; apply Fin.ext; simp; omega
  rcases hz with hi | hj <;> simp [ger, *]

/-- A zero first column makes the trailing rank-one update the identity. -/
theorem ger_zero_column (a : Panel m n) (h : ∀ i, a i 0 = 0) (α : ℚ) : ger a α = a := by
  ext i j
  simp [ger, h]

end NLAlib.Fortran.Lu
