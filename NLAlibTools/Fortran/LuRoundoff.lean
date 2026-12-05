/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rounding in the two multiplier paths of DGETF2

Finite stored numbers are rational. The same division operation evaluates both the reciprocal
argument to DSCAL and each explicit scalar quotient in the small-pivot branch. An update backend
may fuse a multiply-subtract or round its product and subtraction separately. The input-specific
hypotheses below concern the actual operations reached on a path.

## Main results

* `RoundedOps.abs_multiplier_residual_le` distinguishes one and two rounding errors.
* `RoundedOps.updateRange_of_separate` and `RoundedOps.updateRange_of_fused` establish one
  componentwise DGER contract for the two implementations.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

/-- Rounded scalar operations used by the division loop, DSCAL and DGER. -/
structure RoundedOps where
  /-- Rounded quotient, including the scalar argument to DSCAL. -/
  divide : ℚ → ℚ → ℚ
  /-- Multiply the coefficient by an entry, rounding as in DSCAL. -/
  scale : ℚ → ℚ → ℚ
  /-- DGER entry with coefficient minus one, on (old output, column, row). -/
  update : ℚ → ℚ → ℚ → ℚ

/-- The forward form of a relative error bound for one finite represented result. -/
def RoundWithin (u exactValue stored : ℚ) : Prop := |stored - exactValue| ≤ u * |exactValue|

namespace RoundedOps

/-- The multiplier chosen after the row swap, for a nonzero pivot. -/
def multiplier (o : RoundedOps) (sf p c : ℚ) : ℚ :=
  if sf ≤ |p| then o.scale (o.divide 1 p) c else o.divide c p

/-- The path's executed operations satisfy the standard model at their actual operands.
The first argument to the scale is the common rounded reciprocal of the pivot. -/
def MultiplierRange (o : RoundedOps) (u sf p c : ℚ) : Prop :=
  if sf ≤ |p| then
    RoundWithin u (1 / p) (o.divide 1 p) ∧
    RoundWithin u (o.divide 1 p * c) (o.scale (o.divide 1 p) c)
  else RoundWithin u (c / p) (o.divide c p)

/-- A portable componentwise memory-result contract for a single DGER entry. -/
def UpdateRange (o : RoundedOps) (u b l r : ℚ) : Prop :=
  |o.update b l r - (b - l * r)| ≤ u * |b| + (2 * u + u ^ 2) * |l * r|

private theorem abs_rounded_le {u x y : ℚ} (h : RoundWithin u x y) :
    |y| ≤ (1 + u) * |x| := by
  calc |y| = |(y - x) + x| := by ring_nf
       _ ≤ |y - x| + |x| := abs_add_le _ _
       _ ≤ (1 + u) * |x| := by unfold RoundWithin at h; linarith

private theorem quotient_residual {u p c d : ℚ} (hp : p ≠ 0) (hd : RoundWithin u (c / p) d) :
    |p * d - c| ≤ u * |c| := by
  have he : p * (c / p) = c := by field_simp
  have hh : |p| * |c / p| = |c| := by rw [← abs_mul, he]
  calc |p * d - c| = |p * (d - c / p)| := by congr 1; rw [mul_sub, he]
       _ ≤ |p| * (u * |c / p|)  := by
         rw [abs_mul]
         exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
       _ = u * |c| := by rw [mul_left_comm, hh]

/-- For a nonzero pivot, direct division incurs one relative error; the shared rounded
reciprocal and DSCAL product accumulate at most two errors and their cross term. -/
theorem abs_multiplier_residual_le (o : RoundedOps) {u sf p c : ℚ} (hu : 0 ≤ u) (hp : p ≠ 0)
    (h : o.MultiplierRange u sf p c) :
    |p * o.multiplier sf p c - c| ≤ (if sf ≤ |p| then 2 * u + u ^ 2 else u) * |c| := by
  by_cases hs : sf ≤ |p|
  · simp only [MultiplierRange, hs, if_true] at h
    simp only [multiplier, hs, if_true]
    let q := o.divide 1 p
    have one_abs : |(1 : ℚ)| = 1 := abs_of_nonneg (by decide)
    have hq : |p * q - 1| ≤ u := by
      simpa [q, one_abs] using quotient_residual hp h.1
    have hqn : |p * q| ≤ 1 + u := by
      have hrel : RoundWithin u 1 (p * q) := by simpa [RoundWithin, one_abs] using hq
      simpa [one_abs] using abs_rounded_le hrel
    calc |p * o.scale q c - c| = |p * (o.scale q c - q * c) + (p * q - 1) * c| := by
           congr 1; ring
         _ ≤ |p * (o.scale q c - q * c)| + |(p * q - 1) * c| := abs_add_le _ _
         _ ≤ |p| * (u * |q * c|) + u * |c| := by
           rw [abs_mul, abs_mul (p * q - 1)]
           exact add_le_add (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
             (mul_le_mul_of_nonneg_right hq (abs_nonneg _))
         _ = u * |p * q| * |c| + u * |c| := by simp only [abs_mul]; ring
         _ ≤ u * (1 + u) * |c| + u * |c| := by
           exact add_le_add_left (mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_left hqn hu) (abs_nonneg _)) _
         _ = (2 * u + u ^ 2) * |c| := by ring
  · simp only [MultiplierRange, hs, if_false] at h
    simpa [multiplier, hs] using quotient_residual hp h

/-- A fused update rounds the exact multiply-subtract once. -/
theorem updateRange_of_fused (o : RoundedOps) {u b l r : ℚ} (hu : 0 ≤ u)
    (h : RoundWithin u (b - l * r) (o.update b l r)) : o.UpdateRange u b l r := by
  unfold UpdateRange
  calc |o.update b l r - (b - l * r)| ≤ u * |b - l * r| := h
       _ ≤ u * (|b| + |l * r|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hu
       _ ≤ u * |b| + (2 * u + u ^ 2) * |l * r| := by
         have h' : u ≤ 2 * u + u ^ 2 := by nlinarith [sq_nonneg u]
         nlinarith [mul_le_mul_of_nonneg_right h' (abs_nonneg (l * r))]

/-- A separately rounded product and subtraction satisfy the same componentwise update
bound. In the reference DGER order, sign reversal by the coefficient minus one is exact. -/
theorem updateRange_of_separate (o : RoundedOps) {u b l r z : ℚ} (hu : 0 ≤ u)
    (hm : RoundWithin u (l * r) z) (hs : RoundWithin u (b - z) (o.update b l r)) :
    o.UpdateRange u b l r := by
  unfold UpdateRange
  calc |o.update b l r - (b - l * r)| = |(o.update b l r - (b - z)) - (z - l * r)| := by
         congr 1; ring
       _ ≤ |o.update b l r - (b - z)| + |z - l * r| := abs_sub _ _
       _ ≤ u * |b - z| + u * |l * r| := add_le_add hs hm
       _ ≤ u * (|b| + |z|) + u * |l * r| := by
         exact add_le_add_left (mul_le_mul_of_nonneg_left (abs_sub _ _) hu) _
       _ ≤ u * (|b| + (1 + u) * |l * r|) + u * |l * r| := by
         exact add_le_add_left (mul_le_mul_of_nonneg_left
           (add_le_add_right (abs_rounded_le hm) _) hu) _
       _ = u * |b| + (2 * u + u ^ 2) * |l * r| := by ring

end RoundedOps

end NLAlib.Fortran.Lu
