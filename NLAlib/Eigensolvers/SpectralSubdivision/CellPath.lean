/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Inheritance
public import NLAlib.Eigensolvers.SpectralSubdivision.NumericalLevel

/-!
# Dyadic paths of occupied native blocks

A path describes each axis by the choices made so far. The same choices determine the
ideal rectangle and the center words written by a native split. At the depth cap, each
rectangle contains at most one labeled eigenvalue.

## Main results

* `NLAlib.SpectralSubdivision.CellPath.words_half` identifies the two native center updates.
* `NLAlib.SpectralSubdivision.CellPath.contains_half` assigns inherited roots to the child.
* `NLAlib.SpectralSubdivision.CellPath.terminal` bounds the order of a labeled terminal cell.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops

/-- Actual radius word after `j` cuts on one axis. -/
def radiusWord {K : Type} (M : Machine K) : ℕ → K
  | 0 => M.lit 4
  | j + 1 => M.mul (radiusWord M j) (M.lit (1 / 2))

/-- Actual center word obtained by following the first several choices on one axis. -/
def centerWord {K : Type} (M : Machine K) (offset : K) (left : ℕ → Bool) : ℕ → K
  | 0 => offset
  | j + 1 => if left j then M.sub (centerWord M offset left j) (radiusWord M (j+1))
             else M.add (centerWord M offset left j) (radiusWord M (j+1))

/-- The depths and left/right choices on the two coordinates of an occupied rectangle. -/
structure CellPath where
  /-- Number of cuts on each coordinate. -/
  depth : Fin 2 → ℕ
  /-- Direction at each preceding cut of that coordinate. -/
  left : Fin 2 → ℕ → Bool

/-- Initial cell, before either coordinate has been cut. -/
def CellPath.root : CellPath := ⟨fun _ => 0,fun _ _ => false⟩

/-- Select the next half on the active coordinate. -/
def CellPath.half (P : CellPath) (axis : Fin 2) (negative : Bool) : CellPath :=
  ⟨Function.update P.depth axis (P.depth axis + 1),
    Function.update P.left axis (Function.update (P.left axis) (P.depth axis) negative)⟩

/-- Stored center after the rounded translations along the path. -/
def CellPath.words {K : Type} (P : CellPath) (M : Machine K) (offset : Fin 2 → K) (z : Fin 2) : K :=
  centerWord M (offset z) (P.left z) (P.depth z)

/-- Exact center against which membership and grid separation are tested. -/
noncomputable def CellPath.center (P : CellPath) (offset : Fin 2 → ℝ) (z : Fin 2) : ℝ :=
  axisCenter (offset z) (P.left z) (P.depth z)

private theorem word_congr {K : Type} (M : Machine K) (v : K) (a b : ℕ → Bool) (d : ℕ)
    (eq : ∀ i < d, a i = b i) : centerWord M v a d = centerWord M v b d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [centerWord,eq d (by omega),ih (fun i hi => eq i (by omega))]

private theorem center_congr (v : ℝ) (a b : ℕ → Bool) (d : ℕ) (eq : ∀ i < d, a i = b i) :
    axisCenter v a d = axisCenter v b d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [axisCenter,eq d (by omega),ih (fun i hi => eq i (by omega))]

/-- The computed child records store exactly the centers described by their two paths. -/
theorem CellPath.words_half {K : Type} (P : CellPath) (M : Machine K) (v : Fin 2 → K)
    (axis : Fin 2) (k r : ℕ) (B : Matrix (Fin k) (Fin k) (K × K)) (neg : Bool) :
    let d := ParentResult.split M (P.words M v) axis (radiusWord M (P.depth axis + 1)) r B
    (P.half axis neg).words M v = if neg then d.left else d.right := by
  intro d
  funext z
  by_cases e : z = axis
  · subst z
    have eq := word_congr M (v axis) (Function.update (P.left axis) (P.depth axis) neg)
      (P.left axis) (P.depth axis) (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _)
    cases neg <;> simp [d,half,words,centerWord,ParentResult.split,eq]
  · cases neg <;> simp [d,half,words,ParentResult.split,e]

/-- The ideal cut uses the unrounded half radius, shrinking precisely the selected interval. -/
theorem CellPath.center_half (P : CellPath) (off : Fin 2 → ℝ) (axis : Fin 2) (neg : Bool)
    (z : Fin 2) : (P.half axis neg).center off z = P.center off z +
      (if z = axis then (if neg then -axisRadius (P.depth z + 1) else axisRadius (P.depth z + 1))
       else 0) := by
  by_cases e : z = axis
  · subst z
    have eq := center_congr (off axis) (Function.update (P.left axis) (P.depth axis) neg)
      (P.left axis) (P.depth axis) (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _)
    simp [half,center,axisCenter,eq]
  · simp [half,center,e]

/-- Rectangle membership in the original root coordinates. -/
def CellPath.Contains (P : CellPath) (off : Fin 2 → ℝ) (x : ℂ) : Prop :=
  ∀ z, |(axisMultiplier z * x).re - P.center off z| ≤ axisRadius (P.depth z)

/-- A root already in the parent belongs to the child on its side of the ideal line. -/
theorem CellPath.contains_half {P : CellPath} {off : Fin 2 → ℝ} {x : ℂ} (hx : P.Contains off x)
    (axis : Fin 2) (neg : Bool) (side : if neg then
      (axisMultiplier axis * x).re ≤ P.center off axis
      else P.center off axis ≤ (axisMultiplier axis * x).re) :
    (P.half axis neg).Contains off x := by
  intro z
  rw [center_half]
  by_cases e : z = axis
  · subst z
    simpa only [half,Function.update_self,if_true] using mem_child_axis_interval
      (P.depth axis) neg (hx axis) side
  · simpa [half,e] using hx z

/-- A normalized, perturbed root spectrum fits inside the initial radius-four square. -/
theorem CellPath.contains_root {off : Fin 2 → ℝ} (hoff : ∀ z, |off z| ≤ 1)
    {x : ℂ} (small : ‖x‖ ≤ 2) : CellPath.root.Contains off x := by
  intro z
  have re := Complex.abs_re_le_norm (axisMultiplier z * x)
  rw [norm_mul,axis_norm,one_mul] at re
  have h := abs_sub ((axisMultiplier z * x).re) (off z)
  change |(axisMultiplier z * x).re - off z| ≤ 4 / 2 ^ (0:ℕ)
  rw [pow_zero,div_one]
  linarith [hoff z]

/-- The chosen ideal line and its actual stored word obey the scheduled separation and
magnitude bounds at any occupied cut of either orientation. -/
theorem CellPath.scheduled_cut {K : Type} {M : Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : StdModel u dec M) (hu : 0 ≤ u) (hh : dec (M.lit (1 / 2)) = 1 / 2)
    (P : CellPath) (ax : Fin 2) {b : ℕ} {s : ℝ} (hs : 256 ≤ s) (scale : s = 2 ^ b)
    (prec : u ≤ 1 / s ^ 2500) (cut : P.depth ax < 102 * b) (cap : (P.depth ax : ℝ) ≤ s ^ 2)
    (off : Fin 2 → ℝ) (v : Fin 2 → K) (hoff : |off ax| ≤ 1)
    (hinit : |dec (v ax) - off ax| ≤ 3 * u)
    {n : ℕ} (roots : Fin n → ℂ)
    (grid : ∀ i (k : ℤ), 2 / s ^ 105 < |(axisMultiplier ax * roots i).re -
      (off ax + k * (8 / s ^ 102))|) :
    |dec (P.words M v ax)| ≤ 6 ∧ |dec (P.words M v ax) - P.center off ax| ≤ (1 / s ^ 105) / 4 ∧
      ∀ i, 2 / s ^ 105 < |(axisMultiplier ax * roots i).re - P.center off ax| := by
  have err := scheduled_center_error_le hm hu hh hs prec cap (radiusWord M)
    (centerWord M (v ax) (P.left ax)) (P.left ax) hoff rfl hinit (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨k,line⟩ := axisCenter_on_grid cut (off ax) (P.left ax)
  rw [show (2 : ℝ) ^ (102 * b) = s ^ 102 by rw [scale,← pow_mul,Nat.mul_comm]] at line
  exact ⟨err.1,err.2,fun i => by simpa only [center,line] using grid i k⟩

/-- Number of cuts on each coordinate before the native round of zero-based index `j`. -/
def axisDepth (j : ℕ) (ax : Fin 2) : ℕ := if ax = 0 then (j+1)/2 else j/2

/-- The axis selection in the program advances precisely the required coordinate. -/
theorem axisDepth_succ (j : ℕ) (axis : Fin 2) (native : axis.val = j - 2 * (j / 2)) :
    axisDepth (j+1) = Function.update (axisDepth j) axis (axisDepth j axis + 1) := by
  funext z
  fin_cases axis <;> fin_cases z <;> simp [axisDepth] at native ⊢ <;> omega

/-- At the depth cap, a rectangle with distinct labels has order at most one. -/
theorem CellPath.terminal (P : CellPath) {b m n : ℕ} {s : ℝ} (hs : 256 ≤ s)
    (scale : s = 2 ^ b) (depth : ∀ z, P.depth z = 102 * b) (off : Fin 2 → ℝ)
    (roots : Fin n → ℂ) (label : Fin m ↪ Fin n)
    (gaps : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖roots i - roots j‖)
    (inside : ∀ i, P.Contains off (roots (label i))) : m ≤ 1 := by
  have radius (z) : axisRadius (P.depth z) = 4 / s ^ 102 := by
    rw [depth,axisRadius,scale,← pow_mul,Nat.mul_comm]
  apply order_le_one_of_scheduled_cell hs roots label (P.center off 0) (P.center off 1) gaps
  · intro i
    simpa [radius,axisMultiplier] using inside i 0
  · intro i
    simpa [radius,axisMultiplier,Complex.mul_re] using inside i 1

end NLAlib.SpectralSubdivision
