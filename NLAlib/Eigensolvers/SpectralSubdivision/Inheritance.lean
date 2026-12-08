/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.ChildFrames
public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduledParent

/-!
# Inheriting labeled spectra in the stored partition

A diagonal child uses its actual contiguous rows in the matrix returned by the
native similarity. A child with no rows contributes an empty eigenvalue listing.

## Main results

* `NLAlib.SpectralSubdivision.exists_labeled_children` extracts both new
  block spectra from one globally tracked iterate and localizes their root labels.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open scoped Matrix

/-- A diagonalization of an actual packed block, with distinct root labels and
the conditioning and matching bounds inherited from the whole iterate. -/
structure LabeledBlock {n : ℕ} (root : Fin (n + 1) → ℂ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (block : ℕ × ℕ) (s error : ℝ) where
  /-- Block eigenbasis. -/
  basis : Matrix (Fin block.2) (Fin block.2) ℂ
  /-- Its unshifted spectrum. -/
  values : Fin block.2 → ℂ
  /-- Distinct labels in the regularized root. -/
  label : Fin block.2 ↪ Fin (n + 1)
  /-- The eigenbasis is invertible. -/
  unit : IsUnit basis
  /-- Diagonalization of the actual contiguous rows. -/
  diag : subBlock T block * basis = basis * Matrix.diagonal values
  /-- Bound on the condition number. -/
  condition : pseudoConditionNumber basis ≤ 2 * s ^ 31
  /-- Eigenvalue perturbation allowance for the stored block. -/
  close : ∀ i, ‖values i - root (label i)‖ ≤ error

private theorem labeled_block_or_empty {n : ℕ} {root : Fin (n + 1) → ℂ}
    {X T V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s e : ℝ} (hs : 0 < s)
    (tracked : IsPerturbedUnitarySimilar X T e) (unit : IsUnit V)
    (diag : X * V = V * Matrix.diagonal root)
    (cond : pseudoConditionNumber V ≤ s ^ 31)
    (gaps : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖root i - root j‖)
    (small : e ≤ (1 / s ^ 101) / (16 * (n + 1) * s ^ 31)) {cs : List (ℕ × ℕ)}
    (part : IsRangePartition (n + 1) cs) (tri : T.BlockTriangular (rangeLabel cs))
    (a : ℕ × ℕ) (member : a.2 ≠ 0 → a ∈ cs) : Nonempty (LabeledBlock root T a s (s ^ 31 * e)) := by
  by_cases empty : a.2 = 0
  · let : IsEmpty (Fin a.2) := ⟨fun i => by have := i.isLt; omega⟩
    refine ⟨⟨1,fun i => isEmptyElim i,⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩,
      isUnit_one,Subsingleton.elim _ _,?_,fun i => isEmptyElim i⟩⟩
    have z : (1 : Matrix (Fin a.2) (Fin a.2) ℂ) = 0 := Subsingleton.elim _ _
    simp only [z,pseudoConditionNumber,specNorm_zero,zero_mul]; positivity
  · obtain ⟨W,d,l,U,D,κ,dist⟩ := exists_subBlock_eigenbasis_and_labels tracked unit diag cond
      (by positivity) gaps small part tri (member empty)
    exact ⟨⟨W,d,l,U,D,κ,dist⟩⟩

private theorem child_coordinates {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (a : ↥rs.toFinset) {r : ℕ} (hr : r ≤ a.val.2) :
    let row := fun i : Fin a.val.2 => partitionRows hp ⟨a,i⟩
    blockIndex n (a.val.1,r) = row ∘ Fin.castLE hr ∧
      blockIndex n (a.val.1 + r,a.val.2 - r) = row ∘ trailingRows hr := by
  intro row
  have fit := (hp.2.1 _ (List.mem_toFinset.mp a.property)).2
  constructor <;> funext i <;> apply Fin.ext
  · change min (a.val.1 + i.val) n = a.val.1 + i.val
    exact min_eq_left (by have := i.isLt; omega)
  · change min (a.val.1 + r + i.val) n = a.val.1 + (r + i.val)
    have := i.isLt
    rw [min_eq_left (by omega),Nat.add_assoc]

/-- For each parent, extract labeled diagonalizations of the two actual child blocks
from the global backward error. Both lists inherit the old ideal cell and the appropriate
side of this cut. Empty endpoint children are covered by the same statement. -/
theorem exists_labeled_children {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (rank : ↥rs.toFinset → ℕ) (hr : ∀ a, rank a ≤ a.val.2) (a : ↥rs.toFinset)
    {X S T V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {root : Fin (n + 1) → ℂ} {s ep e : ℝ}
    (hs : 256 ≤ s) (tracked : IsPerturbedUnitarySimilar X T e)
    (rootUnit : IsUnit V) (diag : X * V = V * Matrix.diagonal root)
    (cond : pseudoConditionNumber V ≤ s ^ 31)
    (gaps : ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖root i - root j‖)
    (small : e ≤ (1 / s ^ 101) / (16 * (n + 1) * s ^ 31))
    (epSmall : 16 * ep ≤ 1 / s ^ 105) (ecSmall : 16 * (s ^ 31 * e) ≤ 1 / s ^ 105)
    (parent : LabeledBlock root S a.val s ep) (z : ℂ) (hz : ‖z‖ = 1) (c c₀ : ℝ)
    (cell : Fin (n + 1) → Prop) (inside : ∀ i, cell (parent.label i))
    (center : |c - c₀| ≤ (1 / s ^ 105) / 4) (grid : ∀ i, 2 / s ^ 105 < |(z * root i).re - c₀|)
    (U : Matrix (Fin a.val.2) (Fin a.val.2) ℂ) (unit : HasOrthonormalCols U) :
    let r := rank a
    let cs := childRanges rs rank
    let row := fun i : Fin a.val.2 => partitionRows hp ⟨a,i⟩
    let P := parent.basis * Matrix.diagonal (fun i =>
      if (z * parent.values i).re < c then (1:ℂ) else 0) * parent.basis⁻¹
    let D := Uᴴ * subBlock S a.val * U
    T.BlockTriangular (rangeLabel cs) →
    specNorm (rangeProjector P - rangeProjector (U.submatrix id (Fin.castLE (hr a)))) ≤
      1 / s ^ 150 →
    specNorm (D.submatrix ((↑) : {i : Fin a.val.2 // r ≤ i.val} → Fin a.val.2)
      (Fin.castLE (hr a))) ≤ 4 / s ^ 150 →
    (∀ {k} (f : Fin k ↪ Fin a.val.2),
      (∀ i j, rangeLabel cs (row (f i)) = rangeLabel cs (row (f j))) →
      specNorm (T.submatrix (row ∘ f) (row ∘ f) - D.submatrix f f) ≤ 30 / s ^ 150) →
    ∃ (L : LabeledBlock root T (a.val.1,r) s (s ^ 31 * e))
      (R : LabeledBlock root T (a.val.1 + r,a.val.2 - r) s (s ^ 31 * e)),
      (∀ i, cell (L.label i) ∧ (z * root (L.label i)).re < c₀) ∧
      ∀ i, cell (R.label i) ∧ c₀ < (z * root (R.label i)).re := by
  intro r cs row P D tri angle cpl compress
  have part := (childRanges_partition hp rank hr).1
  have block b := labeled_block_or_empty (by linarith : 0 < s) tracked rootUnit diag cond gaps
    small part tri b
  obtain ⟨L⟩ := block (a.val.1,r) (fun h => (mem_childRanges rank _).mpr
    ⟨a,Or.inl ⟨Nat.pos_of_ne_zero h,rfl⟩⟩)
  obtain ⟨R⟩ := block (a.val.1 + r,a.val.2 - r) (fun h => (mem_childRanges rank _).mpr
    ⟨a,Or.inr ⟨by dsimp only at h; omega,rfl⟩⟩)
  have idx := child_coordinates hp a (hr a)
  have same := same_child_labels hp rank hr a
  let left : Fin r ↪ Fin a.val.2 := ⟨Fin.castLE (hr a),Fin.castLE_injective _⟩
  let right := trailingRows (hr a)
  change blockIndex n (a.val.1,r) = row ∘ left ∧
    blockIndex n (a.val.1 + r,a.val.2 - r) = row ∘ right at idx
  have Lerr := compress left (fun i j => (same.1 i).trans (same.1 j).symm)
  have Rerr := compress right (fun i j => (same.2 i).trans (same.2 j).symm)
  refine ⟨L,R,labels_of_stored_children (hr a) U _ _ unit parent.unit _ parent.diag z hz c c₀
    _ _ _ _ _ _ L.unit L.diag R.unit R.diag hs parent.condition root parent.label L.label R.label
    cell inside gaps parent.close L.close R.close epSmall ecSmall center grid angle cpl ?_ ?_⟩
  · change specNorm (T.submatrix (blockIndex n (a.val.1,r)) _ - D.submatrix left left) ≤ _
    rw [idx.1]; exact Lerr
  · change specNorm (T.submatrix (blockIndex n (a.val.1 + r,a.val.2 - r)) _ -
      D.submatrix right right) ≤ _
    rw [idx.2]; exact Rerr

end NLAlib.SpectralSubdivision
