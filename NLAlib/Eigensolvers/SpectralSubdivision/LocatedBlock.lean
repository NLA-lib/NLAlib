/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.CellPath

/-!
# Spectral witnesses attached to occupied cells

Every nonscalar block carries a diagonalization of its actual rows, the dyadic path of the
centers in memory, and a root label for each eigenvalue. These determine the projector used
by the probability and backward-error estimates at the next native cut.

## Main results

* `NLAlib.SpectralSubdivision.LocatedBlock.cut` supplies the next scan with its shifted
  diagonalization and margin from the stored cell.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- Witnesses needed by a nonscalar parent at depth `j`. Once it becomes scalar,
the native routine skips its cut and needs no further geometric witness. -/
structure LocatedBlock {K : Type} (M : Machine K) {n : ℕ} (root : Fin (n + 1) → ℂ)
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a : ℕ × ℕ) (s e : ℝ) (j : ℕ)
    (off : Fin 2 → ℝ) (seed words : Fin 2 → K) extends LabeledBlock root S a s e where
  /-- The dyadic choices of this occupied block. -/
  path : CellPath
  /-- Both coordinate depths agree with the alternating schedule. -/
  depths : path.depth = axisDepth j
  /-- Actual words in the center buffer of this block. -/
  stored : words = path.words M seed
  /-- Every labeled root lies in the same ideal rectangle. -/
  inside : ∀ i, path.Contains off (root (label i))

private theorem parent_coordinates {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (a : ↥rs.toFinset) : blockIndex n a.val = fun i => partitionRows hp ⟨a,i⟩ := by
  funext i
  apply Fin.ext
  have fit := (hp.2.1 _ (List.mem_toFinset.mp a.property)).2
  exact min_eq_left (by have := i.isLt; omega)

/-- Actual unrotated principal block equals the compression on these partition rows. -/
theorem subBlock_partitionRows {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (a : ↥rs.toFinset) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    subBlock S a.val = S.submatrix (fun i => partitionRows hp ⟨a,i⟩)
      (fun i => partitionRows hp ⟨a,i⟩) := by rw [subBlock,parent_coordinates hp a]

/-- A block on an occupied range has norm at most the norm of its parent matrix. -/
theorem subBlock_norm_le {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (a : ↥rs.toFinset) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    specNorm (subBlock S a.val) ≤ specNorm S := by
  have inj : Function.Injective (fun (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩) := by
    intro i k h
    have e := congrArg Fin.val h
    change a.val.1 + i.val = a.val.1 + k.val at e
    exact Fin.ext (Nat.add_left_cancel e)
  rw [subBlock_partitionRows hp a]
  exact specNorm_submatrix_le S inj inj

/-- The actual rotated word matrix, stored center and retained labels yield the
next shifted diagonalization. Its negative projector uses these same eigenvectors. -/
noncomputable def LocatedBlock.cut {K : Type} {M : Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : StdModel u dec M) {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (a : ↥rs.toFinset) (ax : Fin 2) (A : ℕ → ℕ → K × K)
    {root : Fin (n + 1) → ℂ} {s e : ℝ} {j : ℕ} {off : Fin 2 → ℝ} {seed words : Fin 2 → K}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hS : decodeMatrix dec (Matrix.of fun i k : Fin (n + 1) => A i k) = S)
    (P : LocatedBlock M root S a.val s e j off seed words) (hs : 0 < s) (err : 16 * e ≤ 1 / s ^ 105)
    (size : specNorm S ≤ 2)
    (magnitude : |dec (words ax)| ≤ 6) (center : |dec (words ax) - P.path.center off ax| ≤
      (1 / s ^ 105) / 4)
    (grid : ∀ i, 2 / s ^ 105 < |(axisMultiplier ax * root i).re - P.path.center off ax|) :
    ParentCut (decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2)) (dec (words ax)) s := by
  have orient : decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2) =
      axisMultiplier ax • subBlock S a.val := by
    rw [subBlock_partitionRows hp a]
    simpa only [hS] using oriented_parent_eq hp hm ax A a
  refine ⟨P.basis,fun i => axisMultiplier ax * P.values i - (dec (words ax) : ℂ),P.unit,?_,
    P.condition,?_,?_⟩
  · rw [orient]
    exact cut_eigenbasis P.diag _ _
  · intro i
    exact shifted_margin (axis_norm ax) ((P.close i).trans (by linarith)) center
      (by rw [mul_one_div]; exact grid (P.label i)) (by positivity)
  · rw [orient]
    refine (specNorm_sub_le _ _).trans ?_
    rw [specNorm_smul,specNorm_smul,axis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
    have small := (subBlock_norm_le hp a S).trans size
    have h := mul_le_of_le_one_right (abs_nonneg (dec (words ax)))
      (specNorm_one_le (n := Fin a.val.2) (𝕜 := ℂ))
    linarith

/-- The scan uses the negative-side projector of the very same parent diagonalization
that labels the roots in the child inheritance theorem. -/
theorem LocatedBlock.cut_projector {K : Type} {M : Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : StdModel u dec M) {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition (n + 1) rs)
    (a : ↥rs.toFinset) (ax : Fin 2) (A : ℕ → ℕ → K × K)
    {root : Fin (n + 1) → ℂ} {s e : ℝ} {j : ℕ} {off : Fin 2 → ℝ} {seed words : Fin 2 → K}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hS : decodeMatrix dec (Matrix.of fun i k : Fin (n + 1) => A i k) = S)
    (P : LocatedBlock M root S a.val s e j off seed words) (hs : 0 < s) (err : 16 * e ≤ 1 / s ^ 105)
    (size mag near grid) :
    (P.cut hm hp a ax A hS hs err size mag near grid).projector = P.basis * Matrix.diagonal
      (fun i => if (axisMultiplier ax * P.values i).re < dec (words ax) then (1 : ℂ) else 0) *
      P.basis⁻¹ := by
  simp only [cut,ParentCut.projector,Complex.sub_re,Complex.ofReal_re,sub_neg]

/-- In a genuine split, the two labeled diagonalizations of the new stored iterate
carry the actual child center words, the next coordinate depths, and membership of
every assigned root in its new rectangle. Both endpoint ranks are included. -/
theorem LocatedBlock.children {K : Type} {M : Machine K} {n j : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition (n + 1) rs) (rank : ↥rs.toFinset → ℕ)
    (hr : ∀ a, rank a ≤ a.val.2) (a : ↥rs.toFinset) (ax : Fin 2)
    (native : ax.val = j - 2 * (j / 2))
    {X S T V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {root : Fin (n + 1) → ℂ}
    {s ep e : ℝ} {off : Fin 2 → ℝ} {seed words : Fin 2 → K}
    (P : LocatedBlock M root S a.val s ep j off seed words)
    (hs : 256 ≤ s) (tracked : IsPerturbedUnitarySimilar X T e)
    (unit : IsUnit V) (diag : X * V = V * Matrix.diagonal root)
    (cond : pseudoConditionNumber V ≤ s ^ 31)
    (gaps : ∀ i k, i ≠ k → 1 / s ^ 101 ≤ ‖root i - root k‖)
    (small : e ≤ (1 / s ^ 101) / (16 * (n + 1) * s ^ 31))
    (epSmall : 16 * ep ≤ 1 / s ^ 105) (ecSmall : 16 * (s ^ 31 * e) ≤ 1 / s ^ 105)
    (c : ℝ) (center : |c - P.path.center off ax| ≤ (1 / s ^ 105) / 4)
    (grid : ∀ i, 2 / s ^ 105 < |(axisMultiplier ax * root i).re - P.path.center off ax|)
    (U : Matrix (Fin a.val.2) (Fin a.val.2) ℂ) (hU : HasOrthonormalCols U)
    (B : Matrix (Fin a.val.2) (Fin a.val.2) (K × K)) :
    let r := rank a
    let cs := childRanges rs rank
    let row := fun i : Fin a.val.2 => partitionRows hp ⟨a,i⟩
    let z := axisMultiplier ax
    let proj := P.basis * Matrix.diagonal (fun i =>
      if (z * P.values i).re < c then (1 : ℂ) else 0) * P.basis⁻¹
    let D := Uᴴ * subBlock S a.val * U
    let record := ParentResult.split M words ax (radiusWord M (axisDepth j ax + 1)) r B
    T.BlockTriangular (rangeLabel cs) →
    specNorm (rangeProjector proj - rangeProjector (U.submatrix id (Fin.castLE (hr a)))) ≤
      1 / s ^ 150 →
    specNorm (D.submatrix ((↑) : {i : Fin a.val.2 // r ≤ i.val} → Fin a.val.2)
      (Fin.castLE (hr a))) ≤ 4 / s ^ 150 →
    (∀ {k} (f : Fin k ↪ Fin a.val.2),
      (∀ i l, rangeLabel cs (row (f i)) = rangeLabel cs (row (f l))) →
      specNorm (T.submatrix (row ∘ f) (row ∘ f) - D.submatrix f f) ≤ 30 / s ^ 150) →
    Nonempty (LocatedBlock M root T (a.val.1,r) s (s ^ 31 * e) (j+1) off seed record.left) ∧
    Nonempty (LocatedBlock M root T (a.val.1+r,a.val.2-r) s (s ^ 31 * e) (j+1) off seed
      record.right) := by
  intro r cs row z proj D record tri angle cpl compress
  obtain ⟨L,R,left,right⟩ := exists_labeled_children hp rank hr a hs tracked unit diag cond gaps
    small epSmall ecSmall P.toLabeledBlock z (axis_norm ax) c (P.path.center off ax)
    (fun i => P.path.Contains off (root i)) P.inside center grid U hU tri angle cpl compress
  have next (neg) : (P.path.half ax neg).depth = axisDepth (j+1) := by
    rw [axisDepth_succ j ax native,← P.depths]
    rfl
  have coords (neg : Bool) : (P.path.half ax neg).words M seed =
      if neg then record.left else record.right := by
    simpa only [record,P.stored,← P.depths] using P.path.words_half M seed ax _ r B neg
  refine ⟨⟨⟨L,P.path.half ax true,next true,(coords true).symm,fun i => ?_⟩⟩,
    ⟨⟨R,P.path.half ax false,next false,(coords false).symm,fun i => ?_⟩⟩⟩
  · exact CellPath.contains_half (left i).1 ax true (left i).2.le
  · exact CellPath.contains_half (right i).1 ax false (right i).2.le

end NLAlib.SpectralSubdivision
