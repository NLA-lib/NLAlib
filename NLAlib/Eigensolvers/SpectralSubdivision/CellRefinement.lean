/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LocatedBlock

/-!
# Propagation of the geometry of every occupied block

The numerical cut witnesses and stored centers refer to the same parent records. At
the following level the new order, decoded matrix, axis depths and centers belong to the
actual positive-sized children of that scan.

## Main results

* `NLAlib.SpectralSubdivision.LevelRefinement.located_after_scan` propagates all
  nonscalar blocks together, through a single rounded and truncated similarity.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- The stored center words of every occupied child can be read back, including scalar
parents which did not move and endpoint splits with the only child at the old offset. -/
theorem LevelRefinement.child_words {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)}
    {hp : IsRangePartition n rs} {M : Machine K} {dec : K → ℝ} {good}
    (R : LevelRefinement hp dec good) {store : Store K} (written : R.Stored M store)
    (c : ℕ × ℕ) (mem : c ∈ childRanges rs (fun a => (R.records a).rank)) :
    ∃ v : Fin 2 → K, ∀ z : Fin 2, store.get 6 (2 * c.1 + z) = some (v z) := by
  obtain ⟨a,⟨pos,rfl⟩|⟨lt,rfl⟩⟩ := (mem_childRanges _ c).mp mem
  · exact ⟨(R.records a).left,(written.2.2 a).1 pos⟩
  · exact ⟨(R.records a).right,(written.2.2 a).2 lt⟩

private theorem read_child_eq {K : Type} {store : Store K} {idx : ℕ} {v w : Fin 2 → K}
    (a : ∀ z : Fin 2, store.get 6 (2 * idx + z) = some (v z))
    (b : ∀ z : Fin 2, store.get 6 (2 * idx + z) = some (w z)) : v = w :=
  funext fun z => Option.some.inj ((a z).symm.trans (b z))

/-- The located parents, their scheduled cut projectors, and the new global iterate give
located witnesses on every actual occupied nonscalar child. Its two center words are read
from the output store, including at endpoint ranks where the old slot is reused. -/
theorem LevelRefinement.located_after_scan {K : Type} {M : Machine K} {dec : K → ℝ}
    {n j : ℕ} {rs : List (ℕ × ℕ)} {hp : IsRangePartition (n + 1) rs}
    (ax : Fin 2) (native : ax.val = j - 2 * (j / 2)) (A : ℕ → ℕ → K × K)
    (v : ↥rs.toFinset → Fin 2 → K) {s ep e : ℝ} {q : ℕ → ℝ} {cut}
    (R : LevelRefinement hp dec (ScanResult M dec ax v (radiusWord M (axisDepth j ax + 1))
      A s q cut)) {out : Store K} (written : R.Stored M out)
    {X S T V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {root : Fin (n + 1) → ℂ}
    (unit : IsUnit V) (diag : X * V = V * Matrix.diagonal root)
    (cond : pseudoConditionNumber V ≤ s ^ 31)
    (gaps : ∀ i k, i ≠ k → 1 / s ^ 101 ≤ ‖root i - root k‖)
    (hs : 256 ≤ s) (tracked : IsPerturbedUnitarySimilar X T e)
    (small : e ≤ (1 / s ^ 101) / (16 * (n + 1) * s ^ 31))
    (epSmall : 16 * ep ≤ 1 / s ^ 105) (ecSmall : 16 * (s ^ 31 * e) ≤ 1 / s ^ 105)
    (off : Fin 2 → ℝ) (seed : Fin 2 → K) :
    let rank := fun a => (R.records a).rank
    let cs := childRanges rs rank
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    ∀ (parents : ∀ a : ↥rs.toFinset, 1 < a.val.2 →
      LocatedBlock M root S a.val s ep j off seed (v a)),
    (∀ a big, let P := parents a big
      |dec (v a ax) - P.path.center off ax| ≤ (1 / s ^ 105) / 4 ∧
      (∀ i, 2 / s ^ 105 < |(axisMultiplier ax * root i).re - P.path.center off ax|) ∧
      (cut a big).projector = P.basis * Matrix.diagonal (fun i =>
        if (axisMultiplier ax * P.values i).re < dec (v a ax) then (1 : ℂ) else 0) * P.basis⁻¹) →
    T.BlockTriangular (rangeLabel cs) →
    ∀ U : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ,
    (∀ a, HasOrthonormalCols (U a) ∧
      specNorm (((U a)ᴴ * S.submatrix (row a) (row a) * U a).submatrix
        ((↑) : {i : Fin a.val.2 // rank a ≤ i.val} → Fin a.val.2) (Fin.castLE (R.rank_le a))) ≤
        4 / s ^ 150 ∧ ∀ big : 1 < a.val.2, specNorm (rangeProjector (cut a big).projector -
        rangeProjector ((U a).submatrix id (Fin.castLE (R.rank_le a)))) ≤ 1 / s ^ 150) →
    (∀ a {k} (f : Fin k ↪ Fin a.val.2),
      (∀ i l, rangeLabel cs (row a (f i)) = rangeLabel cs (row a (f l))) →
      specNorm (T.submatrix (row a ∘ f) (row a ∘ f) -
        ((U a)ᴴ * S.submatrix (row a) (row a) * U a).submatrix f f) ≤ 30 / s ^ 150) →
    ∀ c ∈ cs, ∀ w : Fin 2 → K, (∀ z : Fin 2, out.get 6 (2*c.1+z) = some (w z)) → 1 < c.2 →
      Nonempty (LocatedBlock M root T c s (s ^ 31 * e) (j+1) off seed w) := by
  intro rank cs row parents split tri U locals compress c hc w store big
  obtain ⟨a,side⟩ := (mem_childRanges rank c).mp hc
  have hr := R.rank_le a
  have parentBig : 1 < a.val.2 := by
    rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;> dsimp only at big <;>
      change rank a ≤ a.val.2 at hr <;> omega
  let P := parents a parentBig
  obtain ⟨center,grid,projector⟩ := split a parentBig
  have scan := R.sound a
  rw [ScanResult,dif_pos parentBig] at scan
  obtain ⟨B,hB,_⟩ := scan
  let record := ParentResult.split M (v a) ax (radiusWord M (axisDepth j ax + 1)) (rank a) B
  have recordEq : R.records a = record := by
    have r := congrArg ParentResult.rank hB
    change rank a = (cut a parentBig).projector.rank at r
    unfold record
    rw [r]
    exact hB
  obtain ⟨orth,cpl,angle⟩ := locals a
  have rows : subBlock S a.val = S.submatrix (row a) (row a) := subBlock_partitionRows hp a S
  have kids := P.children hp rank R.rank_le a ax native hs tracked unit diag cond gaps small
    epSmall ecSmall (dec (v a ax)) center grid (U a) orth B tri
    (by have h := angle parentBig; rw [projector] at h; exact h)
    (by simpa only [rows] using cpl) (fun {k} f hf => by simpa only [rows] using compress a f hf)
  rcases side with ⟨pos,rfl⟩|⟨lt,rfl⟩
  · have eq : w = (R.records a).left := read_child_eq store ((written.2.2 a).1 pos)
    rw [eq.trans (congrArg ParentResult.left recordEq)]
    exact kids.1
  · have eq : w = (R.records a).right := read_child_eq store ((written.2.2 a).2 lt)
    rw [eq.trans (congrArg ParentResult.right recordEq)]
    exact kids.2

end NLAlib.SpectralSubdivision
