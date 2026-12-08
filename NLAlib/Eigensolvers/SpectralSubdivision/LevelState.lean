/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.CellRefinement

/-!
# The subdivision invariant in the native memory

The regularized matrix, root eigenbasis and original grid are witnesses retained during an
execution. The current factors, partition, radii, centers and flags come from the store.
An active state at the depth cap is impossible. A state whose partition consists of
singletons already stores the requested Schur factors for the original input.

## Main results

* `NLAlib.SpectralSubdivision.LevelState.terminal_partition` rules out nonscalar blocks
  at the cap.
* `NLAlib.SpectralSubdivision.LevelState.completed` extracts both original-input error
  bounds from an actual singleton partition.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- The fixed spectral and grid data established at initialization. -/
structure SubdivisionRoot {K : Type} {n : ℕ} (dec : K → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (s δ u : ℝ) where
  /-- Actual rounded perturbation of the input. -/
  matrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  /-- Its diagonalizing matrix. -/
  basis : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  /-- Its distinct eigenvalues in label order. -/
  values : Fin (n + 1) → ℂ
  /-- The basis is invertible. -/
  unit : IsUnit basis
  /-- Spectral equation on the stored perturbation. -/
  diag : matrix * basis = basis * Matrix.diagonal values
  /-- Root conditioning budget. -/
  condition : pseudoConditionNumber basis ≤ s ^ 31
  /-- Pairwise regularized root gap. -/
  gaps : ∀ i k, i ≠ k → 1 / s ^ 101 ≤ ‖values i - values k‖
  /-- Perturbation measured against the original input. -/
  error : specNorm (A - matrix) ≤ δ / 4
  /-- Initial ideal offsets. -/
  offset : Fin 2 → ℝ
  /-- Actually rounded initial offsets. -/
  seed : Fin 2 → K
  /-- Magnitude of either ideal offset. -/
  bounded : ∀ z, |offset z| ≤ 1
  /-- Distance between the rounded and ideal offsets. -/
  rounded : ∀ z, |dec (seed z) - offset z| ≤ 3 * u
  /-- Both coordinates avoid every translated line. -/
  grid : ∀ z i (k : ℤ), 2 / s ^ 105 <
    |(axisMultiplier z * values i).re - (offset z + k * (8 / s ^ 102))|

/-- The two word matrices and the occupied cells in the store after `j` successful levels. -/
structure LevelState {K : Type} {M : Machine K} {dec : K → ℝ} {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ} (root : SubdivisionRoot dec A s δ u)
    (j : ℕ) (store : Store K) where
  /-- Full current Schur basis. -/
  Q : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K)
  /-- Full current Schur factor. -/
  T : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K)
  /-- Basis words in the external output slot. -/
  readQ : store.readBlock 2 0 (2 * ((n + 1) * (n + 1))) = some ((EntryCodec.pair K).packFinMatrix Q)
  /-- Factor words in the external output slot. -/
  readT : store.readBlock 3 0 (2 * ((n + 1) * (n + 1))) = some ((EntryCodec.pair K).packFinMatrix T)
  /-- Occupied contiguous row ranges. -/
  blocks : List (ℕ × ℕ)
  /-- Their positive sizes partition the full dimension. -/
  partition : IsRangePartition (n + 1) blocks
  /-- Decoded size at each starting row, zero at inactive rows. -/
  span : ℕ → ℕ
  /-- Each occupied size is the listed block order. -/
  slot : ∀ a ∈ blocks, span a.1 = a.2
  /-- Every positive size names an occupied block. -/
  used : ∀ i < n + 1, 0 < span i → (i,span i) ∈ blocks
  /-- The actual size words. -/
  sizes : ∀ i < n + 1, store.get 5 i = some (M.lit ((span i : ℕ) : ℚ))
  /-- Actual center words for every occupied block. -/
  centers : ↥blocks.toFinset → Fin 2 → K
  /-- Buffer six contains the listed center words. -/
  readCenters : ∀ a (z : Fin 2), store.get 6 (2 * a.val.1 + z) = some (centers a z)
  /-- The two stored radii after the prescribed number of cuts on each axis. -/
  radii : ∀ z : Fin 2, store.get 7 z = some (radiusWord M (axisDepth j z))
  /-- A successfully tracked level has clear failure status. -/
  flag : store.get 4 0 = some (M.lit 0)
  /-- Completion is determined by the current occupied block sizes. -/
  doneFlag : store.get 8 0 = some (if ∀ a ∈ blocks, a.2 = 1 then M.lit 1 else M.lit 0)
  /-- Exact zeros under the diagonal blocks. -/
  tri : (decodeMatrix dec T).BlockTriangular (rangeLabel blocks)
  /-- Accumulated similarity and basis errors for these two buffers. -/
  tracked : IsTrackedUnitarySimilar (6 * j / s ^ 2500) (34 * j * (n + 1) / s ^ 150) 1
    root.matrix (decodeMatrix dec Q) (decodeMatrix dec T)
  /-- Every nonscalar parent has the correct labeled spectrum and cell. -/
  located : ∀ a : ↥blocks.toFinset, 1 < a.val.2 →
    LocatedBlock M root.values (decodeMatrix dec T) a.val s
      (s ^ 31 * (34 * j * (n + 1) / s ^ 150)) j root.offset root.seed (centers a)

variable {K : Type} {M : Machine K} {dec : K → ℝ} {n : ℕ}
  {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ} {root : SubdivisionRoot dec A s δ u}
  {store : Store K}

/-- No nonscalar block can survive the scheduled number of native cuts. -/
theorem LevelState.terminal_partition {b : ℕ} (D : LevelState (M := M) root (204 * b) store)
    (hs : 256 ≤ s) (scale : s = 2 ^ b) : ∀ a ∈ D.blocks, a.2 = 1 := by
  intro a mem
  have positive := (D.partition.2.1 a mem).1
  by_contra ne
  have big : 1 < a.2 := by omega
  let P := D.located ⟨a,List.mem_toFinset.mpr mem⟩ big
  have depth z : P.path.depth z = 102 * b := by
    rw [P.depths]
    unfold axisDepth
    split <;> omega
  have bound := P.path.terminal hs scale depth root.offset root.values P.label root.gaps P.inside
  exact (not_le_of_gt big) bound

/-- A singleton partition and the accumulated errors certify the actual outputs on this return. -/
theorem LevelState.completed {j : ℕ} (D : LevelState (M := M) root j store)
    (one : ∀ a ∈ D.blocks, a.2 = 1) (hz : dec (M.lit 0) = 0) (hA : specNorm A ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (basis : 6 * j / s ^ 2500 ≤ δ / 8)
    (back : 34 * j * (n + 1) / s ^ 150 ≤ δ / 4) (p : ℕ) :
    StoresApproxSchur dec A δ ⟨store,p⟩ := by
  have label (i : Fin (n + 1)) : rangeLabel D.blocks i = i := by
    obtain ⟨a,⟨mem,lo,hi⟩,_⟩ := D.partition.2.2 i i.isLt
    rw [D.partition.rangeLabel_eq mem lo hi]
    have := one a mem
    omega
  have tri : (decodeMatrix dec D.T).IsUpperTriangular := by
    intro i k h
    exact D.tri (by rw [label,label]; exact h)
  apply storesApproxSchur_of_tracked dec hδ hδ1 hA root.error _ hz tri (D.tracked.mono basis back)
  simp only [Mem.readBlocks,D.readQ,D.readT,Store.readBlock_one_of_get D.flag,Option.bind_some,
    Option.map_some]

end NLAlib.SpectralSubdivision
