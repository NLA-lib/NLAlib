/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LevelState

/-!
# One native round preserves the full subdivision state

The root labels, actual buffer slots and both tracked errors are propagated together.
The active shift, projector and sketch dimensions are determined by the input state.

## Main results

* `NLAlib.SpectralSubdivision.LevelState.of_output` constructs the next full state from
  the actual outputs of the native level.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

variable {K : Type} {M : Machine K} {dec : K → ℝ} {n j : ℕ}
  {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ} {root : SubdivisionRoot dec A s δ u}
  {m out : Mem K}

/-- An unbounded pair of natural indices as required by the native strided reads.
Only indices inside the stored matrix are accessed. -/
def matrixEntriesAt {N : ℕ} (S : Matrix (Fin N) (Fin N) (K × K)) [Inhabited K] (i k : ℕ) : K × K :=
  if hi : i < N then if hk : k < N then S ⟨i,hi⟩ ⟨k,hk⟩ else default else default

/-- Restricting the native entry accessor to in-bounds coordinates gives the stored matrix. -/
theorem matrixEntriesAt_matrix {N : ℕ} [Inhabited K] (S : Matrix (Fin N) (Fin N) (K × K)) :
    (Matrix.of fun i k : Fin N => matrixEntriesAt S i k) = S := by
  ext i k : 1
  simp [matrixEntriesAt]

/-- An occupied level provides both the exact scan projector and its separation from
the same ideal line that defines the children's label sets. -/
theorem LevelState.cuts [Inhabited K] (D : LevelState (M := M) root j m.store)
    (hm : StdModel u dec M) (hu : 0 ≤ u) (half : dec (M.lit (1 / 2)) = 1 / 2)
    (ax : Fin 2) {b : ℕ} (hs : 256 ≤ s) (scale : s = 2 ^ b) (prec : u ≤ 1 / s ^ 2500)
    (depth : axisDepth j ax < 102 * b) (cap : (axisDepth j ax : ℝ) ≤ s ^ 2)
    (epSmall : 16 * (s ^ 31 * (34 * j * (n + 1) / s ^ 150)) ≤ 1 / s ^ 105)
    (size : specNorm (decodeMatrix dec D.T) ≤ 2) :
    ∃ cut : ∀ a : ↥D.blocks.toFinset, 1 < a.val.2 →
      ParentCut (decodeMatrix dec (orientedParent M ax (matrixEntriesAt D.T) a.val.1 a.val.2))
        (dec (D.centers a ax)) s,
    ∀ a big, let P := D.located a big
      |dec (D.centers a ax) - P.path.center root.offset ax| ≤ (1 / s ^ 105) / 4 ∧
      (∀ i, 2 / s ^ 105 < |(axisMultiplier ax * root.values i).re - P.path.center root.offset ax|) ∧
      (cut a big).projector = P.basis * Matrix.diagonal (fun i =>
        if (axisMultiplier ax * P.values i).re < dec (D.centers a ax) then (1 : ℂ) else 0) *
        P.basis⁻¹ := by
  have hp (a : ↥D.blocks.toFinset) (big : 1 < a.val.2) :
      ∃ cut : ParentCut
        (decodeMatrix dec (orientedParent M ax (matrixEntriesAt D.T) a.val.1 a.val.2))
        (dec (D.centers a ax)) s,
        let B := D.located a big
        |dec (D.centers a ax) - B.path.center root.offset ax| ≤ (1 / s ^ 105) / 4 ∧
        (∀ i, 2 / s ^ 105 <
          |(axisMultiplier ax * root.values i).re - B.path.center root.offset ax|) ∧
        cut.projector = B.basis * Matrix.diagonal (fun i =>
          if (axisMultiplier ax * B.values i).re < dec (D.centers a ax) then (1 : ℂ) else 0) *
          B.basis⁻¹ := by
    let B := D.located a big
    have hd := congrFun B.depths ax
    obtain ⟨mag,near,grid⟩ := B.path.scheduled_cut hm hu half ax hs scale prec
      (hd.trans_lt depth) (by rw [hd]; exact cap) root.offset root.seed
      (root.bounded ax) (root.rounded ax) root.values (root.grid ax)
    rw [← B.stored] at mag near
    have stored := congrArg (decodeMatrix dec) (matrixEntriesAt_matrix D.T)
    refine ⟨B.cut hm D.partition a ax (matrixEntriesAt D.T) stored (by linarith) epSmall size
      mag near grid,near,grid,?_⟩
    rw [LocatedBlock.cut_projector]
  choose cut spec using hp
  exact ⟨cut,spec⟩

private theorem next_radii (D : LevelState (M := M) root j m.store) (ax : Fin 2)
    (native : ax.val = j - 2 * (j / 2)) (kept : ∀ i, out.store.get 7 i =
      (m.store.upd 7 ax (M.mul (radiusWord M (axisDepth j ax)) (M.lit (1 / 2)))).get 7 i) :
    ∀ z : Fin 2, out.store.get 7 z = some (radiusWord M (axisDepth (j + 1) z)) := by
  intro z
  rw [kept,axisDepth_succ j ax native]
  by_cases eq : z = ax
  · subst z
    rw [Function.update_self]
    exact Store.get_upd_self (Store.lt_len_of_get (D.radii ax)) _
  · rw [Function.update_of_ne eq,Store.get_upd_of_ne (Or.inr (by
          exact fun he => eq (Fin.ext he)))]
    exact D.radii z

/-- The actual matrix products, truncation, center writes, radius update and done flag
construct the complete invariant at the next round. The root perturbation and grid are
the same as on entry. -/
theorem LevelState.of_output [Inhabited K] (D : LevelState (M := M) root j m.store)
    (hm : StdModel u dec M) (one : dec (M.lit 1) = 1)
    {Ω : ℝ} {price : ℕ → ℝ} {mm : MatMulMap (K × K)} (hs : 256 ≤ s)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (q : ∀ k ≤ n + 1, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) (hΩ : s ^ 360 ≤ Ω)
    (rootSize : specNorm root.matrix ≤ 3 / 2)
    (basis : 6 * j / s ^ 2500 ≤ 1) (back : 34 * j * (n + 1) / s ^ 150 ≤ 1 / 2)
    (ax : Fin 2) (native : ax.val = j - 2 * (j / 2))
    {cut : ∀ a : ↥D.blocks.toFinset, 1 < a.val.2 →
      ParentCut (decodeMatrix dec (orientedParent M ax (matrixEntriesAt D.T) a.val.1 a.val.2))
        (dec (D.centers a ax)) s}
    (compatible : ∀ a big, let P := D.located a big
      |dec (D.centers a ax) - P.path.center root.offset ax| ≤ (1 / s ^ 105) / 4 ∧
      (∀ i, 2 / s ^ 105 < |(axisMultiplier ax * root.values i).re - P.path.center root.offset ax|) ∧
      (cut a big).projector = P.basis * Matrix.diagonal (fun i =>
        if (axisMultiplier ax * P.values i).re < dec (D.centers a ax) then (1 : ℂ) else 0) *
        P.basis⁻¹)
    (R : LevelRefinement D.partition dec (ScanResult M dec ax D.centers
      (radiusWord M (axisDepth j ax + 1)) (matrixEntriesAt D.T) s (fun k => price k * u) cut))
    (output : R.Output M mm D.Q D.T ax (radiusWord M (axisDepth j ax)) m out)
    (epSmall : 16 * (s ^ 31 * (34 * j * (n + 1) / s ^ 150)) ≤ 1 / s ^ 105)
    (ecSmall : 16 * (s ^ 31 * (34 * (j + 1) * (n + 1) / s ^ 150)) ≤ 1 / s ^ 105)
    (small : 34 * (j + 1) * (n + 1) / s ^ 150 ≤ (1 / s ^ 101) / (16 * (n + 1) * s ^ 31)) :
    Nonempty (LevelState (M := M) root (j + 1) out.store) := by
  obtain ⟨_,⟨stored,radii⟩,doneFlag,readQ,T,readT,eq⟩ := output
  have h := R.accuracy_of_scan (Nat.succ_pos n) ax D.centers (matrixEntriesAt D.T) hs hm one
    hmul q hΩ root.matrix rootSize D.Q T basis (by simpa only [Nat.cast_succ] using back)
  simp only [matrixEntriesAt_matrix,Nat.cast_succ] at h
  obtain ⟨tri,tracked,U,localEstimates,compress⟩ := h D.tri D.tracked eq
  have sim : IsPerturbedUnitarySimilar root.matrix (decodeMatrix dec T)
      (34 * (j + 1) * (n + 1) / s ^ 150) := by
    obtain ⟨_,witness,_⟩ := tracked
    exact witness.isPerturbedUnitarySimilar
  let cs := childRanges D.blocks (fun a => (R.records a).rank)
  have centers (a : ↥cs.toFinset) := R.child_words stored a.val (List.mem_toFinset.mp a.property)
  choose words reads using centers
  have cells := R.located_after_scan ax native (matrixEntriesAt D.T) D.centers stored
    root.unit root.diag root.condition root.gaps hs sim small epSmall ecSmall root.offset
    root.seed D.located compatible tri U localEstimates (fun a {k} f hf => compress a f hf)
  refine ⟨⟨mm D.Q R.basis,T,readQ,readT,cs,(childRanges_partition D.partition _ R.rank_le).1,
    R.span,R.slot,R.used,stored.2.1,words,reads,next_radii D ax native radii,stored.1,doneFlag,
    tri,by simpa only [Nat.cast_add,Nat.cast_one] using tracked,fun a big => ?_⟩⟩
  simpa only [Nat.cast_add,Nat.cast_one] using
    (cells a.val (List.mem_toFinset.mp a.property) (words a) (reads a) big).some

end NLAlib.SpectralSubdivision
