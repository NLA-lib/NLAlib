/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LevelState
public import NLAlib.Eigensolvers.SpectralSubdivision.RootTail

/-!
# Initializing the invariant with the perturbed matrix

At depth zero the entire matrix is one occupied block. Its original root ordering is
a valid set of labels, and the stored identity gives zero accumulated backward error.

## Main results

* `NLAlib.SpectralSubdivision.LevelState.initial` establishes the full invariant at
  the native initial size, center, radius and status words.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

private theorem root_partition (n : ℕ) : IsRangePartition (n + 1) [(0,n + 1)] := by
  refine ⟨by simp, fun a mem => ?_,fun i hi => ⟨(0,n + 1),by simp [hi],?_⟩⟩
  · have e := List.mem_singleton.mp mem
    subst a; simp
  · exact fun a h => List.mem_singleton.mp h.1

private theorem root_subBlock (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    subBlock X (0,n + 1) = X := by
  have row : blockIndex n (0,n + 1) = id := by
    funext i
    apply Fin.ext
    change min (0 + i.val) n = i.val
    rw [Nat.zero_add,min_eq_left (Nat.le_of_lt_succ i.isLt)]
  rw [subBlock,row]
  rfl

private noncomputable def root_block {K : Type} {n : ℕ} {dec : K → ℝ} (M : Machine K)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ} (root : SubdivisionRoot dec A s δ u)
    (hs : 256 ≤ s) (size : specNorm root.matrix ≤ 2) :
    LocatedBlock M root.values root.matrix (0,n + 1) s 0 0 root.offset root.seed root.seed where
  basis := root.basis
  values := root.values
  label := Function.Embedding.refl _
  unit := root.unit
  diag := by rw [root_subBlock]; exact root.diag
  condition := root.condition.trans (by
    have h : 0 ≤ s ^ 31 := pow_nonneg (by linarith) _
    linarith)
  close i := by simp
  path := CellPath.root
  depths := by funext z; fin_cases z <;> rfl
  stored := rfl
  inside i := CellPath.contains_root root.bounded
    ((norm_le_specNorm_of_mem_spectrum
      (mem_spectrum_of_mul_eq_mul_diagonal root.unit root.diag i)).trans size)

/-- The root matrix and identity basis with the initialization's actual metadata already
satisfy every level invariant. This branch starts only at matrix order greater than one. -/
theorem LevelState.initial {K : Type} {M : Machine K} {dec : K → ℝ} {n : ℕ} (big : 1 < n + 1)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {s δ u : ℝ} (root : SubdivisionRoot dec A s δ u)
    (hs : 256 ≤ s) (size : specNorm root.matrix ≤ 2) (st : Store K)
    (Q T : Matrix (Fin (n + 1)) (Fin (n + 1)) (K × K))
    (idQ : decodeMatrix dec Q = 1) (eqT : decodeMatrix dec T = root.matrix)
    (readQ : st.readBlock 2 0 (2 * ((n + 1) * (n + 1))) =
      some ((EntryCodec.pair K).packFinMatrix Q))
    (readT : st.readBlock 3 0 (2 * ((n + 1) * (n + 1))) =
      some ((EntryCodec.pair K).packFinMatrix T))
    (sizes : ∀ i < n + 1, st.get 5 i = some (if i = 0 then M.lit ((n + 1 : ℕ) : ℚ) else M.lit 0))
    (centers : ∀ z : Fin 2, st.get 6 z = some (root.seed z))
    (radii : ∀ z : Fin 2, st.get 7 z = some (M.lit 4))
    (flag : st.get 4 0 = some (M.lit 0)) (doneFlag : st.get 8 0 = some (M.lit 0)) :
    Nonempty (LevelState (M := M) root 0 st) := by
  let rs := [(0,n + 1)]
  let span := fun i : ℕ => if i = 0 then n + 1 else 0
  have part := root_partition n
  have idx (a : ↥rs.toFinset) : a.val = (0,n + 1) := List.mem_singleton.mp
    (List.mem_toFinset.mp a.property)
  refine ⟨⟨Q,T,readQ,readT,rs,part,span,?_,?_,?_,fun _ => root.seed,?_,?_,flag,?_,?_,?_,?_⟩⟩
  · rintro a mem
    obtain rfl := List.mem_singleton.mp mem
    simp [span]
  · intro i _ pos
    by_cases eq : i = 0
    · subst i; simp [rs,span]
    · simp [span,eq] at pos
  · intro i hi
    by_cases e : i = 0 <;> simpa [span,e] using sizes i hi
  · intro a z
    simpa only [idx a,Nat.mul_zero,Nat.zero_add] using centers z
  · intro z
    fin_cases z <;> exact radii _
  · simpa [rs,show n ≠ 0 by omega] using doneFlag
  · have label (i : Fin (n + 1)) : rangeLabel rs i = 0 :=
      part.rangeLabel_eq (r := (0,n + 1)) List.mem_cons_self (Nat.zero_le _) (by simpa using i.isLt)
    intro i k h
    simp only [label,lt_self_iff_false] at h
  · simpa [idQ,eqT] using IsTrackedUnitarySimilar.refl (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      root.matrix
  · intro a _
    rw [idx a,eqT]
    simpa using root_block M root hs size

end NLAlib.SpectralSubdivision
