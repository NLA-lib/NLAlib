/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Assembly

/-!
# The partition after a level of spectral subdivision

Each parent contributes exactly its nonempty children. The two endpoint ranks
retain the same physical range. The resulting partition is independent of the
order in which the program visits its parents.

## Main results

* `NLAlib.SpectralSubdivision.childRanges_partition` proves coverage and unique
  ownership of every row of the refined level.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

/-- Nonempty physical ranges produced by the full collection of parent ranks. -/
noncomputable def childRanges (rs : List (ℕ × ℕ)) (rank : ↥rs.toFinset → ℕ) : List (ℕ × ℕ) :=
  (Finset.univ.biUnion fun a : ↥rs.toFinset =>
    (if 0 < rank a then {(a.val.1,rank a)} else ∅) ∪
      (if rank a < a.val.2 then {(a.val.1 + rank a,a.val.2 - rank a)} else ∅)).toList

/-- Membership lists the two occupied halves, including a single surviving half. -/
theorem mem_childRanges {rs : List (ℕ × ℕ)} (rank : ↥rs.toFinset → ℕ) (x : ℕ × ℕ) :
    x ∈ childRanges rs rank ↔ ∃ a : ↥rs.toFinset,
      (0 < rank a ∧ x = (a.val.1,rank a)) ∨
        (rank a < a.val.2 ∧ x = (a.val.1 + rank a,a.val.2 - rank a)) := by
  simp only [childRanges, Finset.mem_toList, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_union]
  apply exists_congr
  intro a
  by_cases h : 0 < rank a <;> by_cases h' : rank a < a.val.2 <;> simp [h,h']

private theorem child_at_row {rs : List (ℕ × ℕ)} (rank : ↥rs.toFinset → ℕ)
    (hr : ∀ a, rank a ≤ a.val.2) {c : ℕ × ℕ} (hc : c ∈ childRanges rs rank) {i : ℕ}
    (hi : c.1 ≤ i ∧ i < c.1 + c.2) :
    ∃ a : ↥rs.toFinset, (a.val.1 ≤ i ∧ i < a.val.1+a.val.2) ∧
      c = if i < a.val.1+rank a then (a.val.1,rank a) else (a.val.1+rank a,a.val.2-rank a) := by
  obtain ⟨a,h|h⟩ := (mem_childRanges rank c).mp hc
  · obtain ⟨_,rfl⟩ := h
    exact ⟨a,⟨hi.1, hi.2.trans_le (Nat.add_le_add_left (hr a) _)⟩,by rw [if_pos hi.2]⟩
  · obtain ⟨hlt,rfl⟩ := h
    obtain ⟨lo,hi⟩ := hi
    dsimp only at lo hi
    exact ⟨a,⟨by omega,by omega⟩,by rw [if_neg (not_lt.mpr lo)]⟩

/-- The occupied child ranges partition all rows, with the same labels used by
truncation and by the local block transformation. -/
theorem childRanges_partition {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (rank : ↥rs.toFinset → ℕ) (hr : ∀ a, rank a ≤ a.val.2) :
    IsRangePartition n (childRanges rs rank) ∧
      rangeLabel (N := n) (childRanges rs rank) = splitLabels hp rank := by
  have part : IsRangePartition n (childRanges rs rank) := by
    refine ⟨Finset.nodup_toList _, ?_, ?_⟩
    · intro c hc
      obtain ⟨a,h|h⟩ := (mem_childRanges rank c).mp hc
      · obtain ⟨h,rfl⟩ := h
        have fit := (hp.2.1 _ (List.mem_toFinset.mp a.property)).2
        exact ⟨h, (Nat.add_le_add_left (hr a) _).trans fit⟩
      · obtain ⟨h,rfl⟩ := h
        have fit := (hp.2.1 _ (List.mem_toFinset.mp a.property)).2
        dsimp only; omega
    · intro i hi
      obtain ⟨p,⟨hp',lo,top⟩,uniq⟩ := hp.2.2 i hi
      let a : ↥rs.toFinset := ⟨p,List.mem_toFinset.mpr hp'⟩
      let c := if i < p.1+rank a then (p.1,rank a) else (p.1+rank a,p.2-rank a)
      have ha := hr a
      change rank a ≤ p.2 at ha
      refine ⟨c, ?_, ?_⟩
      · by_cases h : i < p.1+rank a
        · refine ⟨(mem_childRanges rank c).mpr ⟨a,Or.inl ⟨by omega,if_pos h⟩⟩, ?_⟩
          simpa only [c,if_pos h] using And.intro lo h
        · have hlt : rank a < p.2 := by omega
          refine ⟨(mem_childRanges rank c).mpr ⟨a,Or.inr ⟨hlt,if_neg h⟩⟩, ?_⟩
          rw [show c = (p.1+rank a,p.2-rank a) from if_neg h]
          exact ⟨le_of_not_gt h, by change i < p.1+rank a+(p.2-rank a); omega⟩
      · intro d hd
        obtain ⟨b,hb,he⟩ := child_at_row rank hr hd.1 hd.2
        have eq : b = a := Subtype.ext (uniq b.val ⟨List.mem_toFinset.mp b.property,hb⟩)
        subst b
        exact he
  refine ⟨part,rangeLabel_eq_splitLabels hp part rank hr (fun a h => ?_) (fun a h => ?_)⟩
  · exact (mem_childRanges rank _).mpr ⟨a,Or.inl ⟨h,rfl⟩⟩
  · exact (mem_childRanges rank _).mpr ⟨a,Or.inr ⟨h,rfl⟩⟩

end NLAlib.SpectralSubdivision
