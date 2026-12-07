/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Assembly

/-!
# The basis buffer during the native block visits

A level begins with a full identity. Each cut replaces the words in one diagonal
block, so earlier bases and off-block zeros persist independently of the order
in which the native scanner selects parents.

## Main results

* `NLAlib.SpectralSubdivision.StoresPartitionBasis.install` installs one computed
  local basis while preserving all other parents and the off-block zero words.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

private theorem basisColumns_coordinates {n buf lo k : ℕ} (hfit : lo + k ≤ n)
    (i j : Fin n) (z : Fin 2) (h : basisColumns buf n lo k k buf (2 * (j * n + i) + z)) :
    (lo ≤ i.val ∧ i.val < lo+k) ∧ lo ≤ j.val ∧ j.val < lo+k := by
  obtain ⟨t,ht,_,h₁,h₂⟩ := h
  have hi := i.isLt
  have hz := z.isLt
  let base := (lo + t) * n
  change 2 * (base + lo) ≤ 2 * (j * n + i) + z at h₁
  change 2 * (j * n + i) + z < 2 * (base + lo) + 2*k at h₂
  let offset := j.val*n + i.val - base
  have hoff : base + offset = j.val*n+i.val := by dsimp only [offset]; omega
  have hr : offset < n := by omega
  have hcol := congrArg (· / n) hoff
  change ((lo+t)*n + offset) / n = (j * n + i) / n at hcol
  rw [Idx.div_add hr,Idx.div_add hi] at hcol
  have he : offset = i.val := by
    change (lo+t)*n + offset = j*n+i at hoff
    rw [hcol] at hoff
    exact Nat.add_left_cancel hoff
  omega

private theorem basisColumns_owner {n buf : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (a : ↥rs.toFinset) (i j : Fin n) (z : Fin 2)
    (h : basisColumns buf n a.val.1 a.val.2 a.val.2 buf (2 * (j * n + i) + z)) :
    ((partitionRows hp).symm i).1 = a ∧ ((partitionRows hp).symm j).1 = a := by
  have ha := List.mem_toFinset.mp a.property
  obtain ⟨hi,hj⟩ := basisColumns_coordinates (hp.2.1 _ ha).2 i j z h
  have mem (x : Fin n) (hx : a.val.1 ≤ x.val ∧ x.val < a.val.1 + a.val.2) :
      ((partitionRows hp).symm x).1 = a := by
    obtain ⟨⟨b,t⟩,rfl⟩ := (partitionRows hp).surjective x
    rw [Equiv.symm_apply_apply]
    obtain ⟨r,_,uniq⟩ := hp.2.2 _ (partitionRows hp ⟨b,t⟩).isLt
    exact Subtype.ext ((uniq b.val ⟨List.mem_toFinset.mp b.property,Nat.le_add_right _ _,
      Nat.add_lt_add_left t.isLt _⟩).trans (uniq a.val ⟨ha,hx⟩).symm)
  exact ⟨mem i hi, mem j hj⟩

/-- Every installed local word and every zero between distinct parent blocks,
with the rows in the order used by the native full-matrix products. -/
structure StoresPartitionBasis {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) (s : Store K) (buf : ℕ) (zero : K)
    (Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) (K × K)) : Prop where
  /-- A local matrix is stored in its parent row and column range. -/
  within : ∀ a (i j : Fin a.val.2) (z : Fin 2),
    s.get buf (2 * ((a.val.1+j)*n+(a.val.1+i)) + z) = some ((EntryCodec.pair K).words (Z a i j) z)
  /-- Entries between two different parents are initialized zeros. -/
  cross : ∀ (i j : Fin n), ((partitionRows hp).symm i).1 ≠ ((partitionRows hp).symm j).1 →
    ∀ z : Fin 2, s.get buf (2 * (j * n + i) + z) = some zero

/-- The initial packed identity already supplies a complete basis for every partition,
including scalar parents skipped by the scan. -/
theorem StoresPartitionBasis.identity {K : Type} [Inhabited K] {n buf : ℕ}
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) {s : Store K} (zero one : K) :
    let Id := fun k => Matrix.of fun i j : Fin k => (if i = j then one else zero, zero)
    s.readBlock buf 0 (2*(n*n)) = some ((EntryCodec.pair K).packFinMatrix (Id n)) →
    StoresPartitionBasis hp s buf zero (fun a => Id a.val.2) := by
  intro Id hId
  let C := EntryCodec.pair K
  have entry (i j : Fin n) (z : Fin 2) :
      s.get buf (2 * (j * n + i) + z) = some (C.words (Id n i j) z) := by
    have bound := Idx.add_lt_mul (Idx.add_lt_mul j.isLt i.isLt) z.isLt
    have idx : (j.val*n+i.val)*2+z < 2*(n*n) := by simpa only [Nat.mul_comm 2] using bound
    have get := Store.get_of_readBlock hId idx default
    rw [← C.vec_packFinMatrix (Id n) i j z]
    simpa only [C,EntryCodec.pair,Nat.zero_add,Nat.mul_comm 2] using get
  constructor
  · intro a i j z
    let row := fun t : Fin a.val.2 => partitionRows hp ⟨a,t⟩
    have eq : row i = row j ↔ i = j := by
      constructor
      · intro h
        have := congrArg Fin.val h
        change a.val.1+i.val = a.val.1+j.val at this
        exact Fin.ext (Nat.add_left_cancel this)
      · rintro rfl; rfl
    have h := entry (row i) (row j) z
    simp only [Id,Matrix.of_apply,eq] at h
    exact h
  · intro i j h z
    have ne : i ≠ j := fun eq => h (eq ▸ rfl)
    have get := entry i j z
    simp only [Id,Matrix.of_apply,if_neg ne] at get
    fin_cases z <;> exact get

/-- A visit updates just its own block in the assembled word matrix. The other part
of its frame may include the child metadata and the status. -/
theorem StoresPartitionBasis.install {K : Type} [Inhabited K] {n buf : ℕ} {rs : List (ℕ × ℕ)}
    {hp : IsRangePartition n rs} {s s' : Store K} {zero : K}
    {Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) (K × K)}
    (h : StoresPartitionBasis hp s buf zero Z) (a : ↥rs.toFinset)
    (B : Matrix (Fin a.val.2) (Fin a.val.2) (K × K)) {F : Fp} (hF : ∀ i, ¬F buf i)
    (fr : s.EqOff (F ⊔ basisColumns buf n a.val.1 a.val.2 a.val.2) s')
    (hb : StoresBasisBlock s' buf n a.val.1 a.val.2 ((EntryCodec.pair K).packFinMatrix B)) :
    StoresPartitionBasis hp s' buf zero (Function.update Z a B) := by
  constructor
  · intro b i j z
    by_cases eq : b = a
    · subst b
      rw [Function.update_self]
      exact hb.get i j z
    · rw [Function.update_of_ne eq]
      refine (fr.get_eq (fun bad => bad.elim (hF _) (fun hc => eq ?_))).trans (h.within b i j z)
      have own := basisColumns_owner hp a (partitionRows hp ⟨b,i⟩) (partitionRows hp ⟨b,j⟩) z hc
      simpa only [Equiv.symm_apply_apply] using own.1
  · intro i j neq z
    apply (fr.get_eq _).trans (h.cross i j neq z)
    rintro (hm|hb)
    · exact hF _ hm
    · have own := basisColumns_owner hp a i j z hb
      exact neq (own.1.trans own.2.symm)

/-- The block basis invariant supplies the complete packed operand of the native
matrix products. -/
theorem StoresPartitionBasis.readBlock {K : Type} [Inhabited K] {n buf : ℕ}
    {rs : List (ℕ × ℕ)} {hp : IsRangePartition n rs} {s : Store K} {zero : K}
    {Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) (K × K)}
    (h : StoresPartitionBasis hp s buf zero Z) (dec : K → ℝ) (hz : dec zero = 0) :
    ∃ B : Matrix (Fin n) (Fin n) (K × K),
      s.readBlock buf 0 (2*(n*n)) = some ((EntryCodec.pair K).packFinMatrix B) ∧
      decodeMatrix dec B = assembledBasis hp (fun a => decodeMatrix dec (Z a)) :=
  readBlock_assembledBasis_of_entries hp dec zero hz Z h.within h.cross

end NLAlib.SpectralSubdivision
