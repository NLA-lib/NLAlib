/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LevelPartition
public import NLAlib.Eigensolvers.SpectralSubdivision.LevelBasis

/-!
# Size slots while a level installs its children

An untouched parent is represented by full left rank. A processed parent stores
each nonempty child's size at its first row and zero in every interior slot.

## Main results

* `NLAlib.SpectralSubdivision.StoresChildSizes.install` propagates the stored sizes
  through an endpoint or interior cut.
* `NLAlib.SpectralSubdivision.StoresChildSizes.partition` recovers the concrete
  size vector required by the next native scan and the completion test.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Size word on row `i` of a parent of order `k` split at rank `r`. -/
def childSize (k r i : ℕ) : ℕ :=
  if i = 0 then (if r = 0 then k else r) else if i = r then k-r else 0

/-- Exact size-word representation throughout the scan of a fixed parent partition. -/
def StoresChildSizes {K : Type} (M : Machine K) (s : Store K) (rs : List (ℕ × ℕ))
    (rank : ↥rs.toFinset → ℕ) : Prop :=
  ∀ (a : ↥rs.toFinset) (i : Fin a.val.2),
    s.get 5 (a.val.1+i) = some (M.lit ((childSize a.val.2 (rank a) i : ℕ) : ℚ))

/-- Changes confined to the size slots selected by a single visit install its
refined rank without disturbing any other parent, including the adjacent parent
immediately after a full-rank cut. -/
theorem StoresChildSizes.install {K : Type} {M : Machine K} {s t : Store K}
    {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) {rank : ↥rs.toFinset → ℕ}
    (old : StoresChildSizes M s rs rank) (a : ↥rs.toFinset) (fresh : rank a = a.val.2)
    {r : ℕ} (hr : r ≤ a.val.2)
    (keep : ∀ i, i ≠ a.val.1 → (r < a.val.2 → i ≠ a.val.1 + r) → t.get 5 i = s.get 5 i)
    (left : 0 < r → t.get 5 a.val.1 = some (M.lit (r : ℚ)))
    (right : r < a.val.2 → t.get 5 (a.val.1 + r) = some (M.lit ((a.val.2 - r : ℕ) : ℚ))) :
    StoresChildSizes M t rs (Function.update rank a r) := by
  intro b i
  by_cases eq : b = a
  · subst b
    rw [Function.update_self]
    have hpos := (hp.2.1 _ (List.mem_toFinset.mp a.property)).1
    have hi := i.isLt
    by_cases iz : i.val = 0
    · simp only [iz,childSize,if_true,Nat.add_zero]
      by_cases rz : r = 0
      · subst r
        simpa only [Nat.add_zero,Nat.sub_zero,if_true] using right hpos
      · rw [if_neg rz]
        exact left (Nat.pos_of_ne_zero rz)
    · by_cases ir : i.val = r
      · simp only [childSize,ir,if_neg (show r ≠ 0 by omega),if_true]
        exact right (ir ▸ hi)
      · have prev := old a i
        rw [fresh] at prev
        have addr : a.val.1+i.val ≠ a.val.1 := by omega
        rw [keep _ addr (fun _ h => ir (Nat.add_left_cancel h))]
        simpa only [childSize,if_neg iz,if_neg ir,if_neg (Nat.ne_of_lt hi)] using prev
  · rw [Function.update_of_ne eq]
    apply (keep _ _ _).trans (old b i)
    · intro hi
      have sep := hp.disjoint (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
        (fun e => eq (Subtype.ext e.symm))
      have pa := (hp.2.1 _ (List.mem_toFinset.mp a.property)).1
      have pi := i.isLt
      rcases sep with h|h <;> omega
    · intro hr' eq'
      have sep := hp.disjoint (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
        (fun e => eq (Subtype.ext e.symm))
      have pi := i.isLt
      rcases sep with h|h <;> omega

/-- Sizes read from the physical row order agree with the refined partition,
including all zero interior slots. -/
theorem StoresChildSizes.partition {K : Type} {M : Machine K} {s : Store K}
    {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) {rank : ↥rs.toFinset → ℕ}
    (h : StoresChildSizes M s rs rank) :
    ∃ span : ℕ → ℕ, (∀ c ∈ childRanges rs rank, span c.1 = c.2) ∧
      (∀ i < n, 0 < span i → (i,span i) ∈ childRanges rs rank) ∧
      ∀ i < n, s.get 5 i = some (M.lit ((span i : ℕ) : ℚ)) := by
  let span := fun i => if hi : i < n then
    let x := (partitionRows hp).symm ⟨i,hi⟩
    childSize x.1.val.2 (rank x.1) x.2 else 0
  have atRow (a : ↥rs.toFinset) (i : Fin a.val.2) :
      span (a.val.1+i) = childSize a.val.2 (rank a) i := by
    let p := partitionRows hp ⟨a,i⟩
    change span p.val = _
    simp only [span,dif_pos p.isLt,Fin.eta]
    exact congrArg (fun t : (a : ↥rs.toFinset) × Fin a.val.2 =>
      childSize t.1.val.2 (rank t.1) t.2) ((partitionRows hp).symm_apply_apply ⟨a,i⟩)
  refine ⟨span, ?_, ?_, ?_⟩
  · intro c hc
    have pos (a : ↥rs.toFinset) := (hp.2.1 _ (List.mem_toFinset.mp a.property)).1
    obtain ⟨a,hc|hc⟩ := (mem_childRanges rank c).mp hc
    · obtain ⟨hlt,rfl⟩ := hc
      simpa only [Nat.add_zero,childSize,if_true,if_neg hlt.ne',Fin.val_mk] using
        atRow a ⟨0,pos a⟩
    · obtain ⟨hlt,rfl⟩ := hc
      have val := atRow a ⟨rank a,hlt⟩
      by_cases rz : rank a = 0 <;> simpa [childSize,rz] using val
  · intro i hi hs
    obtain ⟨⟨a,j⟩,eq⟩ := (partitionRows hp).surjective (⟨i,hi⟩ : Fin n)
    have v := congrArg Fin.val eq
    change a.val.1+j.val = i at v
    subst i
    rw [atRow] at hs ⊢
    have hj := j.isLt
    by_cases jz : j.val = 0
    · by_cases rz : rank a = 0
      · apply (mem_childRanges rank _).mpr
        exact ⟨a,Or.inr ⟨by omega,by simp [childSize,jz,rz]⟩⟩
      · apply (mem_childRanges rank _).mpr
        exact ⟨a,Or.inl ⟨Nat.pos_of_ne_zero rz,by simp [childSize,jz,rz]⟩⟩
    · by_cases jr : j.val = rank a
      · apply (mem_childRanges rank _).mpr
        exact ⟨a,Or.inr ⟨by omega,by simp [childSize,jr,Nat.ne_of_gt (show 0 < rank a by omega)]⟩⟩
      · simp [childSize,jz,jr] at hs
  · intro i hi
    obtain ⟨⟨a,j⟩,eq⟩ := (partitionRows hp).surjective (⟨i,hi⟩ : Fin n)
    have v := congrArg Fin.val eq
    change a.val.1+j.val = i at v
    rw [← v,atRow]
    exact h a j

/-- Both coordinate words at each occupied child start. An unprocessed parent is
represented by full rank with its original left center. -/
def StoresChildCenters {K : Type} (s : Store K) (rs : List (ℕ × ℕ))
    (rank : ↥rs.toFinset → ℕ) (left right : ↥rs.toFinset → Fin 2 → K) : Prop :=
  ∀ a, (0 < rank a → ∀ z : Fin 2, s.get 6 (2*a.val.1+z) = some (left a z)) ∧
    (rank a < a.val.2 → ∀ z : Fin 2, s.get 6 (2*(a.val.1+rank a)+z) = some (right a z))

private theorem apart_child_row {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    {a b : ↥rs.toFinset} (hab : b ≠ a) {i : ℕ} (hi : i < b.val.2) :
    b.val.1+i < a.val.1 ∨ a.val.1 + a.val.2 ≤ b.val.1+i := by
  have d := hp.disjoint (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
    (fun e => hab (Subtype.ext e.symm))
  rcases d with h|h <;> omega

private theorem install_centers {K : Type} {s t : Store K} {n : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) {rank : ↥rs.toFinset → ℕ}
    {left right : ↥rs.toFinset → Fin 2 → K} (old : StoresChildCenters s rs rank left right)
    (a : ↥rs.toFinset) {r : ℕ} (l v : Fin 2 → K)
    (keep : ∀ i, i < a.val.1 ∨ a.val.1 + a.val.2 ≤ i →
      ∀ z : Fin 2, t.get 6 (2*i+z) = s.get 6 (2*i+z))
    (hl : 0 < r → ∀ z : Fin 2, t.get 6 (2*a.val.1+z) = some (l z))
    (hr : r < a.val.2 → ∀ z : Fin 2, t.get 6 (2*(a.val.1+r)+z) = some (v z)) :
    StoresChildCenters t rs (Function.update rank a r)
      (Function.update left a l) (Function.update right a v) := by
  intro b
  by_cases eq : b = a
  · subst b
    simpa only [Function.update_self] using And.intro hl hr
  · simp only [Function.update_of_ne eq]
    constructor
    · intro occupied z
      have h := apart_child_row hp eq (show 0 < b.val.2 from
        (hp.2.1 _ (List.mem_toFinset.mp b.property)).1)
      rw [Nat.add_zero] at h
      exact (keep _ h z).trans ((old b).1 occupied z)
    · intro interior z
      exact (keep _ (apart_child_row hp eq interior) z).trans ((old b).2 interior z)

/-- The full native visit advances all three storage invariants together. Other
parents' installed bases, centers and size words survive the rank-dependent writes. -/
theorem StoresVisit.install {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    {n c draws basis : ℕ} {ax : Fin 2} {v : Fin 2 → K} {w : K} (hb : 8 < basis)
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (a : ↥rs.toFinset)
    {r : ℕ} (hr : r ≤ a.val.2) {rank : ↥rs.toFinset → ℕ} (fresh : rank a = a.val.2)
    {left right : ↥rs.toFinset → Fin 2 → K} {zero : K}
    {Z : ∀ b : ↥rs.toFinset, Matrix (Fin b.val.2) (Fin b.val.2) (K × K)}
    {B : Matrix (Fin a.val.2) (Fin a.val.2) (K × K)}
    (sizes : StoresChildSizes M m.store rs rank)
    (centers : StoresChildCenters m.store rs rank left right)
    (bases : StoresPartitionBasis hp m.store basis zero Z)
    (call : StoresVisit I M τ m n a.val.1 a.val.2 c r draws basis ax v w B) :
    let rank' := Function.update rank a r
    let left' := Function.update left a (fun z => if z = ax then M.sub (v ax) w else v z)
    let right' := Function.update right a (fun z => if z = ax then M.add (v ax) w else v z)
    Writes .total I τ visitBlock (Env.frame [n,a.val.1,a.val.2,ax,c]
      [(3,0),(5,0),(6,0),(7,ax),(4,0),(basis,0)])
      (Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf basis)
      (fun out => out.pos = m.pos + draws ∧ out.store.get 4 0 = some (M.lit 0) ∧
        StoresChildSizes M out.store rs rank' ∧ StoresChildCenters out.store rs rank' left' right' ∧
        StoresPartitionBasis hp out.store basis zero (Function.update Z a B)) m := by
  intro rank' left' right'
  let lo := a.val.1
  let k := a.val.2
  let R := Store.inBlock 5 (lo+r) 1 ⊔ Store.inBlock 6 (2*(lo+r)) 2
  let L := Store.inBlock 5 lo 1 ⊔ Store.inBlock 6 (2*lo+ax) 1
  let g := (if r < k then R else ⊥) ⊔ (if 0 < r then L else ⊥)
  have geo {b i} (h : g b i) : (r < k ∧ R b i) ∨ (0 < r ∧ L b i) := by
    rcases h with h|h
    · by_cases ht : r < k
      · exact Or.inl ⟨ht,by simpa only [if_pos ht] using h⟩
      · rw [if_neg ht] at h
        exact False.elim h
    · by_cases ht : 0 < r
      · exact Or.inr ⟨ht,by simpa only [if_pos ht] using h⟩
      · rw [if_neg ht] at h
        exact False.elim h
  have addr {b i} (h : basisColumns basis n lo k k b i) : b = basis := by
    obtain ⟨_,_,h⟩ := h; exact h.1
  have metadataBuf {b i} (h : g b i) : b = 5 ∨ b = 6 := by
    rcases geo h with ⟨_,h|h⟩|⟨_,h|h⟩ <;> first | exact Or.inl h.1 | exact Or.inr h.1
  refine call.mono ?_ ?_
  · rintro b i ((h|h)|h)
    · exact Or.inl (Or.inl (Or.inl h.1))
    · exact (metadataBuf h).elim (fun e => Or.inl (Or.inl (Or.inr e))) (fun e => Or.inl (Or.inr e))
    · exact Or.inr (addr h)
  intro out fr ⟨pos,flag,z,rightOut,leftOut⟩
  refine ⟨pos,flag,sizes.install hp a fresh hr ?_ (fun h => (leftOut h).1)
    (fun h => (rightOut h).1),install_centers hp centers a _ _ ?_ (fun h => (leftOut h).2)
    (fun h => (rightOut h).2),bases.install a B ?_ fr z⟩
  · intro i h₁ h₂
    apply fr.get_eq
    rintro ((hf|hg)|hz)
    · exact (by decide : (5:ℕ) ≠ 4) hf.1
    · rcases geo hg with ⟨h,sz|cell⟩|⟨_,sz|cell⟩
      · exact h₂ h (by have := sz.2.1; have := sz.2.2; omega)
      · exact (by decide : (5:ℕ) ≠ 6) cell.1
      · exact h₁ (by have := sz.2.1; have := sz.2.2; omega)
      · exact (by decide : (5:ℕ) ≠ 6) cell.1
    · have := addr hz; omega
  · intro i hi z
    apply fr.get_eq
    rintro ((hf|hg)|hz)
    · exact (by decide : (6:ℕ) ≠ 4) hf.1
    · have hx := z.isLt
      have ha := ax.isLt
      rcases geo hg with ⟨h,sz|cell⟩|⟨_,sz|cell⟩
      · exact (by decide : (6:ℕ) ≠ 5) sz.1
      · have := cell.2.1; have := cell.2.2; dsimp [lo,k] at *; omega
      · exact (by decide : (6:ℕ) ≠ 5) sz.1
      · have := cell.2.1; have := cell.2.2; dsimp [lo,k] at *; omega
    · have := addr hz; omega
  · rintro i (h|h)
    · have := h.1; omega
    · rcases metadataBuf h with eq|eq <;> omega

end NLAlib.SpectralSubdivision
