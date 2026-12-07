/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LevelSlots
public import NLAlib.Eigensolvers.SpectralSubdivision.Traversal

/-!
# Collecting the successful visits of a level

The scanner consumes a frozen size snapshot. Its proof records the installed
result for each parent while retaining the original center and identity basis for
each unvisited parent. The predicate on an individual result can include its
unitary witness, numerical error and geometric ownership.

## Main results

* `NLAlib.SpectralSubdivision.visitLevel_collects_splits` returns a refined
  partition, installed bases and both child centers for every parent.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- The rank, occupied centers and local matrix installed by one parent. -/
structure ParentResult (K : Type) (k : ℕ) where
  /-- Order of the negative-side child. -/
  rank : ℕ
  /-- Center of the negative-side child, meaningful when occupied. -/
  left : Fin 2 → K
  /-- Center of the positive-side child, meaningful when occupied. -/
  right : Fin 2 → K
  /-- Packed local basis as a word matrix. -/
  basis : Matrix (Fin k) (Fin k) (K × K)

/-- The initial record of a parent before subdivision. -/
def ParentResult.untouched {K : Type} (M : Machine K) (v : Fin 2 → K) (k : ℕ) : ParentResult K k :=
  ⟨k,v,v,Matrix.of fun i j => (if i = j then M.lit 1 else M.lit 0, M.lit 0)⟩

/-- The child centers after a cut along one stored coordinate. -/
def ParentResult.split {K : Type} (M : Machine K) {k : ℕ} (v : Fin 2 → K)
    (ax : Fin 2) (w : K) (r : ℕ) (B : Matrix (Fin k) (Fin k) (K × K)) : ParentResult K k :=
  ⟨r, (fun z => if z = ax then M.sub (v ax) w else v z),
    (fun z => if z = ax then M.add (v ax) w else v z), B⟩

/-- Complex Gaussian sketch length for a cut of prescribed order and rank. -/
def sketchLength (k r : ℕ) : ℕ := if 0 < r * (k - r) then 2 * k * r else 0

/-- Interior cuts draw one complex sketch. Endpoint cuts consume no tape. -/
def ParentResult.draws {K : Type} {k : ℕ} (d : ParentResult K k) : ℕ :=
  sketchLength k d.rank

/-- All currently installed parent results, interpreted in the actual level buffers. -/
structure StoresLevel {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (M : Machine K) (s : Store K) (basis : ℕ) (d : (a : ↥rs.toFinset) → ParentResult K a.val.2)
    : Prop where
  /-- Size slots at every row, including the inactive zeros. -/
  sizes : StoresChildSizes M s rs (fun a => (d a).rank)
  /-- Coordinate words of both occupied children. -/
  centers : StoresChildCenters s rs (fun a => (d a).rank)
    (fun a => (d a).left) (fun a => (d a).right)
  /-- Each local basis and all off-block zeros. -/
  bases : StoresPartitionBasis hp s basis (M.lit 0) (fun a => (d a).basis)

private theorem StoresLevel.below {K : Type} {n B L : ℕ} {rs : List (ℕ × ℕ)}
    {hp : IsRangePartition n rs} {M : Machine K} {s t : Store K}
    {d : (a : ↥rs.toFinset) → ParentResult K a.val.2} (h : StoresLevel hp M s B d)
    (fr : Store.Below L s t) (h6 : 6 < L) (hB : B < L) : StoresLevel hp M t B d where
  sizes a i := ((fr 5 (by omega)).2 _).trans (h.sizes a i)
  centers a := ⟨fun ha z => ((fr 6 h6).2 _).trans ((h.centers a).1 ha z),
    fun ha z => ((fr 6 h6).2 _).trans ((h.centers a).2 ha z)⟩
  bases := ⟨fun a i j z => ((fr B hB).2 _).trans (h.bases.within a i j z),
    fun i j neq z => ((fr B hB).2 _).trans (h.bases.cross i j neq z)⟩

private theorem observe_update {ι : Type*} [DecidableEq ι] {X Y : ι → Type*}
    (f : (i : ι) → X i → Y i) (d : (i : ι) → X i) (a : ι) (v : X a) :
    (fun i => f i (Function.update d a v i)) = Function.update (fun i => f i (d i)) a (f a v) := by
  funext i
  by_cases h : i = a
  · subst i; simp
  · simp [h]

private theorem StoresVisit.collect {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    {n c draws basis : ℕ} {ax : Fin 2} {v : Fin 2 → K} {w : K} (hb : 8 < basis)
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (a : ↥rs.toFinset)
    {r : ℕ} (hr : r ≤ a.val.2) {d : (a : ↥rs.toFinset) → ParentResult K a.val.2}
    (fresh : (d a).rank = a.val.2) (st : StoresLevel hp M m.store basis d)
    {B : Matrix (Fin a.val.2) (Fin a.val.2) (K × K)}
    (visit : StoresVisit I M τ m n a.val.1 a.val.2 c r draws basis ax v w B) :
    let res : ParentResult K a.val.2 := ⟨r,(fun z => if z = ax then M.sub (v ax) w else v z),
      (fun z => if z = ax then M.add (v ax) w else v z),B⟩
    Writes .total I τ visitBlock (Env.frame [n,a.val.1,a.val.2,ax,c]
      [(3,0),(5,0),(6,0),(7,ax),(4,0),(basis,0)])
      (Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf basis)
      (fun out => out.pos = m.pos + draws ∧ out.store.get 4 0 = some (M.lit 0) ∧
        StoresLevel hp M out.store basis (Function.update d a res)) m := by
  intro res
  refine (visit.install hb hp a hr fresh st.sizes st.centers st.bases).mono le_rfl ?_
  intro x _ ⟨px,flag,sz,cent,B⟩
  refine ⟨px,flag, ?_, ?_, ?_⟩
  · simpa only [observe_update (fun (i : ↥rs.toFinset) (p : ParentResult K i.val.2) => p.rank)]
      using sz
  · simpa only [observe_update (fun (i : ↥rs.toFinset) (p : ParentResult K i.val.2) => p.rank),
      observe_update (fun (i : ↥rs.toFinset) (p : ParentResult K i.val.2) => p.left),
      observe_update (fun (i : ↥rs.toFinset) (p : ParentResult K i.val.2) => p.right)] using cent
  · simpa only [observe_update (fun (i : ↥rs.toFinset) (p : ParentResult K i.val.2) => p.basis)]
      using B

private theorem pending_eq_or_zero {n j i : ℕ} (span : ℕ → ℕ) :
    pendingAfter n span j i = span i ∨ pendingAfter n span j i = 0 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    change (if _ then 0 else pendingAfter n span j i) = span i ∨
      (if _ then 0 else pendingAfter n span j i) = 0
    split
    · exact Or.inr rfl
    · exact ih

private theorem draws_update {K : Type} {rs : List (ℕ × ℕ)}
    (d : (a : ↥rs.toFinset) → ParentResult K a.val.2) (a : ↥rs.toFinset)
    (next : ParentResult K a.val.2) (fresh : (d a).rank = a.val.2) :
    (∑ i, (Function.update d a next i).draws) = (∑ i, (d i).draws) + next.draws := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ← Finset.sum_erase_add _ (fun i => (d i).draws) (Finset.mem_univ a),
    Function.update_self]
  have hz : (d a).draws = 0 := by simp [ParentResult.draws, sketchLength, fresh]
  rw [hz, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Pending nonscalar parents retain their initial records, and completed parents meet the
specified local postcondition. -/
def ProcessedParents {K : Type} {rs : List (ℕ × ℕ)} (pending : ℕ → ℕ)
    (orig d : (a : ↥rs.toFinset) → ParentResult K a.val.2)
    (good : (a : ↥rs.toFinset) → ParentResult K a.val.2 → Prop) :=
  ∀ a, if 1 < pending a.val.1 then d a = orig a else good a (d a)

/-- Sketch words consumed before a scan index when each completed parent has its
prescribed rank. The size snapshot and tie rule fix this position from the level input. -/
def scanWordsBefore {rs : List (ℕ × ℕ)} (n : ℕ) (span : ℕ → ℕ) (rank : ↥rs.toFinset → ℕ)
    (j : ℕ) : ℕ :=
  ∑ a : ↥rs.toFinset, if 1 < pendingAfter n span j a.val.1 then 0 else sketchLength a.val.2 (rank a)

/-- On every successful prefix, the actual position obtained by adding the parent draw
counts coincides with the position computed from the exact split ranks. -/
theorem ProcessedParents.draws_eq {K : Type} {rs : List (ℕ × ℕ)} {M : Machine K} {n j : ℕ}
    {span : ℕ → ℕ} {rank : ↥rs.toFinset → ℕ} (v : ↥rs.toFinset → Fin 2 → K)
    {d : (a : ↥rs.toFinset) → ParentResult K a.val.2} {good}
    (known : ∀ a (z : ParentResult K a.val.2), good a z → z.rank = rank a)
    (pr : ProcessedParents (pendingAfter n span j)
      (fun a => ParentResult.untouched M (v a) a.val.2) d good) :
    (∑ a, (d a).draws) = scanWordsBefore n span rank j := by
  apply Finset.sum_congr rfl
  intro a _
  by_cases pending : 1 < pendingAfter n span j a.val.1
  · have same := pr a
    rw [if_pos pending] at same ⊢
    simp [same,ParentResult.untouched,ParentResult.draws,sketchLength]
  · have ok := pr a
    rw [if_neg pending] at ok ⊢
    exact congrArg (sketchLength a.val.2) (known a _ ok)

private theorem processed_after {K : Type} {rs : List (ℕ × ℕ)} {n j : ℕ} {span : ℕ → ℕ}
    (slot : ∀ a ∈ rs, span a.1 = a.2) (a : ↥rs.toFinset)
    (selected : a.val.1 = (largestPending (pendingAfter n span j) n).2)
    (big : 1 < (largestPending (pendingAfter n span j) n).1)
    {orig d : (a : ↥rs.toFinset) → ParentResult K a.val.2}
    {good : (a : ↥rs.toFinset) → ParentResult K a.val.2 → Prop}
    (old : ProcessedParents (pendingAfter n span j) orig d good) (res : ParentResult K a.val.2)
    (ok : good a res) :
    ProcessedParents (pendingAfter n span (j+1)) orig (Function.update d a res) good := by
  intro i
  by_cases e : i = a
  · subst i
    simpa only [pendingAfter, selected, lt_trans Nat.zero_lt_one big, and_self, if_true,
      (show ¬ (1:ℕ) < 0 by decide), if_false, Function.update_self] using ok
  · have ne : i.val.1 ≠ (largestPending (pendingAfter n span j) n).2 := by
      intro he
      have fst := he.trans selected.symm
      apply e
      apply Subtype.ext
      exact Prod.ext fst (by rw [← slot _ (List.mem_toFinset.mp i.property),
        ← slot _ (List.mem_toFinset.mp a.property),fst])
    simpa only [pendingAfter, ne, and_false, if_false, Function.update_of_ne e] using old i

/-- On a tape where each selected parent has a good native visit, the largest-first scan
returns good results for the entire partition. The tape advance is the sum of the actual
sketch sizes and the size, center and basis buffers jointly encode the returned results.
The auxiliary store predicate carries read-only matrix, shift and capacity information. -/
theorem visitLevel_collects_splits {K : Type} [Inhabited K] {M : Machine K} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    (hL : IsIndexLit M I) (hNat : IsToNat dec I) (hCmp : IsCmp dec I) (hCopy : IsIndexCopy I)
    (hz : dec (M.lit 0) = 0) {n c basis : ℕ} (hn : 0 < n) (hnat : IsExactNatLit dec M n)
    (hb : 8 < basis) (hl : basis < m.store.length) (ax : Fin 2) (w : K)
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (span : ℕ → ℕ)
    (slot : ∀ a ∈ rs, span a.1 = a.2) (used : ∀ i < n, 0 < span i → (i, span i) ∈ rs)
    (size : ∀ i < n, ∃ v, m.store.get 5 i = some v ∧ dec v = span i)
    (v : ↥rs.toFinset → Fin 2 → K)
    (good : (a : ↥rs.toFinset) → ParentResult K a.val.2 → Prop)
    (aux : Store K → Prop) (initAux : aux m.store)
    (keep : ∀ {s t}, Store.Below m.store.length s t → aux s → aux t)
    (frameAux : ∀ {s t}, Store.EqOff
      (Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf basis) s t → aux s → aux t)
    (flag : m.store.get 4 0 = some (M.lit 0)) :
    let orig := fun a : ↥rs.toFinset => ParentResult.untouched M (v a) a.val.2
    StoresLevel hp M m.store basis orig → (∀ a, a.val.2 ≤ 1 → good a (orig a)) →
    (∀ j < n, ∀ (x : Mem K) (a : ↥rs.toFinset) d,
      (a.val.2,a.val.1) = largestPending (pendingAfter n span j) n →
      StoresLevel hp M x.store basis d → ProcessedParents (pendingAfter n span j) orig d good →
      x.pos = m.pos + ∑ i, (d i).draws → 1 < a.val.2 → aux x.store →
      x.store.get 4 0 = some (M.lit 0) →
      (∀ z : Fin 2, x.store.get 6 (2*a.val.1+z) = some (v a z)) →
      ∃ r B, r ≤ a.val.2 ∧ good a (ParentResult.split M (v a) ax w r B) ∧
        StoresVisit I M τ x n a.val.1 a.val.2 c r (ParentResult.split M (v a) ax w r B).draws
          basis ax (v a) w B) →
    Writes .total I τ visitLevel (Env.frame [n,ax,c] [(3,0),(5,0),(6,0),(7,ax),(4,0),(basis,0)])
      (Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf basis)
      (fun out => ∃ d, StoresLevel hp M out.store basis d ∧ (∀ a, good a (d a)) ∧
        out.pos = m.pos + ∑ a, (d a).draws ∧ out.store.get 4 0 = some (M.lit 0) ∧
        aux out.store) m := by
  classical
  intro orig installed small visit
  let F := Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf basis
  let P := fun j (x : Mem K) => ∃ d, StoresLevel hp M x.store basis d ∧
    ProcessedParents (pendingAfter n span j) orig d good ∧ x.pos = m.pos + ∑ a, (d a).draws ∧
    x.store.get 4 0 = some (M.lit 0) ∧ aux x.store
  have valid (a : ↥rs.toFinset) := hp.2.1 _ (List.mem_toFinset.mp a.property)
  have first : P 0 m := by
    refine ⟨orig,installed,fun a => ?_,
      by simp [orig, ParentResult.untouched, ParentResult.draws, sketchLength],flag,initAux⟩
    rw [pendingAfter,slot _ (List.mem_toFinset.mp a.property)]
    split <;> first | rfl | exact small a (by omega)
  have visible : ∀ b i, F b i → b < m.store.length := by
    rintro b i (((h|h)|h)|h) <;> change b = _ at h <;> omega
  refine (visitLevel_writes_of_blocks (F := F) hL hNat hCmp hCopy hz hnat (by room)
    hp span slot used (by simpa only [Nat.zero_add] using size) visible P first ?_ ?_ ?_ ?_).mono
    le_rfl ?_
  · rintro j s t pos below ⟨d,st,pr,px,fl,A⟩
    exact ⟨d,st.below below (by omega) hl,pr,px,((below 4 (by omega)).2 0).trans fl,keep below A⟩
  · rintro j _ x ⟨_,_,_,_,fl,_⟩
    exact ⟨_,fl,hz⟩
  · rintro j _ x ⟨d,st,pr,px,fl,A⟩ hsmall
    refine ⟨d,st,fun i => ?_,px,fl,A⟩
    have h := ((largestPending_spec (pendingAfter n span j) hn).2.2 i.val.1 (by
      have := valid i; omega)).1.trans hsmall
    have h' : pendingAfter n span (j+1) i.val.1 ≤ 1 := by
      change (if _ then 0 else pendingAfter n span j i.val.1) ≤ 1
      split <;> omega
    rw [if_neg (by omega)]
    simpa only [if_neg (by omega : ¬1 < pendingAfter n span j i.val.1)] using pr i
  · rintro j hj x ⟨d,st,pr,px,fl,A⟩ pick big
    obtain ⟨hlo, hv, _⟩ := largestPending_spec (pendingAfter n span j) hn
    change pendingAfter n span j pick.2 = pick.1 at hv
    have hspan : span pick.2 = pick.1 := by
      rcases pending_eq_or_zero (j := j) (n := n) (i := pick.2) span with h|h <;> omega
    let a : ↥rs.toFinset := ⟨(pick.2,pick.1),List.mem_toFinset.mpr (by
      rw [← hspan]; exact used _ hlo (by omega))⟩
    have selected : 1 < pendingAfter n span j a.val.1 := by
      change 1 < pendingAfter n span j pick.2
      omega
    have fresh : d a = orig a := by simpa only [if_pos selected] using pr a
    have freshRank : (d a).rank = a.val.2 := by rw [fresh]; rfl
    obtain ⟨r,B,hr,ok,call⟩ := visit j hj x a d rfl st pr px big A fl (fun z => by
      have pos : 0 < (d a).rank := by rw [freshRank]; exact (valid a).1
      simpa only [fresh,orig,ParentResult.untouched] using (st.centers a).1 pos z)
    let res := ParentResult.split M (v a) ax w r B
    refine (call.collect hb hp a hr freshRank st).mono le_rfl ?_
    rintro y fy ⟨py,ff,stored⟩
    exact ⟨Function.update d a res,stored,processed_after slot a rfl big pr res ok,
      by rw [draws_update d a res freshRank, ← Nat.add_assoc, ← px]; exact py,ff,frameAux fy A⟩
  · rintro x _ ⟨d,st,pr,px,fl,A⟩
    refine ⟨d,st,fun a => ?_,px,fl,A⟩
    have h := (pendingAfter_cap_and_exhaustion span (sum_span_of_partition hp span slot used).le).2
      a.val.1 (by have := valid a; omega)
    simpa only [h,(show ¬ (1:ℕ) < 0 by decide),if_false] using pr a

end NLAlib.SpectralSubdivision
