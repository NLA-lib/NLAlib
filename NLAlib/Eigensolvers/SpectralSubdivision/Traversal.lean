/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Work
public import NLAlib.Ops.Logic.IndexLiteral
public import NLAlib.Ops.Logic.Step
public import NLAlib.Ops.Logic.Allocation
public import NLAlib.Matrix.QRIteration.DeflationRanges

/-!
# The largest-block scan in subdivision

At each visit the pending array contains the lengths of unvisited parents. The scan keeps
the last slot attaining the largest length. Clearing this slot removes precisely one
parent, regardless of which children were written into the separate size array.

## Main results

* `NLAlib.SpectralSubdivision.largestPending_spec` identifies the order and start selected
  on a nonempty prefix.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Best size and starting slot after reading the first `t` pending entries. Ties update
the start slot to the later candidate. -/
def largestPending (span : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let previous := largestPending span t
    if previous.1 ≤ span t then (span t, t) else previous

/-- The scan returns a largest entry in its prefix. Among equal entries it returns the
last slot. -/
theorem largestPending_spec (span : ℕ → ℕ) {t : ℕ} (ht : 0 < t) :
    let a := largestPending span t
    a.2 < t ∧ span a.2 = a.1 ∧ ∀ i < t, span i ≤ a.1 ∧ (span i = a.1 → i ≤ a.2) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : (largestPending span t).1 ≤ span t
    · simp only [largestPending, if_pos h]
      refine ⟨by omega, trivial, fun i hi => ⟨?_, fun _ => by omega⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
      · exact ((ih (by omega)).2.2 i hi).1.trans h
      · exact le_rfl
    · simp only [largestPending, if_neg h]
      have ht₀ : 0 < t := by
        by_contra! hz
        obtain rfl : t = 0 := by omega
        simp [largestPending] at h
      obtain ⟨hstart, hval, hmax⟩ := ih ht₀
      refine ⟨by omega, hval, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
      · exact hmax i hi
      · exact ⟨by omega, fun he => False.elim (h he.ge)⟩

/-- Exact state of a pending snapshot after a given number of largest-first visits.
A zero maximum leaves all slots alone. A positive maximum clears its starting slot. -/
def pendingAfter (n : ℕ) (span : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => span
  | j + 1 =>
    let before := pendingAfter n span j
    let a := largestPending before n
    fun i => if 0 < a.1 ∧ i = a.2 then 0 else before i

/-- The successive visits satisfy the interpreter's shrinking cap, and after `n` visits
no positive slot remains. The only size assumption is that the original parent lengths
sum to at most the matrix order. -/
theorem pendingAfter_cap_and_exhaustion {n : ℕ} (span : ℕ → ℕ)
    (htotal : ∑ i ∈ Finset.range n, span i ≤ n) :
    (∀ j, (largestPending (pendingAfter n span j) n).1 ≤ n / (j + 1)) ∧
    (∀ i < n, pendingAfter n span n i = 0) := by
  classical
  rcases n with _ | n
  · simp [largestPending]
  let N := n+1
  let s := pendingAfter N span
  let top := fun j => largestPending (s j) N
  let mass := fun j => ∑ i ∈ Finset.range N, s j i
  let used := fun j => ((Finset.range N).filter fun i => 0 < s j i).card
  have hs (j) := largestPending_spec (s j) (t := N) (by omega)
  have cleared (j i) : s (j + 1) i =
      if 0 < (top j).1 ∧ i = (top j).2 then 0 else s j i := rfl
  have le_prev (j i) : s (j + 1) i ≤ s j i := by rw [cleared]; split <;> omega
  have decr (j) : (top (j + 1)).1 ≤ (top j).1 := by
    rw [← (hs (j + 1)).2.1]
    exact (le_prev j _).trans ((hs j).2.2 _ (hs (j + 1)).1).1
  have hmass (j) : mass (j + 1) + (top j).1 = mass j := by
    let a := (top j).2
    have ha : a ∈ Finset.range N := Finset.mem_range.mpr (hs j).1
    have hzero : s (j + 1) a = 0 := by
      rw [cleared]; split
      · rfl
      · have hh := (hs j).2.1
        change s j a = (top j).1 at hh
        rename_i h
        have hn : ¬0 < (top j).1 := fun hh => h ⟨hh, rfl⟩
        omega
    have hoff : ∀ i ∈ (Finset.range N).erase a, s (j + 1) i = s j i := by
      intro i hi
      rw [cleared, if_neg (fun h => (Finset.ne_of_mem_erase hi) h.2)]
    unfold mass
    rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ (s j) ha,
      hzero, add_zero, Finset.sum_congr rfl hoff, (hs j).2.1]
  have budget (j) : j * (top j).1 + mass j ≤ N := by
    induction j with
    | zero => simpa [s, mass, pendingAfter] using htotal
    | succ j ih =>
      have hm := Nat.mul_le_mul_left (j + 1) (decr j)
      simp only [Nat.succ_mul] at hm
      have h := hmass j
      rw [Nat.succ_mul]
      omega
  have hcard (j) (hp : 0 < (top j).1) : used (j + 1) + 1 = used j := by
    let a := (top j).2
    let active := (Finset.range N).filter fun i => 0 < s j i
    have ha : a ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs j).1,
      ((hs j).2.1.symm ▸ hp)⟩
    have heq : (Finset.range N).filter (fun i => 0 < s (j + 1) i) = active.erase a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, active, cleared, hp, true_and]
      change (_ ∧ 0 < (if i = a then 0 else s j i)) ↔ i ≠ a ∧ _
      by_cases h : i = a <;> simp [h]
    exact (congrArg (· + 1) (congrArg Finset.card heq)).trans (Finset.card_erase_add_one ha)
  have count (j) (hp : 0 < (top j).1) : j + used j ≤ N := by
    induction j with
    | zero =>
      simpa [used] using (Finset.card_filter_le (s := Finset.range N) (fun i => 0 < s 0 i))
    | succ j ih =>
      have hp' := hp.trans_le (decr j)
      have := ih hp'
      have := hcard j hp'
      omega
  constructor
  · intro j
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have h := budget j
    have hm := hmass j
    change (top j).1 * (j + 1) ≤ N
    rw [Nat.mul_succ, Nat.mul_comm _ j]
    omega
  · intro i hi
    by_contra! hp
    have hi' : i ∈ (Finset.range N).filter (fun i => 0 < s N i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, Nat.pos_of_ne_zero hp⟩
    have hpos : 0 < used N := Finset.card_pos.mpr ⟨i, hi'⟩
    have h := count N ((Nat.pos_of_ne_zero hp).trans_le ((hs N).2.2 i hi).1)
    omega

/-- Occupied starts of a range partition represent exactly the full matrix order in the
pending size array. -/
theorem sum_span_of_partition {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (span : ℕ → ℕ) (hslot : ∀ a ∈ rs, span a.1 = a.2)
    (hused : ∀ j < n, 0 < span j → (j, span j) ∈ rs) :
    ∑ j ∈ Finset.range n, span j = n := by
  let part := fun j => Finset.Ico j (j + span j)
  have disj : (Finset.range n : Set ℕ).PairwiseDisjoint part := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hki
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hkj
    have h := hp.disjoint (hused i (Finset.mem_range.mp hi) (by omega))
      (hused j (Finset.mem_range.mp hj) (by omega)) (fun he => hne (congrArg Prod.fst he))
    rcases h with h | h <;> dsimp only at h <;> omega
  have cover : (Finset.range n).biUnion part = Finset.range n := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, part, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, hjk, hkj⟩
      have h := (hp.2.1 _ (hused j hj (by omega))).2
      exact hkj.trans_le h
    · intro hk
      obtain ⟨a, ⟨ha, hlo, hhi⟩, _⟩ := hp.2.2 k hk
      exact ⟨a.1, hlo.trans_lt hk, hlo, (hslot a ha).symm ▸ hhi⟩
  have h := Finset.card_biUnion disj
  simpa [cover, part] using h.symm

/-- The caller's visible store after clearing the selected positive slot in the snapshot. -/
def clearPending {K : Type} (s : Store K) (p a : ℕ × ℕ) (zero : K) : Store K :=
  if 0 < a.1 then s.upd p.1 (p.2 + a.2) zero else s

private theorem largestPending_size_le {n j : ℕ} (span : ℕ → ℕ)
    (hfit : ∀ i < n, i + span i ≤ n) (hj : j ≤ n) : (largestPending span j).1 ≤ n := by
  rcases j with _ | j
  · exact Nat.zero_le _
  · obtain ⟨hlt, he, _⟩ := largestPending_spec span (t := j+1) (by omega)
    have := hfit _ (hlt.trans_le hj)
    omega

private theorem largestPending_start_bounds {n : ℕ} (span : ℕ → ℕ)
    (fit : ∀ i < n, i + span i ≤ n) (pos : 0 < (largestPending span n).1) :
    let a := largestPending span n
    a.2 < n ∧ a.2 ≤ n - a.1 := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ n =>
    obtain ⟨hlt, eq, _⟩ := largestPending_spec span (Nat.succ_pos n)
    have room := fit _ hlt
    rw [eq] at room
    exact ⟨hlt, Nat.le_sub_of_add_le room⟩

private theorem below_clearPending {K : Type} {initial before after : Store K}
    {limit : ℕ} {p a : ℕ × ℕ} {zero : K} (hp : 0 < a.1) (old : Store.Below limit initial before)
    (room : p.2 + a.2 < initial.len p.1)
    (written : Store.EqOff (Store.inBlock p.1 (p.2 + a.2) 1) before after)
    (word : after.get p.1 (p.2 + a.2) = some zero) :
    Store.Below limit (clearPending initial p a zero) after := by
  intro b hb
  simp only [clearPending, if_pos hp, Store.len_upd]
  refine ⟨(written.len_eq _).trans (old _ hb).1, fun i => ?_⟩
  by_cases h : b = p.1 ∧ i = p.2 + a.2
  · obtain ⟨rfl,rfl⟩ := h
    rwa [Store.get_upd_self room]
  · rw [Store.get_upd_of_ne (not_and_or.mp h)]
    exact (written.get_eq fun hw => h ⟨hw.1, by have := hw.2.1; have := hw.2.2; omega⟩).trans
      ((old _ hb).2 _)

/-- Execute the largest-block scan, the two bounded index reads, and removal from the
snapshot. The callback only has to establish the requested postcondition for the selected
nonscalar parent. Empty and scalar slots make no callback. -/
theorem visitRank_writes {K : Type} {M : Machine K} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    (hL : IsIndexLit M I) (hNat : IsToNat dec I) (hCmp : IsCmp dec I)
    {n axis steps cap : ℕ} (hnat : IsExactNatLit dec M n)
    {s size cell shift bad basis p : ℕ × ℕ} (hl : m.Live [s, size, cell, shift, bad, basis, p])
    (hpb : p.1 ≠ bad.1) {flag : K} (hbad : m.store.get bad.1 bad.2 = some flag)
    (hf : dec flag = 0) (span : ℕ → ℕ) (hfit : ∀ j < n, j + span j ≤ n)
    (hspan : ∀ j < n, ∃ v, m.store.get p.1 (p.2 + j) = some v ∧ dec v = span j)
    {F : Fp} {P : Mem K → Prop} (hF : Store.inBlock p.1 p.2 n ≤ F)
    (hkeep : ∀ {s s' : Store K} {pos : ℕ}, Store.Below m.store.length s s' →
      P ⟨s, pos⟩ → P ⟨s', pos⟩) :
    let a := largestPending span n
    let visible := clearPending m.store p a (M.lit 0)
    a.1 ≤ cap →
    (∀ x : Mem K, x.store.length = m.store.length + 2 → x.pos = m.pos →
      Store.Below m.store.length visible x.store → a.1 ≤ 1 → P x) →
    (∀ x : Mem K, x.store.length = m.store.length + 2 → x.pos = m.pos →
      Store.Below m.store.length visible x.store → 1 < a.1 →
      Writes .total I τ visitBlock (Env.frame [n, a.2, a.1, axis, steps]
        [s, size, cell, shift, bad, basis]) (F ⊔ Fp.above m.store.length) P x) →
    Writes .total I τ visitRank (Env.frame [n, axis, steps, cap]
      [s, size, cell, shift, bad, basis, p]) F P m := by
  intro a visible hcap hskip hvisit
  have hsL := hl s (by simp)
  have hsizeL := hl size (by simp)
  have hcellL := hl cell (by simp)
  have hshiftL := hl shift (by simp)
  have hbadL := hl bad (by simp)
  have hbasisL := hl basis (by simp)
  have hpL := hl p (by simp)
  have size_le {j} (hj : j ≤ n) := largestPending_size_le span hfit hj
  refine writes_allocs_preserving_post (lens := [.const 1, .const 1]) (ns := [1,1]) rfl
    hkeep ?_
  intro st hlen hcaps old
  change st.length = m.store.length + 2 at hlen
  have hbest := hcaps 0 (by decide)
  have hstart := hcaps 1 (by decide)
  change st.len m.store.length = 1 at hbest
  change st.len (m.store.length+1) = 1 at hstart
  let G := Fp.above m.store.length
  refine (writes_indexLit hL rfl rfl (by room)).seq_le (by fp_sub) ?_
  intro m₁ f₁ ⟨p₁, v₁⟩
  refine (writes_indexLit hL rfl rfl (by room)).seq_le (by fp_sub) ?_
  intro m₂ f₂ ⟨p₂, v₂⟩
  let pred := fun i (x : Mem K) => x.pos = m.pos ∧
    x.store.get m.store.length 0 = some (M.lit ((largestPending span i).1 : ℚ)) ∧
    x.store.get (m.store.length+1) 0 = some (M.lit ((largestPending span i).2 : ℚ))
  have hinit : pred 0 m₂ := ⟨p₂.trans p₁, by kept, v₂⟩
  have old₂ : Store.Below m.store.length m.store m₂.store :=
    (old.trans (f₁.below_of_above (fun _ _ h => h.1.ge))).trans
      (f₂.below_of_above (fun _ _ h => by have := h.1; dsimp only at this; omega))
  refine (writes_loop rfl (fun _ => G) (fun _ _ => le_rfl) pred hinit ?_).seq_le le_sup_right ?_
  · intro i hi x fr ⟨px, best, start⟩
    obtain ⟨v, hv, hval⟩ := hspan i hi
    have old' := old₂.trans (fr.below_of_above (fun _ _ h => h))
    have hv' := ((old' _ hpL).2 _).trans hv
    refine writes_bindIdx_of_decode_nat hNat rfl rfl hv' hval (by have := hfit i hi; omega) ?_
    refine writes_bindIdx_of_decode_nat hNat rfl rfl best (hnat _ (size_le hi.le))
      (size_le hi.le) ?_
    refine writes_ifZero (n := (largestPending span i).1 - span i) rfl ?_
    by_cases hit : (largestPending span i).1 ≤ span i
    · simp only [Nat.sub_eq_zero_of_le hit, if_true]
      refine (writes_indexLit hL rfl rfl (by room)).seq_le (by dsimp [G]; fp_sub) ?_
      intro y fy ⟨py, vy⟩
      refine (writes_indexLit hL rfl rfl (by room)).mono (by dsimp [G]; fp_sub) ?_
      intro w fw ⟨pw, vw⟩
      simp only [pred, largestPending, if_pos hit]
      exact ⟨pw.trans (py.trans px), by kept, vw⟩
    · rw [if_neg (fun h => hit (Nat.sub_eq_zero_iff_le.mp h))]
      simpa only [pred, largestPending, if_neg hit] using And.intro px (And.intro best start)
  · intro x fr ⟨px, best, start⟩
    have ox := old₂.trans (fr.below_of_above (fun _ _ h => h))
    have lx : x.store.length = m.store.length + 2 := by room
    refine writes_bindIdx_of_decode_nat (n := a.1) (B := cap) hNat rfl rfl best
      (hnat _ (size_le le_rfl)) hcap ?_
    refine writes_ifPos (n := a.1) rfl ?_
    by_cases hp : 0 < a.1
    · rw [if_pos hp]
      obtain ⟨ha, fits⟩ := largestPending_start_bounds span hfit hp
      refine writes_bindIdx_of_decode_nat (n := a.2) (B := n - a.1) hNat rfl rfl start
        (hnat _ ha.le) fits ?_
      obtain ⟨val, hget, _⟩ := hspan a.2 ha
      have hc := Store.lt_len_of_get hget
      refine (writes_indexLit hL rfl rfl (by rw [(ox _ hpL).1]; exact hc)).seq_le ?_ ?_
      · apply le_trans _ (hF.trans le_sup_left)
        exact Fp.inBlock_le_inBlock (by omega) (by have := (show a.2 < n from ha); omega)
      intro y fy ⟨py, vy⟩
      have oy : Store.Below m.store.length visible y.store := below_clearPending hp ox hc fy vy
      have ly := fy.length_eq.trans lx
      refine writes_ifPos (n := a.1 - 1) rfl ?_
      by_cases hbig : 1 < a.1
      · rw [if_pos (by omega)]
        have hb' := ((oy _ hbadL).2 _).trans (by
          simpa only [visible, clearPending, if_pos hp,
            Store.get_upd_of_ne (Or.inl hpb.symm)] using hbad)
        refine writes_ite rfl rfl (hCmp.test_isZero hb') ?_
        simp only [hf, decide_true, if_true]
        exact (hvisit y ly (py.trans px) oy hbig).in_frame rfl rfl (by room)
      · rw [if_neg (by omega)]; exact hskip y ly (py.trans px) oy (by omega)
    · rw [if_neg hp]
      exact hskip x lx px (by simpa only [visible, clearPending, if_neg hp] using ox) (by omega)

private theorem pendingAfter_fits {n : ℕ} (span : ℕ → ℕ) (fits : ∀ i < n, i + span i ≤ n)
    (j i : ℕ) (hi : i < n) : i + pendingAfter n span j i ≤ n := by
  induction j with
  | zero => exact fits i hi
  | succ j ih => simp only [pendingAfter]; split <;> omega

private theorem clearPending_decodes {K : Type} {dec : K → ℝ} {zero : K} (hz : dec zero = 0)
    {n p j : ℕ} (span : ℕ → ℕ) {st : Store K}
    (hy : ∀ i < n, ∃ w, st.get p i = some w ∧ dec w = pendingAfter n span j i) :
    let parent := largestPending (pendingAfter n span j) n
    let after := clearPending st (p, 0) parent zero
    ∀ i < n, ∃ w, after.get p i = some w ∧ dec w = pendingAfter n span (j + 1) i := by
  intro parent after i hi
  obtain ⟨w, hread, hd⟩ := hy i hi
  change ∃ w, after.get p i = some w ∧
    dec w = if 0 < (parent).1 ∧ i = (parent).2 then 0 else pendingAfter n span j i
  by_cases h : 0 < (parent).1
  · by_cases he : i = (parent).2
    · subst i
      refine ⟨zero, ?_, by simpa [h] using hz⟩
      simpa only [after, clearPending, if_pos h, Nat.zero_add] using
        Store.get_upd_self (Store.lt_len_of_get hread) (zero)
    · refine ⟨w, ?_, by simpa [he] using hd⟩
      simpa only [after, clearPending, if_pos h, Nat.zero_add, Store.get_upd_of_ne (Or.inr he)]
        using hread
  · exact ⟨w, by simpa [after, clearPending, h] using hread, by simpa [h] using hd⟩

private theorem below_pending_buffer {K : Type} (st : Store K) (p : ℕ) (a : ℕ × ℕ) (zero : K) :
    Store.Below p st (clearPending st (p, 0) a zero) := by
  intro b hb
  by_cases h : 0 < a.1
  · exact ⟨by simp [clearPending,h], fun i => by
      simp [clearPending,h,Store.get_upd_of_ne (Or.inl hb.ne)]⟩
  · simp [clearPending,h]

/-- Processing a level from its initial range partition reduces to a call on each
selected nonscalar parent. The invariant may depend on the tape position. The native
snapshot, index conversions, shrinking caps and cleanup are discharged here. -/
theorem visitLevel_writes_of_blocks {K : Type} [Inhabited K] {M : Machine K} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    (hL : IsIndexLit M I) (hNat : IsToNat dec I) (hCmp : IsCmp dec I) (hCopy : IsIndexCopy I)
    (hz : dec (M.lit 0) = 0) {n axis steps : ℕ} (hnat : IsExactNatLit dec M n)
    {s size cell shift bad basis : ℕ × ℕ} (hl : m.Live [s, size, cell, shift, bad, basis])
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (span : ℕ → ℕ)
    (hslot : ∀ a ∈ rs, span a.1 = a.2) (hused : ∀ j < n, 0 < span j → (j, span j) ∈ rs)
    (hspan : ∀ j < n, ∃ v, m.store.get size.1 (size.2 + j) = some v ∧ dec v = span j)
    {F : Fp} (hfoot : ∀ b i, F b i → b < m.store.length)
    (P : ℕ → Mem K → Prop) (hinit : P 0 m)
    (hstable : ∀ j {s s' : Store K} {pos : ℕ}, Store.Below m.store.length s s' →
      P j ⟨s, pos⟩ → P j ⟨s', pos⟩)
    (hflag : ∀ j < n, ∀ x, P j x → ∃ v, x.store.get bad.1 bad.2 = some v ∧ dec v = 0)
    (hskip : ∀ j < n, ∀ x, P j x → (largestPending (pendingAfter n span j) n).1 ≤ 1 →
      P (j + 1) x)
    (hvisit : ∀ j < n, ∀ x, P j x →
      let a := largestPending (pendingAfter n span j) n
      1 < a.1 → Writes .total I τ visitBlock (Env.frame [n, a.2, a.1, axis, steps]
        [s, size, cell, shift, bad, basis]) F (P (j + 1)) x) :
    Writes .total I τ visitLevel (Env.frame [n, axis, steps] [s, size, cell, shift, bad, basis])
      F (P n) m := by
  classical
  have hsL := hl s (by simp)
  have hsizeL := hl size (by simp)
  have hcellL := hl cell (by simp)
  have hshiftL := hl shift (by simp)
  have hbadL := hl bad (by simp)
  have hbasisL := hl basis (by simp)
  let rem := pendingAfter n span
  let parent := fun j => largestPending (rem j) n
  have caps := (pendingAfter_cap_and_exhaustion span
    (sum_span_of_partition hp span hslot hused).le).1
  have fit := pendingAfter_fits (n := n) span (fun i hi => by
    by_cases h : span i = 0
    · simpa [h] using hi.le
    · exact (hp.2.1 _ (hused i hi (Nat.pos_of_ne_zero h))).2)
  let word := fun i => (m.store.get size.1 (size.2+i)).getD default
  have hw (i) (hi : i < n) : m.store.get size.1 (size.2+i) = some (word i) ∧
      dec (word i) = span i := by
    obtain ⟨w, hr, hd⟩ := hspan i hi
    simpa [word, hr] using hd
  let p := m.store.length
  refine writes_allocs_preserving_post (lens := [.var 0]) (ns := [n]) rfl (hstable n) ?_
  intro st hl' hcap old
  have cp := hcap 0 (by simp)
  change st.len p = n at cp
  change st.length = p+1 at hl'
  let base := Env.frame [n,axis,steps] [s,size,cell,shift,bad,basis]
  refine (writes_fill (ρ := ⟨base.idx, base.buf ++ [p]⟩) (m := ⟨st,m.pos⟩)
    (n := .var 0) (b := p) (o := 0) (N := n) rfl word (fun _ => m.pos) rfl ?_).seq_le
    (by dsimp [p]; fp_sub) ?_
  · intro i hi x fr _ px
    have o := old.trans (fr.below_of_above (fun _ _ h => h.1.ge))
    have hg := ((o _ hsizeL).2 _).trans (hw i hi).1
    exact (writes_call_un hCopy rfl rfl trivial hg rfl (by
      change i < x.store.len p
      rwa [fr.len_eq, cp])).mono (by simp) fun _ _ ⟨pp, hv⟩ =>
        ⟨by simpa only [Nat.zero_add] using hv, pp.trans px⟩
  intro x fx ⟨hx, px⟩
  let inv := fun j (v : Mem K) => P j v ∧
    ∀ i < n, ∃ w, v.store.get p i = some w ∧ dec w = rem j i
  let G := F ⊔ Fp.above p
  have ox := old.trans (fx.below_of_above (fun _ _ h => h.1.ge))
  have p₀ : P 0 x := by
    obtain ⟨sx, pos⟩ := x
    dsimp only at px; subst pos
    exact hstable 0 ox hinit
  refine (writes_loop rfl (fun _ => G) (fun _ _ => le_rfl) inv
    ⟨p₀, fun i hi => ⟨word i, by simpa only [Nat.zero_add] using hx i hi, (hw i hi).2⟩⟩ ?_).mono
    le_rfl fun _ _ h => h.1
  intro j hj y fy ⟨py, hy⟩
  obtain ⟨flag, hf, hf₀⟩ := hflag j hj y py
  have ly : y.store.length = p+1 := by room
  let after := clearPending y.store (p,0) (parent j) (M.lit 0)
  have later := clearPending_decodes hz span hy
  have oldAt (v : Mem K) (pv : v.pos = y.pos) (ov : Store.Below y.store.length after v.store) :
      P j v := by
    have h₁ := below_pending_buffer y.store p (parent j) (M.lit 0)
    obtain ⟨sv, pos⟩ := v
    dsimp only at pv; subst pos
    exact hstable j (h₁.trans (ov.mono (by omega))) py
  have slots (v : Mem K) (ov : Store.Below y.store.length after v.store) (i) (hi : i < n) :
      ∃ w, v.store.get p i = some w ∧ dec w = rem (j + 1) i := by
    obtain ⟨w, hw, hd⟩ := later i hi
    exact ⟨w, ((ov p (by omega)).2 _).trans hw, hd⟩
  refine (visitRank_writes (p := (p,0)) hL hNat hCmp hnat (by room [p]) (by dsimp; omega)
    hf hf₀ (rem j) (fit j) (by simpa only [Nat.zero_add] using hy) (F := G) (P := inv (j + 1))
    (by dsimp [G,p]; fp_sub) ?_ (caps j) ?_ ?_).in_frame rfl rfl (by room [p])
  · intro v w pos hv ⟨hP, hs⟩
    refine ⟨hstable _ (hv.mono (by dsimp [p] at ly; omega)) hP, fun i hi => ?_⟩
    obtain ⟨u, hu, hd⟩ := hs i hi
    exact ⟨u, ((hv p (by omega)).2 i).trans hu, hd⟩
  · intro v _ pv ov ha
    exact ⟨hskip j hj v (oldAt v pv ov) ha, slots v ov⟩
  · intro v _ pv ov ha
    refine (hvisit j hj v (oldAt v pv ov) ha).mono (le_sup_left.trans le_sup_left) ?_
    intro w f hP
    refine ⟨hP, fun i hi => ?_⟩
    obtain ⟨u, hu, hd⟩ := slots v ov i hi
    exact ⟨u, (f.get_eq (fun h => (Nat.lt_irrefl p) (hfoot _ _ h))).trans hu, hd⟩

end NLAlib.SpectralSubdivision
