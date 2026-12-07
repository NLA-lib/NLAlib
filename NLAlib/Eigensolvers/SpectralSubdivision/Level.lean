/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Inverse
public import NLAlib.Eigensolvers.SpectralSubdivision.Truncation

/-!
# The full-matrix updates of a subdivision level

The native Schur program uses slots two and three for the accumulated basis and the
Schur iterate. Slots four through eight hold the status and partition data. The scratch
basis produced by the visits is applied to both sides of the iterate and to the
accumulated basis before the loop clears the discarded entries.

## Main results

* `NLAlib.SpectralSubdivision.levelWith_writes` identifies the three products,
  the truncated result and completion flag in live storage.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

-- The status guard and full-matrix updates following the block visits.
private def finishLevel : Stmt DenseOp (CmpTst ⊕ IdxTst) :=
  match (levelWith .skip).splitAllocations.2 with
  | .seq _ (.seq _ (.seq _ (.seq _ guard))) => guard
  | _ => .abort

private theorem finishLevel_writes {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {τ : Tape K} (hS : IsScalar M I) (hCmp : IsCmp dec I) (hNat : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hz : dec (M.lit 0) = 0)
    {x : Mem K} {b n axis steps : ℕ} (hl : 8 < b) (len : x.store.length = b + 4)
    (capQ : 2 * (n * n) ≤ x.store.len 2) (capS : 2 * (n * n) ≤ x.store.len 3)
    (capH : 2 * (n * n) ≤ x.store.len (b + 1)) (capW : 2 * (n * n) ≤ x.store.len (b + 2))
    (doneCap : 0 < x.store.len 8) (Q S B : Matrix (Fin n) (Fin n) (K × K))
    (rs : List (ℕ × ℕ)) (hp : IsRangePartition n rs) (span : ℕ → ℕ)
    (hslot : ∀ a ∈ rs, span a.1 = a.2) (hused : ∀ j < n, 0 < span j → (j, span j) ∈ rs)
    (Aux : Store K → Prop) (hAux : Store.ReadsOnly (fun k _ => 4 ≤ k ∧ k ≤ 7) Aux)
    {flag : K} (hf : x.store.get 4 0 = some flag) (hzero : dec flag = 0)
    (slots : ∀ j < n, ∃ w, x.store.get 5 j = some w ∧ dec w = span j)
    (aux : Aux x.store) :
    let C := EntryCodec.pair K
    x.store.readBlock 2 0 (2 * (n * n)) = some (C.packFinMatrix Q) →
    x.store.readBlock 3 0 (2 * (n * n)) = some (C.packFinMatrix S) →
    x.store.readBlock b 0 (2 * (n * n)) = some (C.packFinMatrix B) →
    Writes .total I τ finishLevel
      ⟨(Env.frame [n, axis, steps] [(3, 0), (2, 0), (5, 0), (6, 0), (7, 0), (4, 0), (8, 0)]).idx,
       [3, 2, 5, 6, 7, 4, 8, b, b + 1, b + 2, b + 3]⟩
      ((fun a _ => 2 ≤ a ∧ a ≤ 8) ⊔ Fp.above b)
      (fun out => out.pos = x.pos ∧ Aux out.store ∧
        out.store.get 8 0 = some (if ∀ a ∈ rs, a.2 = 1 then M.lit 1 else M.lit 0) ∧
        out.store.readBlock 2 0 (2 * (n * n)) = some (C.packFinMatrix (mm Q B)) ∧
        ∃ T : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock 3 0 (2 * (n * n)) =
          some (C.packFinMatrix T) ∧ decodeMatrix dec T = truncateToBlocks (rangeLabel rs)
            (decodeMatrix dec (mm (mm (adjointWords M B) S) B))) x := by
  intro C q₄ mat₄ basis
  let G := (fun a (_ : ℕ) => 2 ≤ a ∧ a ≤ 8) ⊔ Fp.above b
  have hw : n*n*C.width = 2*(n*n) := Nat.mul_comm _ 2
  refine writes_ite rfl rfl (hCmp.test_isZero hf) ?_
  simp only [hzero, decide_true, if_true]
  let tail := Store.inBuf 2 ⊔ Store.inBuf 3 ⊔ Store.inBuf 8 ⊔ Fp.above b
  have htG : tail ≤ G := by
    rintro i j (((h|h)|h)|h)
    all_goals first
      | exact Or.inr h
      | exact Or.inl (by change i = _ at h; subst i; constructor <;> decide)
  let result := fun (out : Mem K) => out.pos = x.pos ∧
    out.store.get 8 0 = some (if ∀ a ∈ rs, a.2 = 1 then M.lit 1 else M.lit 0) ∧
    out.store.readBlock 2 0 (2*(n * n)) = some (C.packFinMatrix (mm Q B)) ∧
    ∃ T : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock 3 0 (2*(n * n)) =
      some (C.packFinMatrix T) ∧ decodeMatrix dec T = truncateToBlocks (rangeLabel rs)
        (decodeMatrix dec (mm (mm (adjointWords M B) S) B))
  refine (Writes.keep (P := result) (F := tail) ?_ hAux (by
    rintro k j (((h|h)|h)|h) ⟨lo, hi⟩
    all_goals first | change k = _ at h; omega | change b ≤ k at h; omega) aux).mono htG ?_
  · refine (writes_frame rfl rfl (by room) (PairMatrix.conjTranspose_writes_packed
      (dec := dec) (mm := mm) (qr := qr) (unif := fun (v : K) (_ : Unit) => v)
      (normal := fun (_ : Unit) => (M.lit 0, M.lit 0)) hS B
      (by disjoint) basis (by room [Nat.mul_assoc]) (by room))).seq_le (by
        exact fun _ _ h => Or.inr (by
      change b ≤ _; have := h.1; dsimp only at this; omega)) ?_
    intro x₅ f₅ ⟨p₅, adj⟩
    have he : (M.toFloatMachine dec mm qr (fun (v : K) (_ : Unit) => v)
        (fun (_ : Unit) => (M.lit 0, M.lit 0))).conjTransposeMat B = adjointWords M B := by
      ext i j : 1; rfl
    rw [he] at adj
    refine (writes_matrixMul_packFinMatrix C mm hMM (adjointWords M B) S rfl rfl rfl
      (by room)
      (by simpa only [hw] using adj) (by rw [hw]; kept) (by room [hw,Nat.mul_assoc])).seq_le
      (by exact fun _ _ h => Or.inr (by
        change b ≤ _; have := h.1; dsimp only at this; omega)) ?_
    intro x₆ f₆ ⟨p₆, t₆⟩
    refine (writes_matrixMul_packFinMatrix C mm hMM (mm (adjointWords M B) S) B
      rfl rfl rfl (by room) t₆ (by rw [hw]; kept) (by room [hw])).seq_le
      (by exact fun _ _ h => Or.inl (Or.inl (Or.inr h.1))) ?_
    intro x₇ f₇ ⟨p₇, s₇⟩
    refine (writes_matrixMul_packFinMatrix C mm hMM Q B rfl rfl rfl (by room)
      (by rw [hw]; kept) (by rw [hw]; kept) (by room [hw,Nat.mul_assoc])).seq_le
      (by exact fun _ _ h => Or.inr (by
        change b ≤ _; have := h.1; dsimp only at this; omega)) ?_
    intro x₈ f₈ ⟨p₈, q₈⟩
    refine (writes_frame rfl rfl (by room) (PairMatrix.copy_writes hS (by room)
      (by disjoint) (by simpa only [hw] using q₈) (by room))).seq_le
      (by exact fun _ _ h => Or.inl (Or.inl (Or.inl h.1))) ?_
    intro x₉ f₉ ⟨p₉, q₉⟩
    have slot₉ (j) (hj : j < n) : ∃ w, x₉.store.get 5 j = some w ∧ dec w = span j := by
      obtain ⟨w, hw', hd⟩ := slots j hj
      exact ⟨w, by kept, hd⟩
    refine (writes_frame rfl rfl (by room) (truncateBlocks_writes_of_partition hS hNat hz
      hp span hslot hused (by simpa only [Nat.zero_add] using slot₉) _
      (by rw [hw] at s₇; kept) (by room) (by room) (by decide) (by decide) (by decide))).mono
      (by rintro _ _ (h|h); exacts [Or.inl (Or.inl (Or.inr h.1)), Or.inl (Or.inr h.1)]) ?_
    intro out fo ⟨po, hf', T, hT, heT⟩
    exact ⟨po.trans (p₉.trans (p₈.trans (p₇.trans (p₆.trans p₅)))), hf',
      fo.readBlock_of q₉ (by disjoint), T, hT, heT⟩
  · rintro _ _ ⟨⟨p, f, q, t⟩, h⟩
    exact ⟨p, h, f, q, t⟩

/-- For an outcome chosen by the executed block visits, the native
level stores the three rounded products, applies exactly the indicated truncation, and
sets the completion flag from the new block sizes. The caller may carry any geometric
invariant on the status, sizes, centers and radii across the full-matrix updates. -/
theorem levelWith_writes_of_scan {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hNat : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hz : dec (M.lit 0) = 0)
    {m : Mem K} {n axis steps : ℕ} (hl : 8 < m.store.length)
    (Q S : Matrix (Fin n) (Fin n) (K × K)) (rad : K)
    (hQ : m.store.readBlock 2 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix Q))
    (hMat : m.store.readBlock 3 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix S))
    (hcQ : 2 * (n * n) ≤ m.store.len 2) (hcS : 2 * (n * n) ≤ m.store.len 3)
    (hRad : m.store.get 7 axis = some rad) (hDone : 0 < m.store.len 8)
    {ι : Type*} (B : ι → Matrix (Fin n) (Fin n) (K × K)) (pos : ι → ℕ)
    (rs : ι → List (ℕ × ℕ)) (hp : ∀ i, IsRangePartition n (rs i)) (span : ι → ℕ → ℕ)
    (hslot : ∀ i a, a ∈ rs i → span i a.1 = a.2)
    (hused : ∀ i j, j < n → 0 < span i j → (j, span i j) ∈ rs i)
    (visits : Stmt DenseOp (CmpTst ⊕ IdxTst)) (Aux : ι → Store K → Prop)
    (hAux : ∀ i, Store.ReadsOnly (fun b _ => 4 ≤ b ∧ b ≤ 7) (Aux i)) :
    let C := EntryCodec.pair K
    let b := m.store.length
    let Id := Matrix.of fun i j : Fin n => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let V := Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf b
    (∀ x : Mem K, x.pos = m.pos → x.store.length = b + 4 →
      Store.Below b (m.store.upd 7 axis (M.mul rad (M.lit (1/2)))) x.store →
      x.store.readBlock b 0 (2 * (n * n)) = some (C.packFinMatrix Id) →
      Writes .total I τ visits (Env.frame [n,axis,steps] [(3,0),(5,0),(6,0),(7,axis),(4,0),(b,0)])
        V (fun y => ∃ i, y.pos = pos i ∧ (∃ f, y.store.get 4 0 = some f ∧ dec f = 0) ∧
          (∀ j < n, ∃ w, y.store.get 5 j = some w ∧ dec w = span i j) ∧
          y.store.readBlock b 0 (2 * (n * n)) = some (C.packFinMatrix (B i)) ∧ Aux i y.store) x) →
    Writes .total I τ (levelWith visits)
      (Env.frame [n,axis,steps] [(3,0),(2,0),(5,0),(6,0),(7,0),(4,0),(8,0)])
      (fun b _ => 2 ≤ b ∧ b ≤ 8) (fun out => ∃ i, out.pos = pos i ∧ Aux i out.store ∧
        out.store.get 8 0 = some (if ∀ a ∈ rs i, a.2 = 1 then M.lit 1 else M.lit 0) ∧
        out.store.readBlock 2 0 (2 * (n * n)) = some (C.packFinMatrix (mm Q (B i))) ∧
        ∃ T : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock 3 0 (2 * (n * n)) =
          some (C.packFinMatrix T) ∧ decodeMatrix dec T = truncateToBlocks (rangeLabel (rs i))
            (decodeMatrix dec (mm (mm (adjointWords M (B i)) S) (B i)))) m := by
  intro C b Id V hvisit
  let F : Fp := fun a _ => 2 ≤ a ∧ a ≤ 8
  let G := F ⊔ Fp.above b
  have hw : n*n*C.width = 2*(n * n) := Nat.mul_comm _ 2
  let l : IExp := .const 2 * .var 0 * .var 0
  refine writes_allocs_preserving_post (lens := [l,l,l,.const 1])
    (ns := [2*n*n,2*n*n,2*n*n,1]) rfl ?_ ?_
  · intro t t' pos₀ old ⟨i, hpos, ha, hf, hq, T, ht, he⟩
    exact ⟨i, hpos, old.keep (hAux i) (fun _ _ h => by omega) ha, ((old 8 hl).2 0).trans hf,
      (old.readBlock (by omega : 2 < b) _ _).trans hq, T,
      (old.readBlock (by omega : 3 < b) _ _).trans ht, he⟩
  intro st hlen caps old
  change st.length = b+4 at hlen
  have cb := caps 0 (by simp)
  have ch := caps 1 (by simp)
  have cw := caps 2 (by simp)
  have cα := caps 3 (by simp)
  change st.len b = 2*n*n at cb
  change st.len (b+1) = 2*n*n at ch
  change st.len (b+2) = 2*n*n at cw
  change st.len (b+3) = 1 at cα
  have hrCap := Store.lt_len_of_get hRad
  refine (writes_call_const (hS (.lit (1/2))) rfl trivial (by room [b])).seq_le (by
    exact fun _ _ h => Or.inr (by
      change m.store.length ≤ _; have := h.1; dsimp only at this; omega)) ?_
  intro x₁ f₁ ⟨p₁, hα⟩
  have old₁ := old.trans (f₁.below_of_above fun _ _ h => by have := h.1; dsimp only at this; omega)
  have hrad₁ := ((old₁ 7 (by omega)).2 axis).trans hRad
  refine (writes_call_bin (hS .mul) rfl rfl trivial (by simpa only [Nat.zero_add] using hrad₁)
    hα rfl (fun _ => ⟨by room [b], by room⟩)).seq_le (by
      exact fun _ _ h => Or.inl (by have := h.1; dsimp only at this; omega)) ?_
  intro x₂ f₂ ⟨p₂, hr₂⟩
  have old₂ : Store.Below b (m.store.upd 7 axis (M.mul rad (M.lit (1/2)))) x₂.store := by
    intro h hh
    refine ⟨(f₂.len_eq _).trans (by simpa using (old₁ _ hh).1), fun i => ?_⟩
    by_cases eq : h = 7 ∧ i = axis
    · obtain ⟨rfl, rfl⟩ := eq
      rw [Store.get_upd_self hrCap]
      simpa only [Nat.zero_add] using hr₂
    · rw [Store.get_upd_of_ne (not_and_or.mp eq)]
      exact (f₂.get_eq (fun h => eq ⟨h.1, by have := h.2.1; have := h.2.2; omega⟩)).trans
        ((old₁ _ hh).2 _)
  refine (writes_frame rfl rfl (by room [b]) (PairMatrix.identity_writes hS
    (by room [b,Nat.mul_assoc]))).seq_le (by exact fun _ _ h => Or.inr h.1.ge) ?_
  intro x₃ f₃ ⟨hid, p₃⟩
  have old₃ := old₂.trans (f₃.below_of_above fun _ _ h => h.1.ge)
  have id₃ : x₃.store.readBlock b 0 (2*(n * n)) = some (C.packFinMatrix Id) := by
    simpa only [Id, C, EntryCodec.pair, Nat.mul_comm, Nat.add_zero, Fin.val_inj] using
      (PairMatrix.holdsEntries_of_holdsVec hid).readBlock_packFinMatrix rfl
  have v₃ := hvisit x₃ (p₃.trans (p₂.trans p₁)) (by room [b]) old₃ id₃
  refine (v₃.in_frame rfl (by simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame,b])
    (by room [b])).seq_le (by
      rintro i j (((h|h)|h)|h) <;> change i = _ at h <;> subst i
      all_goals first | exact Or.inr le_rfl | exact Or.inl (by constructor <;> decide)) ?_
  intro x₄ f₄ ⟨i, p₄, ⟨flag, hf, hzero⟩, slots, basis, aux⟩
  have keepV (i : ℕ) (hi : i < 4) : ∀ j, ¬V i j := by
    rintro j (((h|h)|h)|h) <;> change i = _ at h <;> dsimp only [b] at * <;> omega
  have mat₄ := (f₄.readBlock_eq (fun j _ => keepV 3 (by decide) _)).trans
    ((old₃.readBlock (by omega : 3 < b) 0 _).trans (by
      simpa only [Store.readBlock_upd_of_buf_ne (by decide : (3:ℕ) ≠ 7)] using hMat))
  have q₄ := (f₄.readBlock_eq (fun j _ => keepV 2 (by decide) _)).trans
    ((old₃.readBlock (by omega : 2 < b) 0 _).trans (by
      simpa only [Store.readBlock_upd_of_buf_ne (by decide : (2:ℕ) ≠ 7)] using hQ))
  refine (finishLevel_writes (axis := axis) (steps := steps) dec mm qr hS hCmp hNat hMM hz
    (b := b) hl (by room [b]) (by room) (by room) (by room [b,Nat.mul_assoc])
    (by room [b,Nat.mul_assoc]) (by room) Q S (B i) (rs i) (hp i) (span i) (hslot i) (hused i)
    (Aux i) (hAux i) hf hzero slots aux q₄ mat₄ basis).mono le_rfl ?_
  rintro _ _ ⟨p,h,f,q,t⟩
  exact ⟨i,p.trans p₄,h,f,q,t⟩

/-- Given the basis and new partition produced by a level's block visits, the native
level stores the three rounded products, applies exactly the indicated truncation, and
sets the completion flag from the new block sizes. The caller may carry any geometric
invariant on the status, sizes, centers and radii across the full-matrix updates. -/
theorem levelWith_writes {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hNat : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hz : dec (M.lit 0) = 0)
    {m : Mem K} {n axis steps pos : ℕ} (hl : 8 < m.store.length)
    (Q S B : Matrix (Fin n) (Fin n) (K × K)) (rad : K)
    (hQ : m.store.readBlock 2 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix Q))
    (hMat : m.store.readBlock 3 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix S))
    (hcQ : 2 * (n * n) ≤ m.store.len 2) (hcS : 2 * (n * n) ≤ m.store.len 3)
    (hRad : m.store.get 7 axis = some rad) (hDone : 0 < m.store.len 8)
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (span : ℕ → ℕ)
    (hslot : ∀ a ∈ rs, span a.1 = a.2) (hused : ∀ j < n, 0 < span j → (j, span j) ∈ rs)
    (visits : Stmt DenseOp (CmpTst ⊕ IdxTst)) (Aux : Store K → Prop)
    (hAux : Store.ReadsOnly (fun b _ => 4 ≤ b ∧ b ≤ 7) Aux) :
    let C := EntryCodec.pair K
    let b := m.store.length
    let Id := Matrix.of fun i j : Fin n => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let V := Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf b
    (∀ x : Mem K, x.pos = m.pos → x.store.length = b + 4 →
      Store.Below b (m.store.upd 7 axis (M.mul rad (M.lit (1/2)))) x.store →
      x.store.readBlock b 0 (2 * (n * n)) = some (C.packFinMatrix Id) →
      Writes .total I τ visits (Env.frame [n,axis,steps] [(3,0),(5,0),(6,0),(7,axis),(4,0),(b,0)])
        V (fun y => y.pos = pos ∧ (∃ f, y.store.get 4 0 = some f ∧ dec f = 0) ∧
          (∀ j < n, ∃ w, y.store.get 5 j = some w ∧ dec w = span j) ∧
          y.store.readBlock b 0 (2 * (n * n)) = some (C.packFinMatrix B) ∧ Aux y.store) x) →
    Writes .total I τ (levelWith visits)
      (Env.frame [n,axis,steps] [(3,0),(2,0),(5,0),(6,0),(7,0),(4,0),(8,0)])
      (fun b _ => 2 ≤ b ∧ b ≤ 8) (fun out => out.pos = pos ∧ Aux out.store ∧
        out.store.get 8 0 = some (if ∀ a ∈ rs, a.2 = 1 then M.lit 1 else M.lit 0) ∧
        out.store.readBlock 2 0 (2 * (n * n)) = some (C.packFinMatrix (mm Q B)) ∧
        ∃ T : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock 3 0 (2 * (n * n)) =
          some (C.packFinMatrix T) ∧ decodeMatrix dec T = truncateToBlocks (rangeLabel rs)
            (decodeMatrix dec (mm (mm (adjointWords M B) S) B))) m := by
  intro C b Id V visitsOk
  refine (levelWith_writes_of_scan (ι := Unit) dec mm qr hS hCmp hNat hMM hz hl Q S rad
    hQ hMat hcQ hcS hRad hDone (fun _ => B) (fun _ => pos) (fun _ => rs) (fun _ => hp)
    (fun _ => span) (fun _ => hslot) (fun _ => hused) visits (fun _ => Aux) (fun _ => hAux)
    (fun x px lx old id => (visitsOk x px lx old id).mono le_rfl (fun _ _ h => ⟨(),h⟩))).mono
      le_rfl (fun _ _ ⟨_,ok⟩ => ok)

end NLAlib.SpectralSubdivision
