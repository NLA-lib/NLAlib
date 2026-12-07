/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Logic.AllocatedRun
public import NLAlib.Eigensolvers.SpectralSubdivision.Children
public import NLAlib.Eigensolvers.SpectralSubdivision.CutAccuracy

/-!
# Installing a local basis in the full subdivision matrix

Every column of the returned square basis occupies a contiguous segment of a full
column. Its footprint consists only of those segments, with the full leading dimension.

## Main results

* `NLAlib.SpectralSubdivision.visitBlock_writes` records the children and installs the
  returned basis at the parent coordinates.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Word footprint of a diagonal block in the assembled basis, with leading dimension
`n` and `k` rows in each of its first `t` columns. -/
def basisColumns (buf n lo k t : ℕ) : Fp := fun b i =>
  ∃ j < t, Store.inBlock buf (2 * ((lo + j) * n + lo)) (2 * k) b i

/-- Column segments of a packed local basis at their positions in the full matrix. -/
def StoresBasisBlock {K : Type} (s : Store K) (buf n lo k : ℕ) (words : List K) : Prop :=
  ∀ j < k, s.readBlock buf (2 * ((lo + j) * n + lo)) (2 * k) =
    some ((words.drop (2 * j * k)).take (2 * k))

/-- A column segment installed by a visit contains the precise real or imaginary word
of the local basis at its original full-matrix address. -/
theorem StoresBasisBlock.get {K : Type} [Inhabited K] {s : Store K} {buf n lo k : ℕ}
    {Z : Matrix (Fin k) (Fin k) (K × K)}
    (h : StoresBasisBlock s buf n lo k ((EntryCodec.pair K).packFinMatrix Z))
    (i j : Fin k) (z : Fin 2) :
    s.get buf (2 * ((lo + j) * n + (lo + i)) + z) =
      some ((EntryCodec.pair K).words (Z i j) z) := by
  let C := EntryCodec.pair K
  have hi : i.val * 2 + z.val < 2 * k := by have := i.isLt; have := z.isLt; omega
  have hx := Store.get_of_readBlock (h j j.isLt) hi default
  have loc : 2 * ((lo + j) * n + lo) + (i * 2 + z) =
      2 * ((lo + j) * n + (lo + i)) + z := by ring
  rw [loc] at hx
  rw [← C.vec_packFinMatrix Z i j z]
  change _ = some (vec (C.packFinMatrix Z) ((j * k + i) * 2 + z))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop] at hx
  have haddr : 2 * j.val * k + (i.val * 2 + z.val) = (j.val * k + i.val) * 2 + z.val := by ring
  simpa only [C, vec, List.getD_eq_getElem?_getD, haddr] using hx

private theorem copy_basis_columns {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) {τ : Tape K}
    {m : Mem K} {ρ : Env} {n lo k src dst : ℕ} (hfit : lo + k ≤ n) (hne : src ≠ dst)
    (hl : src < m.store.length) (hl' : dst < m.store.length)
    (cap : 2 * (n * n) ≤ m.store.len dst) (words : List K)
    (hwords : m.store.readBlock src 0 (2 * (k * k)) = some words)
    {bound : IExp} {ds : List IExp} {ops : List Operand} (hn : bound.eval ρ.idx = some k)
    (hd : ∀ j, IExp.evalList (ρ.pushIdx j).idx ds = some [k, 1])
    (ha : ∀ j, Operand.evalList (ρ.pushIdx j) ops =
      some [(src, 2 * j * k), (dst, 2 * ((lo + j) * n + lo))]) :
    Writes .total I τ (.loop bound (.frame ds ops PairMatrix.copy)) ρ (basisColumns dst n lo k k)
      (fun x => x.pos = m.pos ∧ StoresBasisBlock x.store dst n lo k words) m := by
  let off := fun j => 2 * ((lo + j) * n + lo)
  let part := fun j => (words.drop (2 * j * k)).take (2 * k)
  let inv := fun t (x : Mem K) => x.pos = m.pos ∧
    ∀ j < t, x.store.readBlock dst (off j) (2 * k) = some (part j)
  have sep (i j) (h : i < j) : off i + 2 * k ≤ off j := by
    have hh : (lo + i + 1) * n ≤ (lo + j) * n := Nat.mul_le_mul_right n (by omega)
    dsimp only [off]; rw [Nat.add_mul, Nat.one_mul] at hh; omega
  refine writes_loop hn (basisColumns dst n lo k)
    (fun i _ b a ⟨j, hj, h⟩ => ⟨j, by omega, h⟩) (P := inv) ⟨rfl, by simp⟩ ?_
  intro j hj x f ⟨px, prior⟩
  have hc := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hc
  have srcBound : 2 * j * k + 2 * k ≤ 2 * (k * k) := by rw [Nat.mul_assoc]; omega
  have dstBound : off j + 2 * k ≤ m.store.len dst := by
    have hc' : (lo + j + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hc'; dsimp only [off]; omega
  have hread := f.readBlock_of hwords (by
    rintro _ _ ⟨_, _, h⟩; exact hne h.1)
  have hread' := Store.readBlock_sub hread srcBound
  refine ((PairMatrix.copy_writes (rows := k) (cols := 1) (x := (src, 2 * j * k))
    (y := (dst, off j)) hS (by room) (Fp.disj_inBlock_of_ne hne)
    (by simpa only [Nat.mul_one, Nat.zero_add] using hread')
    (by simpa only [Nat.mul_one, f.len_eq] using dstBound)).in_frame (hd j) (ha j)
    (by room)).mono ?_ ?_
  · intro b i h
    exact ⟨j, by omega, by simpa only [Nat.mul_one] using h⟩
  · intro y fy ⟨py, new⟩
    refine ⟨py.trans px, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
    · exact fy.readBlock_of (prior i hi) (fun w hw h => by
        have hh := sep i j hi
        have := h.2.1
        dsimp only at this
        omega)
    · simpa only [Nat.mul_one] using new

/-- The block visit installs its computed basis, its occupied child slots and their
translated centers. Its frame isolates all other parents and all off-block words. -/
def StoresVisit {K : Type} [Inhabited K] (I : Interp DenseOp (CmpTst ⊕ IdxTst) K)
    (M : Machine K) (τ : Tape K) (m : Mem K) (n lo k c r draws basis : ℕ) (ax : Fin 2)
    (v : Fin 2 → K) (w : K) (Z : Matrix (Fin k) (Fin k) (K × K)) : Prop :=
  let R := Store.inBlock 5 (lo + r) 1 ⊔ Store.inBlock 6 (2 * (lo + r)) 2
  let L := Store.inBlock 5 lo 1 ⊔ Store.inBlock 6 (2 * lo + ax) 1
  let g := (if r < k then R else ⊥) ⊔ (if 0 < r then L else ⊥)
  Writes .total I τ visitBlock
      (Env.frame [n, lo, k, ax, c] [(3, 0), (5, 0), (6, 0), (7, ax), (4, 0), (basis, 0)])
      (Store.inBlock 4 0 1 ⊔ g ⊔ basisColumns basis n lo k k)
      (fun out => out.pos = m.pos + draws ∧ out.store.get 4 0 = some (M.lit 0) ∧
        StoresBasisBlock out.store basis n lo k ((EntryCodec.pair K).packFinMatrix Z) ∧
        (r < k → out.store.get 5 (lo + r) = some (M.lit ((k - r : ℕ) : ℚ)) ∧
          ∀ j : Fin 2, out.store.get 6 (2 * (lo + r) + j) =
            some (if j = ax then M.add (v ax) w else v j)) ∧
        (0 < r → out.store.get 5 lo = some (M.lit (r : ℚ)) ∧
          ∀ j : Fin 2, out.store.get 6 (2 * lo + j) =
            some (if j = ax then M.sub (v ax) w else v j))) m

/-- A visit with the stored basis guaranteed by the cut theorem installs the rank,
  centers and the full local basis in the actual parent coordinates. Its exact footprint
  preserves all neighboring basis columns and child metadata. -/
theorem visitBlock_writes {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    (hL : IsIndexLit M I) (hS : IsScalar M I) (hCmp : IsCmp dec I) (hNat : IsToNat dec I)
    (hz : dec (M.lit 0) = 0) {n lo k c r draws basis : ℕ} (ax : Fin 2) (hr : r ≤ k)
    (hnat : IsExactNatLit dec M k) (hfit : lo + k ≤ n)
    (hb : 8 < basis) (hl : basis < m.store.length)
    (hs : n ≤ m.store.len 5) (hc : 2 * n ≤ m.store.len 6) (hB : 2 * (n * n) ≤ m.store.len basis)
    (v : Fin 2 → K) (w : K) (hv : m.store.readBlock 6 (2 * lo) 2 = some (List.ofFn v))
    (hw : m.store.get 7 ax = some w) (Z : Matrix (Fin k) (Fin k) (K × K)) :
    let b := m.store.length
    StoresSplitBasis I M τ ⟨m.store.pushAll [2*k*k, 1], m.pos⟩ n lo k ax c r draws
      (3, 0) (6, 2 * lo + ax) (4, 0) (b, 0) (b + 1, 0) Z →
    StoresVisit I M τ m n lo k c r draws basis ax v w Z := by
  intro b hcut
  unfold StoresVisit
  let R := Store.inBlock 5 (lo + r) 1 ⊔ Store.inBlock 6 (2 * (lo + r)) 2
  let L := Store.inBlock 5 lo 1 ⊔ Store.inBlock 6 (2 * lo + ax) 1
  let g := (if r < k then R else ⊥) ⊔ (if 0 < r then L else ⊥)
  let C := EntryCodec.pair K
  refine writes_allocs_on_pushAll (lens := [.const 2 * .var 2 * .var 2, .const 1])
    (ns := [2 * k * k, 1]) rfl ?_ ?_
  · intro s t pos h ⟨pp, hf, hZ, hR, hL'⟩
    refine ⟨pp, ((h 4 (by omega)).2 _).trans hf, fun i hi =>
      (h.readBlock hl _ _).trans (hZ i hi), fun hr => ⟨((h 5 (by omega)).2 _).trans (hR hr).1,
      fun j => ((h 6 (by omega)).2 _).trans ((hR hr).2 j)⟩,
      fun hr => ⟨((h 5 (by omega)).2 _).trans (hL' hr).1,
      fun j => ((h 6 (by omega)).2 _).trans ((hL' hr).2 j)⟩⟩
  have hlen := Store.length_pushAll m.store [2*k*k, 1]
  have caps := Store.len_pushAll m.store [2*k*k, 1]
  have old := Store.below_pushAll m.store [2*k*k, 1]
  generalize stEq : m.store.pushAll [2*k*k, 1] = st at hcut hlen caps old ⊢
  change st.length = b + 2 at hlen
  have cb := caps 0 (by simp)
  have cr := caps 1 (by simp)
  change st.len b = 2 * k * k at cb
  change st.len (b + 1) = 1 at cr
  have hh := hcut
  unfold StoresSplitBasis at hh
  refine (hh.in_frame rfl (by simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, b])
    (by room [b])).seq_le (by
      rintro i j ((h|h)|h)
      · exact Or.inr h.1.ge
      · exact Or.inr (by change b ≤ i; have he := h.1; dsimp only at he; omega)
      · exact Or.inl (Or.inl (Or.inl h))) ?_
  intro x fx ⟨px, hf, hrank, hZ⟩
  refine writes_ite rfl rfl (hCmp.test_isZero hf) ?_
  simp only [hz, decide_true, if_true]
  refine writes_bindIdx_of_decode_nat hNat rfl rfl hrank (hnat r hr) hr ?_
  have away (a : ℕ) (ha : a < b) (hd : a ≠ 4) (i) :
      ¬(Store.inBlock b 0 (2 * (k * k)) ⊔ Store.inBlock (b + 1) 0 1 ⊔ Store.inBlock 4 0 1) a i := by
    rintro ((h|h)|h) <;> have := h.1 <;> omega
  have vc := fx.readBlock_of (old.readBlock_of (by omega : 6 < b) hv)
    (fun _ _ => away 6 (by omega) (by decide) _)
  have wc := (fx.get_eq (away 7 (by omega) (by decide) _)).trans (((old 7 (by omega)).2 _).trans hw)
  have hrecord := recordCut_writes (τ := τ) hL hS hr hfit ax
    (size := 5) (cell := 6) (shift := (7, ax))
    (by room [b]) (by decide) (by norm_num) (by norm_num) (by room) (by room) v w vc wc
  refine (hrecord.in_frame rfl rfl (by room [b])).seq_le (le_sup_right.trans
    (le_sup_left.trans le_sup_left)) ?_
  intro y fy ⟨py, vr, vl⟩
  have geo (i j) (h : g i j) : i = 5 ∨ i = 6 := by
    rcases h with h | h
    · dsimp only [R] at h; split at h
      · exact h.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)
      · exact h.elim
    · dsimp only [L] at h; split at h
      · exact h.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)
      · exact h.elim
  have hz' := fy.readBlock_of hZ (fun j _ h => by have := geo _ _ h; omega)
  have hf' := (fy.get_eq (fun h => by have := geo _ _ h; omega)).trans hf
  refine (copy_basis_columns (src := b) (dst := basis) hS hfit hl.ne' (by room [b])
    (by room [b]) (by room) (C.packFinMatrix Z) hz' rfl (fun _ => rfl) (fun j => by
      simp [Operand.evalList, Operand.eval, IExp.eval, Env.frame, b])).mono
    (le_sup_right.trans le_sup_left) ?_
  intro out fo ⟨po, block⟩
  have preserve (a i) (ha : a < basis) : out.store.get a i = y.store.get a i :=
    fo.get_eq (fun ⟨_, _, h⟩ => ha.ne h.1)
  exact ⟨po.trans (py.trans px), (preserve 4 _ (by omega)).trans hf', block,
    fun h => ⟨(preserve 5 _ (by omega)).trans (vr h).1,
      fun j => (preserve 6 _ (by omega)).trans ((vr h).2 j)⟩,
    fun h => ⟨(preserve 5 _ (by omega)).trans (vl h).1,
      fun j => (preserve 6 _ (by omega)).trans ((vl h).2 j)⟩⟩

end NLAlib.SpectralSubdivision
