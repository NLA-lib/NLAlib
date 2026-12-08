/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Refinement
public import NLAlib.Eigensolvers.SpectralSubdivision.ScanTail

/-!
# Probability of a stored subdivision level

At a level the program halves the selected radius, initializes the basis, visits the
parents in decreasing size order and applies the resulting full similarity.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_conservative_level_le` bounds
  the joint failure probability of the complete level.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory

private theorem full_size_entries {K : Type} {M : Machine K} {s : Store K} {rs : List (ℕ × ℕ)}
    {n : ℕ} (hp : IsRangePartition n rs) (span : ℕ → ℕ) (slot : ∀ a ∈ rs, span a.1 = a.2)
    (used : ∀ i < n, 0 < span i → (i, span i) ∈ rs)
    (words : ∀ i < n, s.get 5 i = some (M.lit ((span i : ℕ) : ℚ))) :
    StoresChildSizes M s rs (fun a => a.val.2) := by
  intro a i
  have ha := List.mem_toFinset.mp a.property
  have fit := (hp.2.1 _ ha).2
  have hi := i.isLt
  have bound : a.val.1 + i < n := by omega
  rw [words _ bound]
  by_cases z : i.val = 0
  · simp [childSize,z,slot _ ha, Nat.ne_of_gt (hp.2.1 _ ha).1]
  · have empty : span (a.val.1+i) = 0 := by
      by_contra h
      have hb := used _ bound (Nat.pos_of_ne_zero h)
      have sep := hp.disjoint ha hb (by
        intro eq; have := congrArg Prod.fst eq; dsimp at this; omega)
      rcases sep with before|after <;> dsimp only at * <;> omega
    simp only [empty,childSize,if_neg z,if_neg hi.ne]

private theorem rank_le_of_scanResult {K : Type} {rs : List (ℕ × ℕ)} {M : Machine K}
    {dec : K → ℝ} {ax : Fin 2} {v : ↥rs.toFinset → Fin 2 → K} {w : K} {A : ℕ → ℕ → K × K}
    {s : ℝ} {q : ℕ → ℝ} {cut} {a : ↥rs.toFinset} {d : ParentResult K a.val.2}
    (h : ScanResult M dec ax v w A s q cut a d) : d.rank ≤ a.val.2 := by
  dsimp only [ScanResult] at h
  split at h
  · obtain ⟨Z,rfl,_⟩ := h
    simpa only [ParentResult.split,Fintype.card_fin] using (cut a _).projector.rank_le_width
  · rw [h]; rfl

/-- All cuts and the three products of the executed native level share one
successful refinement except on an event of relative probability at most $n/s^6$. -/
theorem measureReal_bad_conservative_level_le {K : Type} [Inhabited K] {M : Machine K}
    {Ωs : Type} [MeasurableSpace Ωs] {μ : Measure Ωs} {law : ℕ → Measure ℝ} {ξ : Ωs → Tape ℝ}
    (ht : IsTapeLaw law μ ξ) (gauss : law Stream.gauss = gaussianReal 0 1)
    {dec : K → ℝ} (round : ℝ → K) {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {mm : MatMulMap (K × K)} {qr : QRMap (K × K)} {solve : RightUpperSolve K (K × K)}
    {u Ω s : ℝ} {price : ℕ → ℝ} (hM : StdModel u dec M) (one : dec (M.lit 1) = 1)
    (half : dec (M.lit (1 / 2)) = 1 / 2) (hS : IsScalar M I) (cmp : IsCmp dec I)
    (lit : IsIndexLit M I) (copy : IsIndexCopy I) (cast : IsDimensionCast M I)
    (nat : IsToNat dec I) (sample : IsSample I) (mul : IsMatrixMul (EntryCodec.pair K) mm I)
    (qrOp : IsMatrixQR (EntryCodec.pair K) qr I) (tr : IsMatrixTrsm (EntryCodec.pair K) solve I)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex dec) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun f => dec f = 0) u 0 Ω price solve)
    {n b : ℕ} {m : Mem K} (hn : 0 < n) (exactN : IsExactNatLit dec M n)
    (hl : 8 < m.store.length) (ax : Fin 2) (rad : K)
    (Q : Matrix (Fin n) (Fin n) (K × K)) (A : ℕ → ℕ → K × K) {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs)
    (span : ℕ → ℕ) (slot : ∀ a ∈ rs, span a.1 = a.2)
    (used : ∀ i < n, 0 < span i → (i, span i) ∈ rs)
    (v : ↥rs.toFinset → Fin 2 → K)
    (sz : n ≤ m.store.len 5) (ce : 2 * n ≤ m.store.len 6)
    (readQ : m.store.readBlock 2 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix Q))
    (readA : m.store.HoldsEntries (EntryCodec.pair K) ⟨3, 0, n, n, n⟩ A)
    (readRad : m.store.get 7 ax = some rad) (done : 0 < m.store.len 8)
    (flag : m.store.get 4 0 = some (M.lit 0))
    (sizes : ∀ i < n, m.store.get 5 i = some (M.lit ((span i : ℕ) : ℚ)))
    (centers : ∀ a (z : Fin 2), m.store.get 6 (2 * a.val.1 + z) = some (v a z))
    (cut : ∀ a : ↥rs.toFinset, 1 < a.val.2 →
      ParentCut (decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2)) (dec (v a ax)) s)
    {E : Set Ωs} (reach : MeasurableSet[Tape.past ξ m.pos] E)
    (hround : ∀ y, |y-dec (round y)| ≤ u*|y|) (hu : 0 ≤ u) (hs : 256 ≤ s)
    (hb : s = 2^b) (hns : (n:ℝ) ≤ s) (huS : u ≤ 1/s^2500)
    (priceBound : ∀ k ≤ n, 0 ≤ price k*u ∧ price k*u ≤ 1/s^2500) (hΩ : s^360 ≤ Ω) :
    let w := M.mul rad (M.lit (1/2))
    let S := Matrix.of fun (i j : Fin n) => A i j
    let good := ScanResult M dec ax v w A s (fun k => price k*u) cut
    let τ := fun ω i t => round (ξ ω i t)
    μ.real (E ∩ {ω | ¬Writes .total I (τ ω) subdivideLevel
      (Env.frame [n,ax,110*b] [(3,0),(2,0),(5,0),(6,0),(7,0),(4,0),(8,0)])
      (fun b _ => 2 ≤ b ∧ b ≤ 8) (fun out => ∃ R : LevelRefinement hp dec good,
        R.Output M mm Q S ax rad m out) m}) ≤ μ.real E * (n * (1/s^6)) := by
  intro w S good τ
  have := ht.isProbabilityMeasure
  have bounds := measureReal_bad_conservative_scan_le ht gauss round hM one half hS cmp lit copy
    cast nat sample mul qrOp tr hmul hqr htr hn exactN ax w A hp span slot used v cut reach
    hround hu hs hb hns huS priceBound hΩ
  have readS : m.store.readBlock 3 0 (2*(n*n)) = some ((EntryCodec.pair K).packFinMatrix S) := by
    simpa only [S,Nat.mul_comm 2] using readA.readBlock_packFinMatrix rfl
  have positive : 0 < 2*(n*n) := by positivity
  have capQ := Store.le_len_of_readBlock readQ positive
  have capS := Store.le_len_of_readBlock readS positive
  simp only [Nat.zero_add] at capQ capS
  apply (measureReal_mono ?_).trans bounds
  rintro ω ⟨inE,fail⟩
  refine ⟨inE,fun runs => fail ?_⟩
  refine subdivideLevel_writes_of_scan dec mm qr hS cmp nat mul hM.zero hl exactN Q S rad
    readQ readS capQ capS readRad done hp good (fun _ _ => rank_le_of_scanResult) ?_
  intro x px lx old id
  let B := m.store.length
  have xA : x.store.HoldsEntries (EntryCodec.pair K) ⟨3,0,n,n,n⟩ A :=
    old.keep (Store.readsOnly_holdsEntries _ _ _ le_rfl) (fun b _ h => by
      have e : b = 3 := h.1; omega)
      (fun i hi j hj z => by
        simpa only [Store.get_upd_of_ne (Or.inl (by decide : (3:ℕ) ≠ 7))] using readA i hi j hj z)
  have xw : x.store.get 7 ax = some w :=
    ((old 7 (by omega)).2 _).trans (Store.get_upd_self (Store.lt_len_of_get readRad) w)
  have keepGet {b i} (h : b < B) (ne : b ≠ 7) :
      x.store.get b i = m.store.get b i := by
    simpa only [Store.get_upd_of_ne (Or.inl ne)] using (old b h).2 i
  have xsz (i) (hi : i < n) :=
    (keepGet (b := 5) (i := i) (by omega) (by decide)).trans (sizes i hi)
  have fits (i) (hi : i < n) : span i ≤ n := by
    by_cases pos : 0 < span i
    · have := ((hp.2.1 _ (used _ hi pos)).2); dsimp only at this; omega
    · omega
  apply runs B x
  refine ⟨px,hl,by dsimp [B]; omega,?_,?_,
    by simpa only [Nat.zero_add] using Store.le_len_of_readBlock id positive,xA,xw,
    (keepGet (by omega) (by decide)).trans flag,fun i hi => ⟨_,xsz i hi,exactN _ (fits i hi)⟩,
    full_size_entries hp span slot used xsz,fun a => ⟨fun _ z => ?_,fun h => False.elim ?_⟩,
    StoresPartitionBasis.identity hp (M.lit 0) (M.lit 1) id⟩
  · simpa only [(old 5 (by omega)).1,Store.len_upd] using sz
  · simpa only [(old 6 (by omega)).1,Store.len_upd] using ce
  · exact (keepGet (by omega) (by decide)).trans (centers a z)
  · exact (Nat.lt_irrefl a.val.2) h

end NLAlib.SpectralSubdivision
