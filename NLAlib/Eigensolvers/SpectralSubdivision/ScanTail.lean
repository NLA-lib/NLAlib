/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Scan
public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduledVisit

/-!
# All the sketches in the executed largest-first scan

The scan reads an unchanged matrix and parent partition. Each successful prefix
therefore reaches a known parent and draw position. Conditioning on the incoming
state spends one sketch allowance per nonscalar visit.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_bad_conservative_scan_le` bounds the
  probability of an unsuccessful native scan on a separated level.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

/-- The shifted diagonalization and margin at one of the cuts in a level. -/
structure ParentCut {k : ℕ} (D : Matrix (Fin k) (Fin k) ℂ) (center scale : ℝ) where
  /-- Eigenvectors of the shifted parent. -/
  V : Matrix (Fin k) (Fin k) ℂ
  /-- Shifted eigenvalues. -/
  values : Fin k → ℂ
  /-- The eigenvectors form a basis. -/
  unit : IsUnit V
  /-- The actual shift is diagonalized by this basis. -/
  diagonalizes : (D - (center:ℂ) • 1) * V = V * Matrix.diagonal values
  /-- Conditioning inherited from the root. -/
  condition : pseudoConditionNumber V ≤ 2 * scale^31
  /-- The stored line separates both halves of this spectrum. -/
  margin : ∀ i, 1/scale^105 ≤ |(values i).re|
  /-- Range bound for the shifted parent. -/
  size : specNorm (D - (center:ℂ) • 1) ≤ 10

/-- The spectral projector onto the negative side of the stored line. -/
noncomputable def ParentCut.projector {k : ℕ} {D : Matrix (Fin k) (Fin k) ℂ} {c s : ℝ}
    (G : ParentCut D c s) : Matrix (Fin k) (Fin k) ℂ :=
  G.V * Matrix.diagonal (fun i => if (G.values i).re < 0 then 1 else 0) * G.V⁻¹

/-- One local unitary controls the stored basis, selected range and discarded coupling. -/
def ParentCut.Accurate {K : Type} {k : ℕ} {D : Matrix (Fin k) (Fin k) ℂ} {c s : ℝ}
    (G : ParentCut D c s) (dec : K → ℝ) (q : ℝ) (Z : Matrix (Fin k) (Fin k) (K × K)) : Prop :=
  let r := G.projector.rank
  have hr : r ≤ k := by simpa only [Fintype.card_fin] using G.projector.rank_le_width
  ∃ U : Matrix (Fin k) (Fin k) ℂ, HasOrthonormalCols U ∧ specNorm (U-decodeMatrix dec Z) ≤ q ∧
    specNorm (rangeProjector G.projector - rangeProjector (U.submatrix id (Fin.castLE hr))) ≤
      1/s^150 ∧ specNorm ((Uᴴ * D * U).submatrix
        ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr)) ≤ 2*(1/s^150)*specNorm D

/-- The block words in the orientation used at the selected level. -/
def orientedParent {K : Type} (M : Machine K) (ax : Fin 2) (A : ℕ → ℕ → K × K)
    (lo k : ℕ) : Matrix (Fin k) (Fin k) (K × K) := Matrix.of fun i j =>
  if ax.val = 0 then A (lo+i) (lo+j) else ((A (lo+i) (lo+j)).2,M.neg (A (lo+i) (lo+j)).1)

/-- Immutable matrix and shift words together with the capacities needed by every visit. -/
private structure Operands {K : Type} (n B : ℕ) (ax : Fin 2) (A : ℕ → ℕ → K × K)
    (w : K) (s : Store K) : Prop where
  sizes : n ≤ s.len 5
  cells : 2*n ≤ s.len 6
  basis : 2*(n*n) ≤ s.len B
  matrix : s.HoldsEntries (EntryCodec.pair K) ⟨3,0,n,n,n⟩ A
  shift : s.get 7 ax = some w

private theorem Operands.below {K : Type} {n B L : ℕ} {ax : Fin 2} {A : ℕ → ℕ → K × K}
    {w : K} {s t : Store K} (old : Operands n B ax A w s) (hb : 8 < B) (hL : B < L)
    (fr : Store.Below L s t) : Operands n B ax A w t :=
  ⟨(fr 5 (by omega)).1 ▸ old.sizes,(fr 6 (by omega)).1 ▸ old.cells,(fr B hL).1 ▸ old.basis,
    fr.keep (Store.readsOnly_holdsEntries _ _ _ le_rfl)
      (fun _ _ h => by have e : _ = 3 := h.1; omega) old.matrix,
    ((fr 7 (by omega)).2 _).trans old.shift⟩

private theorem Operands.frame {K : Type} {n B : ℕ} {ax : Fin 2} {A : ℕ → ℕ → K × K}
    {w : K} {s t : Store K} (old : Operands n B ax A w s) (hb : 8 < B)
    (fr : Store.EqOff (Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf B) s t) :
    Operands n B ax A w t := by
  have apart {b : ℕ} (h : b = 3 ∨ b = 7) (i) :
      ¬(Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf B) b i := by
    rintro (((e|e)|e)|e) <;> change b = _ at e <;> omega
  exact ⟨fr.len_eq 5 ▸ old.sizes,fr.len_eq 6 ▸ old.cells,fr.len_eq B ▸ old.basis,
    (Store.readsOnly_holdsEntries _ _ _ le_rfl) s t
      (fun _ _ h => fr.get_eq (apart (Or.inl h.1) _)) old.matrix,
    (fr.get_eq (apart (Or.inr rfl) _)).trans old.shift⟩

private theorem read_center {K : Type} {s : Store K} {lo : ℕ} {v : Fin 2 → K}
    (h : ∀ z : Fin 2, s.get 6 (2*lo+z) = some (v z)) :
    s.readBlock 6 (2*lo) 2 = some (List.ofFn v) := by
  refine Store.readBlock_eq_some_iff.mpr ⟨List.length_ofFn,fun i hi => ?_⟩
  interval_cases i <;> first | exact h 0 | exact h 1

/-- A completed parent has its expected rank and center words, and the actual
basis satisfies the local subspace theorem. Skipped scalar parents retain identity. -/
def ScanResult {K : Type} {rs : List (ℕ × ℕ)} (M : Machine K) (dec : K → ℝ)
    (ax : Fin 2) (v : ↥rs.toFinset → Fin 2 → K) (w : K) (A : ℕ → ℕ → K × K)
    (s : ℝ) (q : ℕ → ℝ) (cut : ∀ a : ↥rs.toFinset, 1 < a.val.2 →
      ParentCut (decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2)) (dec (v a ax)) s)
    (a : ↥rs.toFinset) (d : ParentResult K a.val.2) : Prop :=
  if h : 1 < a.val.2 then ∃ Z, d = ParentResult.split M (v a) ax w (cut a h).projector.rank Z ∧
    (cut a h).Accurate dec (q a.val.2) Z
  else d = ParentResult.untouched M (v a) a.val.2

private theorem ScanResult.rank_eq {K : Type} {rs : List (ℕ × ℕ)} {M : Machine K} {dec : K → ℝ}
    {ax : Fin 2} {v : ↥rs.toFinset → Fin 2 → K} {w : K} {A : ℕ → ℕ → K × K}
    {s : ℝ} {q : ℕ → ℝ} {cut : ∀ a : ↥rs.toFinset, 1 < a.val.2 →
      ParentCut (decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2)) (dec (v a ax)) s}
    {a : ↥rs.toFinset} {d : ParentResult K a.val.2} (ok : ScanResult M dec ax v w A s q cut a d) :
    d.rank = if h : 1 < a.val.2 then (cut a h).projector.rank else a.val.2 := by
  unfold ScanResult at ok
  split at ok
  · obtain ⟨Z,rfl,_⟩ := ok
    simp [*,ParentResult.split]
  · simp [*,ParentResult.untouched]

private theorem measure_selected_parent_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {rs : List (ℕ × ℕ)} (pick : ℕ × ℕ) {E : Set Ω}
    (bad : (a : ↥rs.toFinset) → 1 < a.val.2 → Set Ω) {v : ℝ} (hv : 0 ≤ v)
    (bound : ∀ a h, (a.val.2, a.val.1) = pick → μ.real (E ∩ bad a h) ≤ v) :
    μ.real (E ∩ {ω | ∃ (a : ↥rs.toFinset) (h : 1 < a.val.2),
      (a.val.2, a.val.1) = pick ∧ ω ∈ bad a h}) ≤ v := by
  by_cases found : ∃ (a : ↥rs.toFinset), 1 < a.val.2 ∧ (a.val.2,a.val.1) = pick
  · obtain ⟨a,big,chosen⟩ := found
    apply (measureReal_mono ?_).trans (bound a big chosen)
    rintro ω ⟨inE,a',big',same,fail⟩
    have eq := same.trans chosen.symm
    have : a' = a := Subtype.ext (Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))
    subst a'
    exact ⟨inE,fail⟩
  · apply (measureReal_mono (s₂ := ∅) ?_).trans (measureReal_empty.trans_le hv)
    exact fun _ ⟨_,a,h,e,_⟩ => (found ⟨a,h,e⟩).elim

/-- The visible data at the start of a largest-first scan. Only the occupied
center words are specified. The scratch basis may be at any fresh handle. -/
def StartsScan {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (M : Machine K) (dec : K → ℝ) (ax : Fin 2) (w : K) (A : ℕ → ℕ → K × K)
    (span : ℕ → ℕ) (v : ↥rs.toFinset → Fin 2 → K) (start B : ℕ) (m : Mem K) : Prop :=
  m.pos = start ∧ 8 < B ∧ B < m.store.length ∧ n ≤ m.store.len 5 ∧
    2 * n ≤ m.store.len 6 ∧ 2 * (n * n) ≤ m.store.len B ∧
    m.store.HoldsEntries (EntryCodec.pair K) ⟨3, 0, n, n, n⟩ A ∧ m.store.get 7 ax = some w ∧
    m.store.get 4 0 = some (M.lit 0) ∧ (∀ i < n, ∃ z, m.store.get 5 i = some z ∧ dec z = span i) ∧
    StoresLevel hp M m.store B (fun a => ParentResult.untouched M (v a) a.val.2)

/-- Conditional on the incoming state of a separated level, the probability that
the actual scan fails to install all its near-unitary parent bases, correct split
sizes and centers is at most the incoming probability times $n/s^6$. -/
theorem measureReal_bad_conservative_scan_le {K : Type} [Inhabited K] {M : Machine K}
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
    {n b start : ℕ} (hn : 0 < n) (exactN : IsExactNatLit dec M n)
    (ax : Fin 2) (w : K) (A : ℕ → ℕ → K × K) {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (span : ℕ → ℕ) (slot : ∀ a ∈ rs, span a.1 = a.2)
    (used : ∀ i < n, 0 < span i → (i, span i) ∈ rs)
    (v : ↥rs.toFinset → Fin 2 → K)
    (cut : ∀ a : ↥rs.toFinset, 1 < a.val.2 →
      ParentCut (decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2)) (dec (v a ax)) s)
    {E : Set Ωs} (reach : MeasurableSet[Tape.past ξ start] E)
    (hround : ∀ y, |y-dec (round y)| ≤ u*|y|) (hu : 0 ≤ u) (hs : 256 ≤ s)
    (hb : s = 2^b) (hns : (n:ℝ) ≤ s) (huS : u ≤ 1/s^2500)
    (priceBound : ∀ k ≤ n, 0 ≤ price k*u ∧ price k*u ≤ 1/s^2500) (hΩ : s^360 ≤ Ω) :
    let good := ScanResult M dec ax v w A s (fun k => price k*u) cut
    let τ := fun ω i t => round (ξ ω i t)
    μ.real (E ∩ {ω | ¬∀ B m, StartsScan hp M dec ax w A span v start B m →
      Writes .total I (τ ω) visitLevel (Env.frame [n,ax,110*b]
      [(3,0),(5,0),(6,0),(7,ax),(4,0),(B,0)])
      (Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf B)
      (fun y => ∃ d, StoresLevel hp M y.store B d ∧ (∀ a, good a (d a)) ∧
        y.pos = m.pos + ∑ a, (d a).draws ∧ y.store.get 4 0 = some (M.lit 0)) m}) ≤
      μ.real E * (n * (1/s^6)) := by
  classical
  intro good τ
  have := ht.isProbabilityMeasure
  by_cases existsStart : ∃ B m, StartsScan hp M dec ax w A span v start B m
  swap
  · apply (measureReal_mono (s₂ := ∅) ?_).trans (by rw [measureReal_empty]; positivity)
    rintro ω ⟨_,failed⟩
    exact failed (fun B m st => False.elim (existsStart ⟨B,m,st⟩))
  obtain ⟨B₀,m₀,_,hb₀,live₀,sz₀,ce₀,cap₀,A₀,w₀,f₀,_,init₀⟩ := existsStart
  let rank := fun a : ↥rs.toFinset => if h : 1 < a.val.2 then (cut a h).projector.rank else a.val.2
  let pick := fun j => largestPending (pendingAfter n span j) n
  let pos := fun j => start + scanWordsBefore n span rank j
  let D := fun a : ↥rs.toFinset => orientedParent M ax A a.val.1 a.val.2
  let words := fun a (j : ℕ) (ω : Ωs) => cutBasisWords M (fun f => decide (dec f = 0))
    qr solve mm (D a) (v a ax) (110*b) (rank a) (τ ω) (pos j)
  let bad := fun (j : Fin n) => E ∩ {ω | ∃ (a : ↥rs.toFinset) (h : 1 < a.val.2),
    (a.val.2,a.val.1) = pick j ∧
      ¬∃ Z, words a j ω = some Z ∧ (cut a h).Accurate dec (price a.val.2*u) Z}
  have fit (a : ↥rs.toFinset) := (hp.2.1 _ (List.mem_toFinset.mp a.property)).2
  have kle (a : ↥rs.toFinset) : a.val.2 ≤ n := by have := fit a; omega
  have sBound (a : ↥rs.toFinset) : (a.val.2 : ℝ) ≤ s :=
    (by exact_mod_cast kle a : (a.val.2:ℝ) ≤ n).trans hns
  have ranks (a z) (ok : good a z) : z.rank = rank a := ok.rank_eq
  have tail (j : Fin n) : μ.real (bad j) ≤ μ.real E * (1/s^6) := by
    apply measure_selected_parent_le (pick j) _ (by positivity)
    intro a big _
    let x : Mem K := ⟨m₀.store,pos j⟩
    let G := cut a big
    have read := read_center ((init₀.centers a).1 (by exact Nat.zero_lt_of_lt big))
    have hreach : MeasurableSet[Tape.past ξ x.pos] E :=
      Tape.past_mono (Nat.le_add_right start _) _ reach
    have bound := measureReal_bad_conservative_visit_le (m := x) ht gauss round hM one half
      hS cmp lit cast nat sample mul qrOp tr hmul hqr htr (fit a) (exactN.mono (kle a)) ax
      (v a) w A hb₀ live₀ sz₀ ce₀ cap₀ A₀ read w₀ f₀ hM.zero hreach hround hu
      (priceBound _ (kle a)).1
      hs hb (sBound a) huS (priceBound _ (kle a)).2 hΩ G.unit G.condition G.margin
      G.diagonalizes G.size
    apply (measureReal_mono ?_).trans bound
    rintro ω ⟨inE,fail⟩
    refine ⟨inE, ?_⟩
    rintro ⟨Z,word,_,accurate⟩
    apply fail ⟨Z,?_,accurate⟩
    simpa only [words,rank,dif_pos big,D,G,ParentCut.projector,orientedParent,x,τ] using word
  apply (measureReal_mono (s₂ := ⋃ j, bad j) ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun j _ => tail j).trans_eq (by
      simp [mul_assoc,mul_comm])))
  rintro ω ⟨inE,failed⟩
  by_contra none
  apply failed
  rintro B m ⟨atPos,hbasis,live,hsz,hc,hB,hA,hw,flag,size,init⟩
  let keep := Operands n B ax A w
  have initKeep : keep m.store := ⟨hsz,hc,hB,hA,hw⟩
  refine (visitLevel_collects_splits lit nat cmp copy hM.zero hn exactN hbasis live ax w hp span
    slot
    used size v good keep initKeep (fun h st => st.below hbasis live h)
    (fun h st => st.frame hbasis h)
    flag init (fun a small => by simp [good,ScanResult,show ¬1 < a.val.2 by omega]) ?_).mono
      le_rfl (fun _ _ ⟨d,st,ok,p,f,_⟩ => ⟨d,st,ok,p,f⟩)
  intro j hj x a d sel _ processed xPos big aux hf center
  have px : x.pos = pos j := by rw [xPos,atPos,processed.draws_eq v ranks]
  have safe : ¬ω ∈ bad ⟨j,hj⟩ := fun h => none (Set.mem_iUnion.mpr ⟨_,h⟩)
  have someBasis : ∃ Z, words a j ω = some Z ∧ (cut a big).Accurate dec (price a.val.2*u) Z := by
    by_contra fail
    exact safe ⟨inE,a,big,sel,fail⟩
  obtain ⟨Z,word,accurate⟩ := someBasis
  let G := cut a big
  have basisLive : B < x.store.length := Store.lt_length_of_lt_len
    (show 0 < x.store.len B from lt_of_lt_of_le (by positivity) aux.basis)
  obtain ⟨Z',eq,call⟩ := conservative_visit_basis hM one half hS cmp lit cast nat sample mul qrOp
    tr hmul hqr htr (fit a) (exactN.mono (kle a)) ax (v a) w A hbasis basisLive aux.sizes aux.cells
    aux.basis aux.matrix (read_center center) aux.shift hf hM.zero hu (priceBound _ (kle a)).1
    hs hb (sBound a) huS (priceBound _ (kle a)).2 hΩ G.unit G.condition G.margin
        G.diagonalizes G.size (τ ω)
  change cutBasisWords _ _ _ _ _ (D a) _ _ G.projector.rank _ x.pos = some Z' at eq
  rw [px] at eq
  have same : Z' = Z := Option.some.inj (eq.symm.trans (by
    simpa only [words,rank,dif_pos big] using word))
  subst Z'
  exact ⟨G.projector.rank,Z,by simpa only [Fintype.card_fin] using G.projector.rank_le_width,
    by dsimp only [good,ScanResult]; rw [dif_pos big]; exact ⟨Z,rfl,accurate⟩,call⟩

end NLAlib.SpectralSubdivision
