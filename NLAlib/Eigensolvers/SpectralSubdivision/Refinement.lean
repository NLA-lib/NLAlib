/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Level
public import NLAlib.Eigensolvers.SpectralSubdivision.LevelAccuracy
public import NLAlib.Eigensolvers.SpectralSubdivision.Scan

/-!
# The stored level after a rank-dependent scan

The scan determines the child partition, its block basis and the number of random
draws. The same witnesses determine all three products in the native level.

## Main results

* `NLAlib.SpectralSubdivision.subdivideLevel_writes_of_scan` identifies the
  updated full matrices and the size and center words for the next level.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- The data extracted from the scanner before it releases its packed basis. -/
structure LevelRefinement {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (dec : K → ℝ) (good : (a : ↥rs.toFinset) → ParentResult K a.val.2 → Prop) where
  /-- The records in the current physical row order. -/
  records : (a : ↥rs.toFinset) → ParentResult K a.val.2
  /-- The local numerical or geometric conclusion of each visit. -/
  sound : ∀ a, good a (records a)
  /-- Every split takes place within its parent. -/
  rank_le : ∀ a, (records a).rank ≤ a.val.2
  /-- The basis operand read by the native multiplication. -/
  basis : Matrix (Fin n) (Fin n) (K × K)
  /-- The decoded operand contains each local basis and zeros between parents. -/
  assembled : decodeMatrix dec basis =
    assembledBasis hp (fun a => decodeMatrix dec (records a).basis)
  /-- Word sizes at every row, zero at unoccupied slots. -/
  span : ℕ → ℕ
  /-- Every child has its own size at its starting row. -/
  slot : ∀ c ∈ childRanges rs (fun a => (records a).rank), span c.1 = c.2
  /-- Positive size words represent occupied children. -/
  used : ∀ i < n, 0 < span i → (i, span i) ∈ childRanges rs (fun a => (records a).rank)

/-- The persistent status, child sizes and child centers of a completed scan. -/
def LevelRefinement.Stored {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)} {hp : IsRangePartition n rs}
    {dec : K → ℝ} {good} (R : LevelRefinement hp dec good) (M : Machine K) (s : Store K) : Prop :=
  s.get 4 0 = some (M.lit 0) ∧
    (∀ i < n, s.get 5 i = some (M.lit ((R.span i : ℕ) : ℚ))) ∧
    StoresChildCenters s rs (fun a => (R.records a).rank)
      (fun a => (R.records a).left) (fun a => (R.records a).right)

private theorem LevelRefinement.stored_reads {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)}
    {hp : IsRangePartition n rs} {dec : K → ℝ} {good} (R : LevelRefinement hp dec good)
    (M : Machine K) : Store.ReadsOnly (fun b _ => 4 ≤ b ∧ b ≤ 7) (R.Stored M) := by
  rintro s t agree ⟨fl, sz, ce⟩
  exact ⟨(agree 4 0 (by decide)).trans fl,fun i hi =>
    (agree 5 i (show 4 ≤ 5 ∧ 5 ≤ (7:ℕ) by decide)).trans (sz i hi),
    fun a => ⟨fun h z => (agree 6 _ (show 4 ≤ 6 ∧ 6 ≤ (7:ℕ) by decide)).trans ((ce a).1 h z),
      fun h z => (agree 6 _ (show 4 ≤ 6 ∧ 6 ≤ (7:ℕ) by decide)).trans ((ce a).2 h z)⟩⟩

/-- The physical scan data determine a partition and the packed full basis simultaneously. -/
theorem StoresLevel.refinement {K : Type} [Inhabited K] {n buf : ℕ} {rs : List (ℕ × ℕ)}
    {hp : IsRangePartition n rs} {s : Store K} {M : Machine K} {dec : K → ℝ}
    (hz : dec (M.lit 0) = 0)
    {d : (a : ↥rs.toFinset) → ParentResult K a.val.2}
    (st : StoresLevel hp M s buf d) (hr : ∀ a, (d a).rank ≤ a.val.2)
    {good : (a : ↥rs.toFinset) → ParentResult K a.val.2 → Prop} (ok : ∀ a, good a (d a))
    (flag : s.get 4 0 = some (M.lit 0)) :
    ∃ R : LevelRefinement hp dec good, R.records = d ∧ R.Stored M s ∧
      s.readBlock buf 0 (2*(n*n)) = some ((EntryCodec.pair K).packFinMatrix R.basis) := by
  obtain ⟨sp, slot, used, words⟩ := st.sizes.partition hp
  obtain ⟨B, read, eq⟩ := st.bases.readBlock dec hz
  exact ⟨⟨d,ok,hr,B,eq,sp,slot,used⟩,rfl,⟨flag,words,st.centers⟩,read⟩

/-- Store-level result of one full similarity, using the ranks, basis and positions
produced by the parent visits. -/
def LevelRefinement.Output {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)} {hp : IsRangePartition n rs}
    {dec : K → ℝ} {good} (R : LevelRefinement hp dec good) (M : Machine K) (mm : MatMulMap (K × K))
    (Q S : Matrix (Fin n) (Fin n) (K × K)) (axis : ℕ) (rad : K) (before out : Mem K) : Prop :=
  let C := EntryCodec.pair K
  let children := childRanges rs (fun a => (R.records a).rank)
  out.pos = before.pos + ∑ a, (R.records a).draws ∧ (R.Stored M out.store ∧
    ∀ i, out.store.get 7 i = (before.store.upd 7 axis (M.mul rad (M.lit (1/2)))).get 7 i) ∧
  out.store.get 8 0 = some (if ∀ a ∈ children, a.2 = 1 then M.lit 1 else M.lit 0) ∧
  out.store.readBlock 2 0 (2 * (n * n)) = some (C.packFinMatrix (mm Q R.basis)) ∧
  ∃ T : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock 3 0 (2 * (n * n)) =
    some (C.packFinMatrix T) ∧ decodeMatrix dec T = truncateToBlocks (rangeLabel children)
      (decodeMatrix dec (mm (mm (adjointWords M R.basis) S) R.basis))

/-- The actual outputs of the scan fix the dimensions and basis of the full level. Its
three products, final status and occupied cells use exactly that same partition. -/
theorem subdivideLevel_writes_of_scan {K : Type} [Inhabited K] {M : Machine K} (dec : K → ℝ)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K}
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hS : IsScalar M I) (hCmp : IsCmp dec I) (hNat : IsToNat dec I)
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hz : dec (M.lit 0) = 0)
    {m : Mem K} {n axis steps : ℕ} (hl : 8 < m.store.length) (hnat : IsExactNatLit dec M n)
    (Q S : Matrix (Fin n) (Fin n) (K × K)) (rad : K)
    (hQ : m.store.readBlock 2 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix Q))
    (hMat : m.store.readBlock 3 0 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix S))
    (hcQ : 2 * (n * n) ≤ m.store.len 2) (hcS : 2 * (n * n) ≤ m.store.len 3)
    (hRad : m.store.get 7 axis = some rad) (hDone : 0 < m.store.len 8)
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (good : (a : ↥rs.toFinset) → ParentResult K a.val.2 → Prop)
    (rank : ∀ a (d : ParentResult K a.val.2), good a d → d.rank ≤ a.val.2) :
    let C := EntryCodec.pair K
    let b := m.store.length
    let Id := Matrix.of fun i j : Fin n => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    let V := Store.inBuf 4 ⊔ Store.inBuf 5 ⊔ Store.inBuf 6 ⊔ Store.inBuf b
    (∀ x : Mem K, x.pos = m.pos → x.store.length = b + 4 →
      Store.Below b (m.store.upd 7 axis (M.mul rad (M.lit (1/2)))) x.store →
      x.store.readBlock b 0 (2 * (n * n)) = some (C.packFinMatrix Id) →
      Writes .total I τ visitLevel
        (Env.frame [n,axis,steps] [(3,0),(5,0),(6,0),(7,axis),(4,0),(b,0)])
        V (fun y => ∃ d, StoresLevel hp M y.store b d ∧ (∀ a, good a (d a)) ∧
          y.pos = x.pos + ∑ a, (d a).draws ∧ y.store.get 4 0 = some (M.lit 0)) x) →
    Writes .total I τ subdivideLevel
      (Env.frame [n,axis,steps] [(3,0),(2,0),(5,0),(6,0),(7,0),(4,0),(8,0)])
      (fun b _ => 2 ≤ b ∧ b ≤ 8)
      (fun out => ∃ R : LevelRefinement hp dec good, R.Output M mm Q S axis rad m out) m := by
  intro C b Id V scan
  let children := fun R : LevelRefinement hp dec good =>
    childRanges rs (fun a => (R.records a).rank)
  have part (R : LevelRefinement hp dec good) :=
    (childRanges_partition hp (fun a => (R.records a).rank) R.rank_le).1
  let radii := fun s : Store K => ∀ i,
    s.get 7 i = (m.store.upd 7 axis (M.mul rad (M.lit (1/2)))).get 7 i
  have metadata (R : LevelRefinement hp dec good) :
      Store.ReadsOnly (fun b _ => 4 ≤ b ∧ b ≤ 7) (fun s => R.Stored M s ∧ radii s) := by
    rintro t t' agree ⟨stored,rad₀⟩
    exact ⟨R.stored_reads M t t' agree stored,fun i =>
      (agree 7 i (show 4 ≤ 7 ∧ 7 ≤ (7:ℕ) by decide)).trans (rad₀ i)⟩
  refine levelWith_writes_of_scan (ι := LevelRefinement hp dec good) dec mm qr hS hCmp hNat hMM hz
    hl Q S rad hQ hMat hcQ hcS hRad hDone (fun R => R.basis)
    (fun R => m.pos + ∑ a, (R.records a).draws) children part (fun R => R.span)
    (fun R => R.slot) (fun R => R.used) visitLevel (fun R s => R.Stored M s ∧ radii s)
    metadata ?_
  intro x px lx old id
  refine (scan x px lx old id).mono le_rfl ?_
  rintro y fr ⟨d,st,ok,py,flag⟩
  obtain ⟨R,eq,stored,basis⟩ := st.refinement hz (fun a => rank a _ (ok a)) ok flag
  refine ⟨R,by rw [eq,← px]; exact py,⟨_,flag,hz⟩,?_,basis,stored,fun i => ?_⟩
  case refine_2 =>
    apply Eq.trans _ ((old 7 (by omega)).2 _)
    apply fr.get_eq
    rintro (((h|h)|h)|h) <;> change 7 = _ at h <;> omega
  intro i hi
  have bound : R.span i ≤ n := by
    by_cases h : 0 < R.span i
    · have fit := ((part R).2.1 _ (R.used _ hi h)).2
      dsimp only at fit
      omega
    · omega
  exact ⟨_,stored.2.1 i hi,hnat _ bound⟩

/-- The full matrix and every child in the partition returned by the native level obey
the numerical budgets for that level on the same tape. -/
theorem LevelRefinement.tracked {K : Type} {M : Machine K} {n j : ℕ} (hn : 0 < n)
    {rs : List (ℕ × ℕ)} {hp : IsRangePartition n rs} {dec : K → ℝ} {good}
    (R : LevelRefinement hp dec good) (V : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ)
    {s u Ω : ℝ} (hs : 256 ≤ s) {price : ℕ → ℝ} {mm : MatMulMap (K × K)}
    (model : StdModel u dec M) (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (Q S T : Matrix (Fin n) (Fin n) (K × K))
    (hS : (decodeMatrix dec S).BlockTriangular (rangeLabel rs))
    (hq : 0 ≤ price n * u) (hqS : price n * u ≤ 1/s^2500) (hΩ : s^360 ≤ Ω)
    (root : Matrix (Fin n) (Fin n) ℂ) (rootBound : specNorm root ≤ 3/2)
    (prev : IsTrackedUnitarySimilar (6*j/s^2500) (34*j*n/s^150) 1 root
      (decodeMatrix dec Q) (decodeMatrix dec S))
    (hsmall : 6*j/s^2500 ≤ 1) (hback : 34*j*n/s^150 ≤ 1/2)
    (unit : ∀ a, HasOrthonormalCols (V a))
    (near : ∀ a, specNorm (V a - decodeMatrix dec (R.records a).basis) ≤ 1/s^2500) :
    let rank := fun a => (R.records a).rank
    let label := rangeLabel (N := n) (childRanges rs rank)
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    let D := fun a => (V a)ᴴ * (decodeMatrix dec S).submatrix (row a) (row a) * V a
    (∀ a, specNorm ((D a).submatrix ((↑) : {i : Fin a.val.2 // rank a ≤ i.val} → Fin a.val.2)
      (Fin.castLE (R.rank_le a))) ≤ 4/s^150) →
    decodeMatrix dec T = truncateToBlocks label
      (decodeMatrix dec (mm (mm (adjointWords M R.basis) S) R.basis)) →
    (decodeMatrix dec T).BlockTriangular label ∧
      IsTrackedUnitarySimilar (6*(j+1)/s^2500) (34*(j+1)*n/s^150) 1 root
        (decodeMatrix dec (mm Q R.basis)) (decodeMatrix dec T) ∧
      ∀ (a : ↥rs.toFinset) {k : ℕ} (e : Fin k ↪ Fin a.val.2),
        (∀ i j, label (row a (e i)) = label (row a (e j))) →
        specNorm ((decodeMatrix dec T).submatrix (row a ∘ e) (row a ∘ e) -
          (D a).submatrix e e) ≤ 30/s^150 := by
  intro rank label row D coupling output
  have adj : (adjointWords M R.basis).map (decodeComplex dec) = (decodeMatrix dec R.basis)ᴴ := by
    ext i j : 1
    exact Complex.ext rfl (model.neg _)
  have labels : label = splitLabels hp rank := (childRanges_partition hp rank R.rank_le).2
  rw [output,labels]
  exact conservative_level_errors hn hp rank R.rank_le V _ hs unit near _ hmul Q S R.basis
    (adjointWords M R.basis) adj R.assembled hS hq hqS hΩ root rootBound prev hsmall hback coupling

end NLAlib.SpectralSubdivision
