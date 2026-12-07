/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Visit
public import NLAlib.Eigensolvers.SpectralSubdivision.Accuracy
public import NLAlib.Matrix.Norms.Block
public import NLAlib.Matrix.QRIteration.DeflationRanges

/-!
# Assembling unitary witnesses on variable-size diagonal blocks

A range partition identifies each full matrix index with its parent and a local row
index. The spectral norm of the assembled error is bounded by the largest local error,
independently of the number and sizes of the parents.

## Main results

* `NLAlib.SpectralSubdivision.assembledBasis_unitary_and_error` transfers the per-cut QR
  witnesses to a single exactly unitary full basis at the same error budget.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

private theorem block_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ a, Fintype (α a)] (A : ∀ a, Matrix (α a) (α a) ℂ)
    (x : (Σ a, α a) → ℂ) (a : ι) (i : α a) :
    (Matrix.blockDiagonal' A *ᵥ x) ⟨a,i⟩ = (A a *ᵥ fun j => x ⟨a,j⟩) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single a]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro c h
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ h.symm, zero_mul]

private theorem specNorm_blocks_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ a, Fintype (α a)] (A : ∀ a, Matrix (α a) (α a) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ a, specNorm (A a) ≤ ε) :
    specNorm (Matrix.blockDiagonal' A) ≤ ε := by
  refine (specNorm_le_iff hε).2 fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have bound := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_toLp_mulVec_le (A a) fun j => x ⟨a,j⟩).trans
      (mul_le_mul_of_nonneg_right (h a) (norm_nonneg _))) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at bound
  simpa only [PiLp.toLp_apply, block_mulVec, Finset.mul_sum] using bound

/-- Global row coordinates for the individual rows of a range partition. -/
noncomputable def partitionRows {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) :
    (Σ a : ↥rs.toFinset, Fin a.val.2) ≃ Fin n := by
  let f := fun p : Σ a : ↥rs.toFinset, Fin a.val.2 => (⟨p.1.val.1 + p.2, by
    have := (hp.2.1 p.1.val (List.mem_toFinset.mp p.1.property)).2
    have := p.2.isLt
    omega⟩ : Fin n)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    have he := congrArg Fin.val h
    change a.val.1 + i = b.val.1 + j at he
    have hi := i.isLt
    have hj := j.isLt
    obtain ⟨r, _, uniq⟩ := hp.2.2 _ (f ⟨a,i⟩).isLt
    have ha := uniq a.val ⟨List.mem_toFinset.mp a.property, Nat.le_add_right _ _,
      Nat.add_lt_add_left hi _⟩
    have hb := uniq b.val ⟨List.mem_toFinset.mp b.property, by change _ ≤ a.val.1 + i; omega,
      by change a.val.1 + i < _; omega⟩
    obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
    obtain rfl : i = j := Fin.ext (Nat.add_left_cancel he)
    rfl
  · intro i
    obtain ⟨r, ⟨hr,hlo,hhi⟩, _⟩ := hp.2.2 i i.isLt
    let a : ↥rs.toFinset := ⟨r, List.mem_toFinset.mpr hr⟩
    refine ⟨⟨a, ⟨i-r.1, by change i.val-r.1 < r.2; omega⟩⟩, Fin.ext ?_⟩
    change r.1 + (i.val-r.1) = i.val
    omega

/-- A square block-diagonal matrix in the original row order of the partition. -/
noncomputable def assembledBasis {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.blockDiagonal' Z).submatrix (partitionRows hp).symm (partitionRows hp).symm

/-- Once the native visits have installed each local basis, the complete packed operand
used by the three full products decodes to their block direct sum. The cross-parent
words come from the zero entries of the initial identity and the visit footprints. -/
theorem readBlock_assembledBasis_of_entries {K : Type} [Inhabited K] {s : Ops.Store K} {buf n : ℕ}
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (dec : K → ℝ) (zero : K)
    (hz : dec zero = 0) (Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) (K × K))
    (held : ∀ a (i j : Fin a.val.2) (z : Fin 2),
      s.get buf (2 * ((a.val.1 + j) * n + (a.val.1 + i)) + z) =
        some ((Ops.EntryCodec.pair K).words (Z a i j) z))
    (cross : ∀ (i j : Fin n), ((partitionRows hp).symm i).fst ≠ ((partitionRows hp).symm j).fst →
      ∀ z : Fin 2, s.get buf (2 * (j * n + i) + z) = some zero) :
    ∃ B : Matrix (Fin n) (Fin n) (K × K),
      s.readBlock buf 0 (2 * (n * n)) = some ((Ops.EntryCodec.pair K).packFinMatrix B) ∧
      decodeMatrix dec B = assembledBasis hp (fun a => decodeMatrix dec (Z a)) := by
  classical
  let : Zero (K × K) := ⟨(zero, zero)⟩
  let C := Ops.EntryCodec.pair K
  let e := (partitionRows hp).symm
  let B := (Matrix.blockDiagonal' Z).submatrix e e
  have get (i j : Fin n) (z : Fin 2) :
      s.get buf (2 * (j * n + i) + z) = some (C.words (B i j) z) := by
    obtain ⟨⟨a,i⟩, rfl⟩ := (partitionRows hp).surjective i
    obtain ⟨⟨b,j⟩, rfl⟩ := (partitionRows hp).surjective j
    by_cases hab : a = b
    · subst b
      simp only [B, e, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.blockDiagonal'_apply_eq]
      exact held a i j z
    · have h := cross (partitionRows hp ⟨a,i⟩) (partitionRows hp ⟨b,j⟩) (by simpa using hab) z
      simp only [B, e, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.blockDiagonal'_apply_ne _ _ _ hab]
      fin_cases z <;> exact h
  let f := fun i j : ℕ => if hi : i < n then if hj : j < n then B ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have hst : s.HoldsEntries C ⟨buf,0,n,n,n⟩ f := by
    intro i hi j hj z
    simpa [f,hi,hj,C,Ops.EntryCodec.pair] using get ⟨i,hi⟩ ⟨j,hj⟩ z
  refine ⟨B, ?_, ?_⟩
  · have he : Matrix.of (fun i j => B i j) = B := by ext i j : 1; rfl
    simpa [f, C, Ops.EntryCodec.pair, Nat.mul_comm, he] using hst.readBlock_packFinMatrix rfl
  · ext i j : 1
    obtain ⟨⟨a,i⟩, rfl⟩ := (partitionRows hp).surjective i
    obtain ⟨⟨b,j⟩, rfl⟩ := (partitionRows hp).surjective j
    by_cases hab : a = b
    · subst b
      simp [B, e, assembledBasis, decodeMatrix]
    · simp only [B, e, assembledBasis, decodeMatrix, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hab]
      exact Complex.ext hz hz

/-- Assemble the full operand directly from the column segments installed by each visit. -/
theorem readBlock_assembledBasis {K : Type} [Inhabited K] {s : Ops.Store K} {buf n : ℕ}
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (dec : K → ℝ) (zero : K)
    (hz : dec zero = 0) (Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) (K × K))
    (held : ∀ a, StoresBasisBlock s buf n a.val.1 a.val.2 ((Ops.EntryCodec.pair K).packFinMatrix
      (Z a)))
    (cross : ∀ (i j : Fin n), ((partitionRows hp).symm i).fst ≠ ((partitionRows hp).symm j).fst →
      ∀ z : Fin 2, s.get buf (2 * (j * n + i) + z) = some zero) :
    ∃ B : Matrix (Fin n) (Fin n) (K × K),
      s.readBlock buf 0 (2 * (n * n)) = some ((Ops.EntryCodec.pair K).packFinMatrix B) ∧
      decodeMatrix dec B = assembledBasis hp (fun a => decodeMatrix dec (Z a)) :=
  readBlock_assembledBasis_of_entries hp dec zero hz Z (fun a => (held a).get) cross

/-- Local QR witnesses for disjoint parents of arbitrary orders yield an exactly unitary
full basis at the same spectral-norm distance from the assembled stored basis. -/
theorem assembledBasis_unitary_and_error {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (V Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (ho : ∀ a, HasOrthonormalCols (V a))
    (hn : ∀ a, specNorm (V a - Z a) ≤ ε) :
    HasOrthonormalCols (assembledBasis hp V) ∧
      specNorm (assembledBasis hp Z - assembledBasis hp V) ≤ ε := by
  classical
  let e := (partitionRows hp).symm
  have hV : (Matrix.blockDiagonal' V)ᴴ * Matrix.blockDiagonal' V = 1 := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have hid : (fun a => (V a)ᴴ * V a) =
        (1 : (a : ↥rs.toFinset) → Matrix (Fin a.val.2) (Fin a.val.2) ℂ) :=
      funext fun a => hasOrthonormalCols_iff.mp (ho a)
    rw [hid, Matrix.blockDiagonal'_one]
  constructor
  · rw [hasOrthonormalCols_iff]
    change ((Matrix.blockDiagonal' V).submatrix e e)ᴴ * (Matrix.blockDiagonal' V).submatrix e e = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_one_equiv]
  · change specNorm ((Matrix.blockDiagonal' Z).submatrix e e -
      (Matrix.blockDiagonal' V).submatrix e e) ≤ ε
    change specNorm ((Matrix.blockDiagonal' Z - Matrix.blockDiagonal' V).submatrix e e) ≤ ε
    rw [← Matrix.blockDiagonal'_sub]
    exact (specNorm_submatrix_le _ e.injective e.injective).trans <|
      specNorm_blocks_le _ hε (fun a => (specNorm_sub_comm _ _).le.trans (hn a))

private def lowerCoupling {k : ℕ} (r : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ := fun i j => if j.val < r ∧ r ≤ i.val then A i j else 0

private theorem specNorm_lowerCoupling_le {k r : ℕ} (hr : r ≤ k) (A : Matrix (Fin k) (Fin k) ℂ) :
    specNorm (lowerCoupling r A) ≤
      specNorm (A.submatrix ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr)) := by
  classical
  let p := fun i : Fin k => i.val < r
  let e := Equiv.sumCompl p
  let t := (Equiv.sumComm _ _).trans e
  let D := A.submatrix ((↑) : {i : Fin k // ¬ p i} → Fin k) ((↑) : {i : Fin k // p i} → Fin k)
  let Z : Matrix {i : Fin k // p i} {i : Fin k // ¬ p i} ℂ := 0
  have he : lowerCoupling r A = (Matrix.fromBlocks D 0 0 Z).submatrix t.symm e.symm := by
    ext i j : 1
    obtain ⟨i, rfl⟩ := t.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · simp [t,e,lowerCoupling, p, show r ≤ i.val.val from Nat.le_of_not_gt i.property,
        show j.val.val < r from j.property,D]
    · simp [t,e,lowerCoupling, p, show ¬j.val.val < r from j.property]
    · simp [t,e,lowerCoupling, p, show ¬r ≤ i.val.val from Nat.not_le_of_gt i.property]
    · simp [t,e,lowerCoupling, p, show ¬j.val.val < r from j.property,Z]
  let row := fun i : {i : Fin k // ¬ p i} =>
    (⟨i.val,Nat.le_of_not_gt i.property⟩ : {i : Fin k // r ≤ i.val})
  let col := fun i : {i : Fin k // p i} => (⟨i.val.val,i.property⟩ : Fin r)
  have hd : specNorm D ≤ _ := specNorm_submatrix_le
    (A.submatrix ((↑) : {i : Fin k // r ≤ i.val} → Fin k) (Fin.castLE hr))
    (r := row) (c := col)
    (fun _ _ h => Subtype.ext (congrArg (fun z : {i : Fin k // r ≤ i.val} => z.val) h))
    (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun z : Fin r => z.val) h)))
  rw [he]
  refine (specNorm_submatrix_le _ t.symm.injective e.symm.injective).trans ?_
  simpa only [Z, specNorm_fromBlocks_zero₁₂_zero₂₁, specNorm_zero,
    max_eq_left (specNorm_nonneg _)] using hd

/-- Refined block starts after each parent cuts at its computed rank. Empty left or
right blocks use the original start for every row in the surviving child. -/
noncomputable def splitLabels {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (r : ↥rs.toFinset → ℕ) (i : Fin n) : ℕ :=
  let z := (partitionRows hp).symm i
  if z.2.val < r z.1 then z.1.val.1 else z.1.val.1 + r z.1

/-- The label used by the native truncation loop on the refined partition agrees
row by row with the two children of each original parent, including endpoint ranks. -/
theorem rangeLabel_eq_splitLabels {n : ℕ} {rs cs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) (hc : IsRangePartition n cs)
    (r : ↥rs.toFinset → ℕ) (hr : ∀ a, r a ≤ a.val.2)
    (left : ∀ a, 0 < r a → (a.val.1, r a) ∈ cs)
    (right : ∀ a, r a < a.val.2 → (a.val.1 + r a, a.val.2 - r a) ∈ cs) :
    rangeLabel cs = splitLabels hp r := by
  funext i
  obtain ⟨⟨a,i⟩, rfl⟩ := (partitionRows hp).surjective i
  let lab := fun z : Σ a : ↥rs.toFinset, Fin a.val.2 =>
    if z.2.val < r z.1 then z.1.val.1 else z.1.val.1 + r z.1
  change _ = lab ((partitionRows hp).symm (partitionRows hp ⟨a,i⟩))
  rw [Equiv.symm_apply_apply]
  have hi := i.isLt
  have ha := hr a
  by_cases h : i.val < r a
  · change _ = if i.val < r a then _ else _
    rw [if_pos h]
    exact hc.rangeLabel_eq (left a (by omega)) (Nat.le_add_right _ _) (Nat.add_lt_add_left h _)
  · change _ = if i.val < r a then _ else _
    rw [if_neg h]
    apply hc.rangeLabel_eq (right a (by omega))
    · change a.val.1 + r a ≤ a.val.1 + i.val
      omega
    · change a.val.1 + i.val < (a.val.1 + r a) + (a.val.2 - r a)
      omega

/-- Truncating a parent-block triangular matrix after simultaneous cuts discards only
the lower-left child coupling of each parent. A common spectral-norm bound on those
rectangular couplings bounds the whole discarded matrix, with no dimension factor. -/
theorem specNorm_truncateToBlocks_sub_le_of_couplings {n : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) (r : ↥rs.toFinset → ℕ) (hr : ∀ a, r a ≤ a.val.2)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular (rangeLabel rs))
    {ε : ℝ} (hε : 0 ≤ ε) :
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    (∀ a : ↥rs.toFinset, specNorm (((S.submatrix (row a) (row a)).submatrix
      ((↑) : {i : Fin a.val.2 // r a ≤ i.val} → Fin a.val.2) (Fin.castLE (hr a)))) ≤ ε) →
    specNorm (truncateToBlocks (splitLabels hp r) S - S) ≤ ε := by
  intro row hc
  let D := fun a : ↥rs.toFinset => lowerCoupling (r a) (S.submatrix (row a) (row a))
  have start (a : ↥rs.toFinset) (i : Fin a.val.2) : rangeLabel rs (row a i) = a.val.1 :=
    hp.rangeLabel_eq (List.mem_toFinset.mp a.property) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left i.isLt _)
  have label (a : ↥rs.toFinset) (i : Fin a.val.2) : splitLabels hp r (row a i) =
      if i.val < r a then a.val.1 else a.val.1 + r a := by
    let lab := fun z : Σ a : ↥rs.toFinset, Fin a.val.2 =>
      if z.2.val < r z.1 then z.1.val.1 else z.1.val.1 + r z.1
    exact congrArg lab ((partitionRows hp).symm_apply_apply ⟨a,i⟩)
  have eq : truncateToBlocks (splitLabels hp r) S - S = -assembledBasis hp D := by
    ext i j : 1
    obtain ⟨⟨a,i⟩, rfl⟩ := (partitionRows hp).surjective i
    obtain ⟨⟨b,j⟩, rfl⟩ := (partitionRows hp).surjective j
    change (if splitLabels hp r (row b j) < splitLabels hp r (row a i) then 0 else
      S (row a i) (row b j)) -
      S (row a i) (row b j) = _
    rw [label,label]
    simp only [assembledBasis,Matrix.neg_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    by_cases hab : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      have compare : ((if j.val < r a then a.val.1 else a.val.1 + r a) <
          if i.val < r a then a.val.1 else a.val.1 + r a) ↔ j.val < r a ∧ r a ≤ i.val := by
        split_ifs <;> omega
      simp only [compare,D,lowerCoupling,Matrix.submatrix_apply]
      split <;> simp [row]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, neg_zero]
      by_cases cut : (if j.val < r b then b.val.1 else b.val.1 + r b) <
          (if i.val < r a then a.val.1 else a.val.1 + r a)
      · rw [if_pos cut]
        have hdis := hp.disjoint (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
          (fun h => hab (Subtype.ext h))
        have ha := hr a
        have hb := hr b
        have hi := i.isLt
        have hj := j.isLt
        have hlt : b.val.1 < a.val.1 := by split_ifs at cut <;> omega
        have hzero : S (row a i) (row b j) = 0 := hS (by rwa [start,start])
        rw [hzero,sub_zero]
      · rw [if_neg cut, sub_self]
  rw [eq,specNorm_neg]
  exact (specNorm_submatrix_le _ (partitionRows hp).symm.injective
    (partitionRows hp).symm.injective).trans
      (specNorm_blocks_le D hε fun a => (specNorm_lowerCoupling_le (hr a) _).trans (hc a))

private theorem right_basis_block {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (a b : ↥rs.toFinset) :
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    (A * assembledBasis hp Z).submatrix (row a) (row b) =
      A.submatrix (row a) (row b) * Z b := by
  intro row
  ext i j : 1
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← (partitionRows hp).sum_comp]
  simp only [← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · simp [row,assembledBasis]
  · intro c hc
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [row,assembledBasis,Matrix.blockDiagonal'_apply_ne _ _ _ hc]

/-- Each parent pair of an assembled similarity equals the corresponding local
left and right transformations of its original block. -/
theorem assembledBasis_similarity_block {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (V : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (a b : ↥rs.toFinset) :
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    ((assembledBasis hp V)ᴴ * A * assembledBasis hp V).submatrix (row a) (row b) =
      (V a)ᴴ * A.submatrix (row a) (row b) * V b := by
  intro row
  rw [right_basis_block]
  congr 1
  have h := congrArg Matrix.conjTranspose (right_basis_block hp V Aᴴ b a)
  simpa only [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using h

/-- A numerical level bound from the actual parent block orders and local angle
witnesses. Each parent's lower-left coupling is bounded in the same unitary basis
that approximates its stored QR. The summed work or number of parents does not enter
the operator-norm loss in the global truncation. [Colbrook2026, Section 7]. -/
theorem isTrackedUnitarySimilar_of_parent_cuts {n : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) (r : ↥rs.toFinset → ℕ) (hr : ∀ a, r a ≤ a.val.2)
    (V Z : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ)
    {ε ρ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hρ : 0 ≤ ρ)
    (ho : ∀ a, HasOrthonormalCols (V a)) (hn : ∀ a, specNorm (V a - Z a) ≤ ε)
    {E : Type} (dec : E → ℂ) {u Ω : ℝ} {μ : ℕ → ℝ} {mm : MatMulMap E}
    (hmul : IsMatMulErr dec u 0 Ω μ mm) (Q S B H : Matrix (Fin n) (Fin n) E)
    (hH : H.map dec = (B.map dec)ᴴ) (hB : B.map dec = assembledBasis hp Z)
    (hS : (S.map dec).BlockTriangular (rangeLabel rs))
    (hq : 0 ≤ μ n * u) (hq₁ : μ n * u ≤ 1)
    (hSΩ : 8 * specNorm (S.map dec) ≤ Ω) (hQΩ : 2 * specNorm (Q.map dec) ≤ Ω) :
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    (∀ a : ↥rs.toFinset, specNorm (((V a)ᴴ * (S.map dec).submatrix (row a) (row a) * V a).submatrix
      ((↑) : {i : Fin a.val.2 // r a ≤ i.val} → Fin a.val.2) (Fin.castLE (hr a))) ≤ ρ) →
    let S' := truncateToBlocks (splitLabels hp r) ((mm (mm H S) B).map dec)
    S'.BlockTriangular (splitLabels hp r) ∧ IsTrackedUnitarySimilar (2 * (μ n * u) + ε)
      (√(n : ℝ) * ((12 * (μ n * u) + 3 * ε) * specNorm (S.map dec)) + ρ)
      (Q.map dec) (S.map dec) ((mm Q B).map dec) S' := by
  intro row hcoupling
  obtain ⟨unitary, hdist⟩ := assembledBasis_unitary_and_error hp V Z hε ho hn
  let W := assembledBasis hp V
  have lab (a : ↥rs.toFinset) (i : Fin a.val.2) : rangeLabel rs (row a i) = a.val.1 :=
    hp.rangeLabel_eq (List.mem_toFinset.mp a.property) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left i.isLt _)
  have off {a b : ↥rs.toFinset} (i : Fin a.val.2) (j : Fin b.val.2) (hab : a ≠ b) :
      W (row a i) (row b j) = 0 := by
    simp [W,row,assembledBasis,Matrix.blockDiagonal'_apply_ne _ _ _ hab]
  have hW : W.BlockTriangular (rangeLabel rs) ∧ Wᴴ.BlockTriangular (rangeLabel rs) := by
    constructor <;> intro i j hij <;>
      obtain ⟨⟨a,i⟩, rfl⟩ := (partitionRows hp).surjective i <;>
      obtain ⟨⟨b,j⟩, rfl⟩ := (partitionRows hp).surjective j <;>
      change rangeLabel rs (row b j) < rangeLabel rs (row a i) at hij <;>
      rw [lab, lab] at hij
    · exact off i j (fun h => hij.ne (congrArg (fun x : ↥rs.toFinset => x.val.1) h.symm))
    · rw [Matrix.conjTranspose_apply, off j i (fun h =>
        hij.ne (congrArg (fun x : ↥rs.toFinset => x.val.1) h)),star_zero]
  have loss := specNorm_truncateToBlocks_sub_le_of_couplings hp r hr
    (Wᴴ * S.map dec * W) ((hW.2.mul hS).mul hW.1) hρ (fun a => by
      rw [assembledBasis_similarity_block hp V (S.map dec) a a]
      exact hcoupling a)
  exact isTrackedUnitarySimilar_of_level_products dec hmul Q S B H hH W unitary
    (hB ▸ hdist) hε₁ hq hq₁ hSΩ hQΩ (splitLabels hp r) loss

end NLAlib.SpectralSubdivision
