/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Accuracy
public import NLAlib.Eigensolvers.SpectralSubdivision.BlockSpectrum
public import NLAlib.Ops.Logic.EntryRows
public import NLAlib.Ops.Logic.IndexLiteral
public import NLAlib.Ops.Logic.Step
public import NLAlib.Matrix.QRIteration.DeflationRanges

/-!
# Subdivision partition truncation and completion

The native loop reads the lengths from live storage. Each positive length identifies a
rectangle below its columns, where the loop clears both words of every complex entry.

## Main results

* `NLAlib.SpectralSubdivision.truncateBlocks_writes` computes both the truncated matrix
  and the completion flag from the stored sizes.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

private theorem clear_below_block {K : Type} {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) {τ : Tape K}
    {m : Mem K} {ρ : Env} {S : ℕ × ℕ} {n lo span : ℕ} (hfit : lo + span ≤ n)
    {cols rows : IExp} {word : Operand} (hc : cols.eval ρ.idx = some span)
    (hr : ∀ j, rows.eval (ρ.pushIdx j).idx = some (n - (lo + span)))
    (hw : ∀ j i w, word.eval (((ρ.pushIdx j).pushIdx i).pushIdx w) =
      some (S.1, S.2 + (2 * ((lo + j) * n + lo + span + i) + w)))
    (A : ℕ → ℕ → K × K) (hA : m.store.HoldsEntries (EntryCodec.pair K)
      ⟨S.1, S.2, n, n, n⟩ A) (cap : S.2 + 2 * (n * n) ≤ m.store.len S.1) :
    Writes .total I τ (.loop cols (.loop rows (.loop (.const 2)
        (.call (Has.inj (ScalarOp.lit 0)) [] [] [word])))) ρ (Store.inBlock S.1 S.2 (2 * (n * n)))
      (fun out => out.pos = m.pos ∧ out.store.HoldsEntries (EntryCodec.pair K)
        ⟨S.1, S.2, n, n, n⟩ (fun i j => if lo ≤ j ∧ j < lo + span ∧ lo + span ≤ i
          then (M.lit 0, M.lit 0) else A i j)) m := by
  let C := EntryCodec.pair K
  let idx := fun (i j : ℕ) => (lo + j) * n + (lo + span + i)
  have hi {i} (h : i < n - (lo + span)) : lo + span + i < n := by omega
  have hj {j} (h : j < span) : lo + j < n := by omega
  have hidx (j) (hc : j < span) (i) (hr : i < n - (lo + span)) : idx i j < n * n :=
    Idx.add_lt_mul (hj hc) (hi hr)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => idx p.1 p.2)
      {p | p.2 < span ∧ p.1 < n - (lo + span)} := by
    intro p hp q hq he
    have h₁ := congrArg (· % n) he
    have h₂ := congrArg (· / n) he
    dsimp only [idx] at h₁ h₂
    rw [Idx.mod_add (hi hp.2), Idx.mod_add (hi hq.2)] at h₁
    rw [Idx.div_add (hi hp.2), Idx.div_add (hi hq.2)] at h₂
    exact Prod.ext (by omega) (by omega)
  refine (writes_fillEntryRegion C S.1 S.2 span idx (fun _ => n - (lo + span)) hinj hc hr
    (fun _ _ => (M.lit 0, M.lit 0)) (fun _ _ => m.pos) rfl (fun _ _ => rfl) ?_).mono
    (C.regionFp_le_inBlock _ _ _ _ _ _ hidx) ?_
  · intro j hj i hi m' fr hp
    let off := S.2 + 2 * idx i j
    refine (writes_fill (b := S.1) (o := off) (N := 2) rfl (fun _ => M.lit 0)
      (fun _ => m.pos) hp ?_).mono le_rfl ?_
    · intro w hw' m'' fr' _ hpos
      have haddr : word.eval (((ρ.pushIdx j).pushIdx i).pushIdx w) = some (S.1, off + w) := by
        simpa only [off, idx, Nat.add_assoc] using hw j i w
      have hroom : off + w < m''.store.len S.1 := by
        rw [fr'.len_eq, fr.len_eq]
        have := hidx j hj i hi
        dsimp only [off]
        omega
      exact (writes_call_const (hS (.lit 0)) haddr trivial hroom).mono le_rfl
        fun _ _ ⟨hpos', hzero⟩ => ⟨hzero, hpos'.trans hpos⟩
    · intro out _ ⟨hz, hpos⟩
      refine ⟨fun w => ?_, hpos⟩
      fin_cases w <;> exact hz _ (by norm_num)
  · intro out fr ⟨hz, hp⟩
    refine ⟨hp, ?_⟩
    intro i hi' j hj' w
    change i < n at hi'
    change j < n at hj'
    dsimp only
    by_cases h : lo ≤ j ∧ j < lo + span ∧ lo + span ≤ i
    · have hzero := hz (j - lo) (by omega) (i - (lo + span))
        (by change i - (lo + span) < n - (lo + span); omega) w
      have h₁ : lo + (j - lo) = j := by omega
      have h₂ : lo + span + (i - (lo + span)) = i := by omega
      simpa only [if_pos h, idx, h₁, h₂] using hzero
    · rw [if_neg h]
      refine (fr.get_eq ?_).trans (hA i hi' j hj' w)
      rintro ⟨row, col, hrc | ⟨_, hzero⟩, hentry⟩
      · have hr' := hi hrc.2
        have hne : idx row col ≠ j * n + i := by
          intro he
          have h₁ := congrArg (· % n) he
          have h₂ := congrArg (· / n) he
          dsimp only [idx] at h₁ h₂
          rw [Idx.mod_add hr', Idx.mod_add hi'] at h₁
          rw [Idx.div_add hr', Idx.div_add hi'] at h₂
          have := hrc.1
          omega
        exact C.disj_entryBlock_of_ne hne _ _ hentry
          ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left w.isLt _⟩
      · omega

/-- The actual size-array scan clears both components strictly below each supplied block.
The completion flag equals one exactly when every slot has length at most one, provided
the machine's zero and one are distinct. Unoccupied slots have length zero. -/
theorem truncateBlocks_writes {K : Type} {M : Machine K} {dec : K → ℝ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) (hNat : IsToNat dec I)
    {τ : Tape K} {m : Mem K} {n : ℕ} {size S doneFlag : ℕ × ℕ} (span : ℕ → ℕ)
    (hfit : ∀ j < n, j + span j ≤ n) (hSize : ∀ j < n, ∃ v,
      m.store.get size.1 (size.2 + j) = some v ∧ dec v = span j)
    (A : ℕ → ℕ → K × K) (hA : m.store.HoldsEntries (EntryCodec.pair K)
      ⟨S.1, S.2, n, n, n⟩ A) (cap : S.2 + 2 * (n * n) ≤ m.store.len S.1)
    (hflag : doneFlag.2 < m.store.len doneFlag.1)
    (h₁ : size.1 ≠ S.1) (h₂ : size.1 ≠ doneFlag.1) (h₃ : S.1 ≠ doneFlag.1) :
    Writes .total I τ truncateBlocks (Env.frame [n] [size, S, doneFlag])
      (Store.inBlock S.1 S.2 (2 * (n * n)) ⊔ Store.inBlock doneFlag.1 doneFlag.2 1)
      (fun out => out.pos = m.pos ∧
        out.store.get doneFlag.1 doneFlag.2 =
          some (if ∃ j < n, 1 < span j then M.lit 0 else M.lit 1) ∧
        out.store.HoldsEntries (EntryCodec.pair K) ⟨S.1, S.2, n, n, n⟩
          (fun i j => if ∃ l < n, l ≤ j ∧ j < l + span l ∧ l + span l ≤ i
            then (M.lit 0, M.lit 0) else A i j)) m := by
  classical
  let C := EntryCodec.pair K
  let L : MatLayout := ⟨S.1, S.2, n, n, n⟩
  let B := fun t i j => if ∃ l < t, l ≤ j ∧ j < l + span l ∧ l + span l ≤ i
    then (M.lit 0, M.lit 0) else A i j
  let flag := fun t => if ∃ j < t, 1 < span j then M.lit 0 else M.lit 1
  let F := Store.inBlock S.1 S.2 (2 * (n * n)) ⊔ Store.inBlock doneFlag.1 doneFlag.2 1
  have hloc : Fp.Disj (Store.inBlock doneFlag.1 doneFlag.2 1)
      (Store.inBlock S.1 S.2 (2 * (n * n))) :=
    Fp.disj_inBlock_of_ne h₃.symm
  refine (writes_call_const (hS (.lit 1)) rfl trivial hflag).seq_le le_sup_right ?_
  intro m₀ fr₀ ⟨hp₀, hf₀⟩
  have hmat : m₀.store.HoldsEntries C L A := fr₀.keep
    (Store.readsOnly_holdsEntries C L A le_rfl) hloc hA
  let state := fun t (x : Mem K) => x.pos = m.pos ∧
    x.store.get doneFlag.1 doneFlag.2 = some (flag t) ∧ x.store.HoldsEntries C L (B t)
  refine writes_loop rfl (fun _ => F) (fun _ _ => le_rfl) state ?_ ?_
  · simpa [state, B, flag] using And.intro hp₀ (And.intro hf₀ hmat)
  · intro t ht m' fr ⟨hp, hf, ha⟩
    obtain ⟨v, hv, hval⟩ := hSize t ht
    have hv' := (fr₀.mono (show _ ≤ F from le_sup_right)).trans fr |>.keep
      (Store.readsOnly_get _ _ _) (show Fp.Disj F _ by
        exact Fp.disj_sup_left.mpr
          ⟨Fp.disj_inBlock_of_ne h₁.symm, Fp.disj_inBlock_of_ne h₂.symm⟩) hv
    refine writes_bindIdx_of_decode_nat hNat rfl rfl hv' hval (by have := hfit t ht; omega) ?_
    have hflagStep : flag (t + 1) = if 1 < span t then M.lit 0 else flag t := by
      dsimp only [flag]
      have heq : (∃ j < t + 1, 1 < span j) ↔ (1 < span t ∨ ∃ j < t, 1 < span j) := by
        constructor
        · rintro ⟨j, hj, h⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h' | rfl
          exacts [Or.inr ⟨j,h',h⟩, Or.inl h]
        · rintro (h | ⟨j,hj,h⟩)
          exacts [⟨t,by omega,h⟩, ⟨j,by omega,h⟩]
      simp only [heq]
      by_cases h : 1 < span t <;> simp [h]
    have hnew : B (t + 1) = fun i j =>
        if t ≤ j ∧ j < t + span t ∧ t + span t ≤ i then (M.lit 0, M.lit 0) else B t i j := by
      funext i j
      simp only [B]
      split_ifs with h h' h'
      all_goals first | rfl | exfalso; push Not at *; grind
    refine (writes_ifPos (n := span t - 1) rfl (F := Store.inBlock doneFlag.1 doneFlag.2 1)
      (P := fun x => x.pos = m'.pos ∧ x.store.get doneFlag.1 doneFlag.2 = some (flag (t + 1)))
      ?_).seq_le le_sup_right ?_
    · by_cases h : 1 < span t
      · rw [if_pos (by omega), hflagStep, if_pos h]
        exact writes_call_const (hS (.lit 0)) rfl trivial (by room)
      · rw [if_neg (by omega), hflagStep, if_neg h]
        exact ⟨rfl, hf⟩
    · intro m'' fr' ⟨hp', hf'⟩
      have ha' := fr'.keep (Store.readsOnly_holdsEntries C L (B t) le_rfl) hloc ha
      refine (clear_below_block hS (hfit t ht) rfl (fun _ => rfl) (fun _ _ _ => by
        simp [Operand.eval, IExp.eval, Env.pushIdx, Env.frame, Nat.add_assoc]) (B t) ha'
        (by room)).mono le_sup_left ?_
      intro out frm ⟨hpos, hout⟩
      exact ⟨hpos.trans (hp'.trans hp), frm.keep (Store.readsOnly_get _ _ _) hloc.symm hf',
        hnew.symm ▸ hout⟩

/-- For a partition stored by length at each starting row, the native rectangle test
is precisely the strict lower-block mask used in the similarity analysis. -/
private theorem below_iff_rangeLabel_lt {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (span : ℕ → ℕ) (hslot : ∀ a ∈ rs, span a.1 = a.2)
    (hused : ∀ l < n, 0 < span l → (l, span l) ∈ rs) (i j : Fin n) :
    (∃ l < n, l ≤ j.val ∧ j.val < l + span l ∧ l + span l ≤ i.val) ↔
      rangeLabel rs j < rangeLabel rs i := by
  obtain ⟨a, ⟨ha, haj, hja⟩, unique⟩ := hp.2.2 j.val j.isLt
  obtain ⟨b, ⟨hb, hbi, hib⟩, _⟩ := hp.2.2 i.val i.isLt
  rw [hp.rangeLabel_eq ha haj hja, hp.rangeLabel_eq hb hbi hib]
  constructor
  · rintro ⟨l, hl, h₁, h₂, h₃⟩
    have h := unique (l, span l) ⟨hused l hl (by omega), h₁, h₂⟩
    have eq₁ : l = a.1 := congrArg Prod.fst h
    have eq₂ : span l = a.2 := congrArg Prod.snd h
    have hn : a ≠ b := by rintro rfl; omega
    have hdis := hp.disjoint ha hb hn
    have := (hp.2.1 a ha).1
    omega
  · intro h
    have hn : a ≠ b := by rintro rfl; omega
    have hdis := hp.disjoint ha hb hn
    have := (hp.2.1 b hb).1
    exact ⟨a.1, by have := j.isLt; omega, haj, by rw [hslot a ha]; exact hja,
      by rw [hslot a ha]; omega⟩

/-- On a stored partition the actual completion flag detects singleton blocks, and
decoding the updated packed matrix gives exactly the truncation used for the level
backward error. Upper off-diagonal couplings are preserved word for word. -/
theorem truncateBlocks_writes_of_partition {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I)
    (hNat : IsToNat dec I) (hz : dec (M.lit 0) = 0)
    {τ : Tape K} {m : Mem K} {n : ℕ} {size S doneFlag : ℕ × ℕ}
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (span : ℕ → ℕ) (hslot : ∀ a ∈ rs, span a.1 = a.2)
    (hused : ∀ l < n, 0 < span l → (l, span l) ∈ rs)
    (hSize : ∀ j < n, ∃ v, m.store.get size.1 (size.2 + j) = some v ∧ dec v = span j)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : m.store.readBlock S.1 S.2
      (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix A))
    (cap : S.2 + 2 * (n * n) ≤ m.store.len S.1) (hflag : doneFlag.2 < m.store.len doneFlag.1)
    (h₁ : size.1 ≠ S.1) (h₂ : size.1 ≠ doneFlag.1) (h₃ : S.1 ≠ doneFlag.1) :
    Writes .total I τ truncateBlocks (Env.frame [n] [size, S, doneFlag])
      (Store.inBlock S.1 S.2 (2 * (n * n)) ⊔ Store.inBlock doneFlag.1 doneFlag.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get doneFlag.1 doneFlag.2 =
        some (if ∀ a ∈ rs, a.2 = 1 then M.lit 1 else M.lit 0) ∧
        ∃ B : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock S.1 S.2 (2 * (n * n)) =
          some ((EntryCodec.pair K).packFinMatrix B) ∧
          decodeMatrix dec B = truncateToBlocks (rangeLabel rs) (decodeMatrix dec A)) m := by
  classical
  let C := EntryCodec.pair K
  let L : MatLayout := ⟨S.1, S.2, n, n, n⟩
  let as := C.packFinMatrix A
  let X := fun i j : ℕ => C.entry as (j * n + i)
  have hmat : m.store.HoldsEntries C L X := Store.holdsEntries_of_readBlock rfl
    (by simpa only [L, C, as, Nat.mul_comm] using hA)
  have hfit (j : ℕ) (hj : j < n) : j + span j ≤ n := by
    by_cases h : span j = 0
    · simp [h, hj.le]
    · exact (hp.2.1 _ (hused j hj (by omega))).2
  refine (truncateBlocks_writes hS hNat span hfit hSize X hmat cap hflag h₁ h₂ h₃).mono le_rfl ?_
  intro out _ ⟨hpos, hf, hB⟩
  refine ⟨hpos, ?_, _, by
    simpa only [Nat.mul_comm] using hB.readBlock_packFinMatrix rfl, ?_⟩
  · by_cases one : ∀ a ∈ rs, a.2 = 1
    · have he : ¬∃ j < n, 1 < span j := by
        rintro ⟨l, hl, h⟩
        have hsz := one _ (hused l hl (by omega))
        change span l = 1 at hsz
        omega
      simpa only [if_neg he, if_pos one] using hf
    · have he : ∃ j < n, 1 < span j := by
        push Not at one
        obtain ⟨a, ha, hne⟩ := one
        have ⟨hl, hr⟩ := hp.2.1 a ha
        exact ⟨a.1, by omega, by rw [hslot a ha]; omega⟩
      simpa only [if_pos he, if_neg one] using hf
  · ext i j : 1
    have hv := congrFun (congrFun (C.matrix_packFinMatrix A) i) j
    change X i j = A i j at hv
    change decodeComplex dec (if ∃ l < n, l ≤ j.val ∧ j.val < l + span l ∧ l + span l ≤ i.val
      then (M.lit 0, M.lit 0) else X i j) = _
    simp only [below_iff_rangeLabel_lt hp span hslot hused i j, hv, truncateToBlocks]
    split_ifs <;> simp [decodeComplex, hz, Complex.ext_iff, decodeMatrix]

/-- On reaching cells of diameter smaller than the root gap, the native loop writes
the completion literal and an exactly upper triangular matrix. The premise identifies
root labels in each cell before the loop executes. [Colbrook2026, Section 8]. -/
theorem truncateBlocks_writes_of_terminal_cells {K : Type} [Inhabited K] {M : Machine K}
    {dec : K → ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I)
    (hNat : IsToNat dec I) (hz : dec (M.lit 0) = 0)
    {τ : Tape K} {m : Mem K} {n : ℕ} {size S doneFlag : ℕ × ℕ}
    {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs)
    (span : ℕ → ℕ) (hslot : ∀ a ∈ rs, span a.1 = a.2)
    (hused : ∀ l < n, 0 < span l → (l, span l) ∈ rs)
    (hSize : ∀ j < n, ∃ v, m.store.get size.1 (size.2 + j) = some v ∧ dec v = span j)
    (A : Matrix (Fin n) (Fin n) (K × K)) (hA : m.store.readBlock S.1 S.2
      (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix A))
    (cap : S.2 + 2 * (n * n) ≤ m.store.len S.1) (hflag : doneFlag.2 < m.store.len doneFlag.1)
    (h₁ : size.1 ≠ S.1) (h₂ : size.1 ≠ doneFlag.1) (h₃ : S.1 ≠ doneFlag.1)
    (d : Fin n → ℂ) {g : ℝ} (hg : 0 < g) (hgap : ∀ i j, i ≠ j → g ≤ ‖d i - d j‖)
    (hcell : ∀ a ∈ rs, ∃ (label : Fin a.2 ↪ Fin n) (wx wy : ℝ), wx ^ 2 + wy ^ 2 < g ^ 2 ∧
      (∀ i j, |(d (label i)).re - (d (label j)).re| ≤ wx) ∧
      (∀ i j, |(d (label i)).im - (d (label j)).im| ≤ wy)) :
    Writes .total I τ truncateBlocks (Env.frame [n] [size, S, doneFlag])
      (Store.inBlock S.1 S.2 (2 * (n * n)) ⊔ Store.inBlock doneFlag.1 doneFlag.2 1)
      (fun out => out.pos = m.pos ∧ out.store.get doneFlag.1 doneFlag.2 = some (M.lit 1) ∧
        ∃ T : Matrix (Fin n) (Fin n) (K × K), out.store.readBlock S.1 S.2 (2 * (n * n)) =
          some ((EntryCodec.pair K).packFinMatrix T) ∧ (decodeMatrix dec T).IsUpperTriangular ∧
          decodeMatrix dec T = truncateToBlocks (rangeLabel rs) (decodeMatrix dec A)) m := by
  have one (a) (ha : a ∈ rs) : a.2 = 1 := by
    obtain ⟨l, wx, wy, hdiam, hx, hy⟩ := hcell a ha
    exact le_antisymm (order_le_one_of_labels_in_cell hg hgap l hx hy hdiam) (hp.2.1 a ha).1
  have label (i : Fin n) : rangeLabel rs i = i := by
    obtain ⟨a, ⟨ha, hlo, hhi⟩, _⟩ := hp.2.2 i i.isLt
    rw [hp.rangeLabel_eq ha hlo hhi]
    have := one a ha
    omega
  refine (truncateBlocks_writes_of_partition hS hNat hz hp span hslot hused hSize A hA cap hflag
    h₁ h₂ h₃).mono le_rfl ?_
  intro out _ ⟨hpos, hf, T, hT, he⟩
  refine ⟨hpos, by simpa only [if_pos one] using hf, T, hT, ?_, he⟩
  rw [he]
  intro i j h
  apply if_pos
  rw [label, label]
  exact h

end NLAlib.SpectralSubdivision
