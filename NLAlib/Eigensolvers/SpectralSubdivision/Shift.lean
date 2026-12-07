/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Split
public import NLAlib.Matrix.FinitePrecision.OpsMatrix
public import NLAlib.Ops.Logic.EntryRows
public import NLAlib.Ops.Logic.IndependentLoop
public import NLAlib.Ops.Logic.Step

/-!
# Forming the shifted matrix for a subdivision cut

Each column is copied or rotated through a right angle before shifting the real
component of the diagonal. The subtraction is the only rounding in this construction.

## Main results

* `NLAlib.SpectralSubdivision.shiftedBlock_writes` identifies every stored entry.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

-- The inner loop forms one complex entry in the orientation of the cut.
private def orientEntry : Stmt DenseOp (CmpTst ⊕ IdxTst) :=
  match shiftedBlock with
  | .loop _ (.seq (.loop _ entry) _) => entry
  | _ => .abort

private theorem orientEntry_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) {τ : Tape K}
    {m : Mem K} {n lo k axis j i : ℕ} {s c y : ℕ × ℕ} (A : ℕ → ℕ → K × K)
    (hfit : lo + k ≤ n) (hj : j < k) (hi : i < k) (hsy : s.1 ≠ y.1)
    (hsrc' : m.store.HoldsEntries (EntryCodec.pair K) ⟨s.1, s.2, n, n, n⟩ A)
    (hyL : y.1 < m.store.length) (cap : y.2 + 2 * (k * k) ≤ m.store.len y.1) :
    let C := EntryCodec.pair K
    let D := fun i j => if axis = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let dst := (y.1, y.2 + 2 * (j * k + i))
    Writes .total I τ orientEntry (((Env.frame [n, lo, k, axis] [s, c, y]).pushIdx j).pushIdx i)
      (C.entryBlock y.1 y.2 (j * k + i))
      (fun q => q.pos = m.pos ∧ ∀ z : Fin 2,
        q.store.get dst.1 (dst.2 + z) = some (C.words (D i j) z))
      m := by
  intro C D dst
  let cell := fun j i => C.entryBlock y.1 y.2 (j*k+i)
  let part := fun i (st : Store K) => ∀ z : Fin 2,
    st.get y.1 (y.2 + 2*(j*k+i) + z) = some (C.words (D i j) z)
  let src := (s.1, s.2 + 2*((lo+j)*n+lo+i))
  have hri : lo+i < n := by omega
  have hcj : lo+j < n := by omega
  have hread : m.store.readBlock src.1 src.2 2 =
      some (List.ofFn (C.words (A (lo+i) (lo+j)))) := by
    have h := hsrc'.readBlock_entry (i := lo+i) (j := lo+j) hri hcj
    simpa only [src, Nat.add_assoc, C] using h
  have hcp : dst.2 + 2 ≤ m.store.len dst.1 := by
    dsimp only [dst]
    have := Idx.add_lt_mul hj hi
    omega
  have hread₀ := hsrc' (lo+i) hri (lo+j) hcj 0
  have hread₁ := hsrc' (lo+i) hri (lo+j) hcj 1
  have hxy : Fp.Disj (Store.inBlock src.1 src.2 2) (Store.inBlock dst.1 dst.2 2) :=
    Fp.disj_inBlock_of_ne hsy
  have hsL := Store.lt_length_of_get hread₀
  by_cases haxis : axis = 0
  · refine (writes_ifZero (n := axis) rfl (F := cell j i)
      (P := fun q => q.pos = m.pos ∧ part i q.store) ?_).seq_le le_rfl ?_
    · simp only [haxis, ↓reduceIte]
      refine (writes_frame rfl rfl (by room [src, dst]) (PairMatrix.copy_writes hS
        (rows := 1) (cols := 1) (x := src) (y := dst) (by room [src, dst]) hxy hread hcp)).mono
        le_rfl ?_
      intro out _ ⟨hp, hout⟩
      refine ⟨hp, fun z => ?_⟩
      have hw := Store.get_of_readBlock hout z.isLt default
      fin_cases z <;> simpa [part, D, haxis, dst] using hw
    · intro out _ ⟨hp, hout⟩
      refine writes_ifPos (n := axis) rfl ?_
      rw [if_neg (by omega)]
      exact ⟨hp,hout⟩
  · refine (writes_ifZero (n := axis) rfl (F := ⊥) (P := fun q => q = m) ?_).seq_le bot_le ?_
    · simp [haxis]
    · intro cur _ heq
      subst cur
      refine writes_ifPos (n := axis) rfl ?_
      rw [if_pos (Nat.pos_of_ne_zero haxis)]
      have hI : m.store.get src.1 (src.2+1) = some (A (lo+i) (lo+j)).2 := by
        simpa [src, C, Nat.add_assoc] using hread₁
      have hR : m.store.get src.1 src.2 = some (A (lo+i) (lo+j)).1 := by
        simpa [src, C, Nat.add_assoc] using hread₀
      refine (writes_call_un (hS .copy) (z := dst) rfl rfl trivial hI rfl (by omega)).seq_le
        (Fp.inBlock_le_inBlock (by rfl) (by change dst.2 + 1 ≤ dst.2 + 2; omega)) ?_
      intro out fr₁ ⟨hp, h₁⟩
      refine (writes_call_un (hS .neg) (x := src) (z := (dst.1,dst.2+1)) rfl rfl trivial
        (fr₁.keep (Store.readsOnly_get src.1 src.2 _) (Fp.disj_inBlock_of_ne hsy.symm) hR) rfl
        (by change dst.2+1 < out.store.len dst.1; rw [fr₁.len_eq]; omega)).mono
        (Fp.inBlock_le_inBlock (show dst.2 ≤ dst.2+1 by omega)
          (show dst.2+1+1 ≤ dst.2+2 by omega)) ?_
      intro out' fr₂ ⟨hp', h₂⟩
      have h₁' := fr₂.keep (Store.readsOnly_get _ _ _)
        (Fp.disj_inBlock_of_le (by omega)).symm h₁
      refine ⟨hp'.trans hp, fun z => ?_⟩
      fin_cases z
      · simpa [part, D, haxis, dst, C] using h₁'
      · simpa [part, D, haxis, dst, C] using h₂

/-- The actual shifted-block tree reads the parent block at its column-major offset.
A positive axis rotates the block by minus the imaginary unit before the real shift.
Both words are retained throughout, including the imaginary diagonal. -/
theorem shiftedBlock_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} (hS : IsScalar M I) {τ : Tape K}
    {m : Mem K} {n lo k axis : ℕ} {s y c : ℕ × ℕ} (a : K) (A : ℕ → ℕ → K × K)
    (hfit : lo + k ≤ n) (hl : m.Live [s, c, y]) (hsy : s.1 ≠ y.1) (hcy : c.1 ≠ y.1)
    (hsrc : m.store.HoldsEntries (EntryCodec.pair K) ⟨s.1, s.2, n, n, n⟩ A)
    (hc : m.store.get c.1 c.2 = some a) (cap : y.2 + 2 * (k * k) ≤ m.store.len y.1) :
    let D := fun i j => if axis = 0 then A (lo + i) (lo + j) else
      ((A (lo + i) (lo + j)).2, M.neg (A (lo + i) (lo + j)).1)
    let Y := Matrix.of fun i j : Fin k =>
      (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2)
    Writes .total I τ shiftedBlock (Env.frame [n, lo, k, axis] [s, c, y])
      (Store.inBlock y.1 y.2 (2 * (k * k))) (fun out => out.pos = m.pos ∧
        out.store.readBlock y.1 y.2 (2 * (k * k)) = some ((EntryCodec.pair K).packFinMatrix Y))
      m := by
  intro D Y
  let C := EntryCodec.pair K
  let F := Store.inBlock y.1 y.2 (2 * (k*k))
  let col := fun j => Store.inBlock y.1 (y.2 + 2*(j*k)) (2*k)
  let cell := fun j i => C.entryBlock y.1 y.2 (j*k+i)
  let result := fun j (st : Store K) => ∀ i < k, ∀ z : Fin 2,
    st.get y.1 (y.2 + 2*(j*k+i) + z) = some (C.words
      (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2) z)
  have hcol (j : ℕ) (hj : j < k) : col j ≤ F := by
    apply Fp.inBlock_le_inBlock (by omega)
    have h := Nat.mul_le_mul_right k (show j+1 ≤ k by omega)
    rw [Nat.add_mul, one_mul] at h
    omega
  have hcdis {j j' : ℕ} (h : j < j') : Fp.Disj (col j) (col j') := by
    apply Fp.disj_inBlock_of_le
    have h' := Nat.mul_le_mul_right k (show j+1 ≤ j' by omega)
    rw [Nat.add_mul, one_mul] at h'
    omega
  have hecell (j i : ℕ) (hi : i < k) : cell j i ≤ col j := by
    dsimp [cell, C, EntryCodec.entryBlock, col]
    apply Fp.inBlock_le_inBlock <;> omega
  have hzcell (j i : ℕ) (z : Fin 2) : cell j i y.1 (y.2 + 2*(j*k+i) + z) :=
    ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left z.isLt _⟩
  have hsL := hl s (by simp)
  have hyL := hl y (by simp)
  refine (writes_loop_disjoint col result rfl hcol (fun i _ j _ hij => ?_)
    (fun j _ st st' h hp i hi z => (h _ _ (hecell j i hi _ _ (hzcell j i z))).trans (hp _ hi z))
    ?_).mono le_rfl ?_
  · rcases lt_or_gt_of_ne hij with h | h
    exacts [hcdis h, (hcdis h).symm]
  · intro j hj m' frm
    let part := fun i (st : Store K) => ∀ z : Fin 2, st.get y.1 (y.2 + 2*(j*k+i) + z) =
      some (C.words (D i j) z)
    refine (writes_loop_disjoint (cell j) part rfl (hecell j) (fun i _ i' _ h => ?_)
      (fun i _ st st' h hp z => (h _ _ (hzcell j i z)).trans (hp z)) ?_).seq_le le_rfl ?_
    · exact C.disj_entryBlock_of_ne (by intro h'; apply h; omega)
    · intro i hi m'' fro
      have fr := frm.trans (fro.mono (hcol j hj))
      have hsrc' := fr.keep (Store.readsOnly_holdsEntries C _ A le_rfl)
        (Fp.disj_inBlock_of_ne hsy.symm) hsrc
      exact orientEntry_writes hS A hfit hj hi hsy hsrc' (by room) (by rwa [fr.len_eq])
    · intro copied fr ⟨hp, hw⟩
      have hd := hw j hj (0 : Fin 2)
      have ha := (frm.trans (fr.mono (hcol j hj))).keep
        (Store.readsOnly_get _ _ _) (Fp.disj_inBlock_of_ne hcy.symm) hc
      have hd' : copied.store.get y.1 (y.2 + 2*(j*k+j)) = some (D j j).1 := by simpa [C] using hd
      refine (writes_call_bin (hS .sub) rfl rfl trivial hd' ha rfl (fun _ =>
        ⟨by simp [Mem.Live, Store.lt_length_of_get hd', Store.lt_length_of_get ha],
          Store.lt_len_of_get hd'⟩)).mono
        ((Fp.inBlock_le_inBlock le_rfl (Nat.le_succ _) :
          Store.inBlock y.1 (y.2 + 2*(j*k+j)) 1 ≤ cell j j).trans (hecell j j hj)) ?_
      intro out fr' ⟨hp', hds⟩
      refine ⟨hp'.trans hp, fun i hi z => ?_⟩
      by_cases eq : i = j
      · subst i
        fin_cases z
        · simpa [C] using hds
        · refine (fr'.get_eq (fun h => ?_)).trans (hw j hj 1)
          have := h.2.2
          dsimp at this
          omega
      · have hne : j*k+j ≠ j*k+i := by omega
        have hdis := C.disj_entryBlock_of_ne (b := y.1) (off := y.2) hne
        have hin := hzcell j i z
        refine (fr'.get_eq (fun h => hdis _ _ ?_ hin)).trans ?_
        · exact ⟨h.1, h.2.1, by
          have hh := h.2.2
          dsimp only at hh
          exact lt_trans hh (Nat.lt_succ_self _)⟩
        · simpa only [eq, if_false] using hw i hi z
  · intro out _ ⟨hp, hout⟩
    have he : out.store.HoldsEntries C ⟨y.1, y.2, k, k, k⟩ (fun i j =>
        (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2)) :=
      fun i hi j hj z => hout j hj i hi z
    exact ⟨hp, by simpa only [Y, Nat.mul_comm, Fin.val_inj] using he.readBlock_packFinMatrix rfl⟩

/-- Only the real diagonal is rounded when subtracting a cut center from an oriented
block. Its operator-norm error is at most unit roundoff times the norm of the shifted
block, independently of its dimension. -/
theorem specNorm_sub_shiftedBlock_le {K : Type} {k : ℕ} {u : ℝ} {M : Machine K}
    {dec : K → ℝ} (hM : StdModel u dec M) (hu : 0 ≤ u) (a : K)
    (D : Matrix (Fin k) (Fin k) (K × K)) :
    let A := decodeMatrix dec D - (dec a : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
    let Y := Matrix.of fun i j : Fin k =>
      (if i = j then M.sub (D i j).1 a else (D i j).1, (D i j).2)
    specNorm (decodeMatrix dec Y - A) ≤ u * specNorm A := by
  intro A Y
  let e := fun i : Fin k => dec (M.sub (D i i).1 a) - (dec (D i i).1 - dec a)
  have hdiag : decodeMatrix dec Y - A = Matrix.diagonal (fun i => (e i : ℂ)) := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      apply Complex.ext <;> simp [A, Y, e, decodeMatrix, decodeComplex]
    · simp [A, Y, h, decodeMatrix, decodeComplex]
  rw [hdiag]
  refine specNorm_diagonal_le (mul_nonneg hu (specNorm_nonneg A)) fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hd : (A i i).re = dec (D i i).1 - dec a := by
    simp [A, decodeMatrix, decodeComplex]
  exact (hM.sub _ _).trans (mul_le_mul_of_nonneg_left
    (hd ▸ (Complex.abs_re_le_norm (A i i)).trans (norm_apply_le_specNorm A i i)) hu)

end NLAlib.SpectralSubdivision
