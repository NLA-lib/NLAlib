/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Traversal
public import NLAlib.Ops.Blas.MatrixCorrect

/-!
# Stored children of a subdivision cut

The cut rank determines whether the parent slot is reused for its left or right child.
The two-coordinate center is saved before either write.

## Main results

* `NLAlib.SpectralSubdivision.recordCut_writes` identifies the sizes and centers written by
  the native child update, including splits with an empty side.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

-- The second guarded write uses the saved center and the new radius.
private def leftChild : Stmt DenseOp (CmpTst ⊕ IdxTst) :=
  match recordCut.splitAllocations.2 with
  | .seq _ (.seq _ left) => left
  | _ => .abort

private theorem leftChild_writes {K : Type} {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {x y : Mem K}
    (hL : IsIndexLit M I) (hS : IsScalar M I) {lo k r b pos : ℕ} (ax : Fin 2)
    {size cell : ℕ} {shift : ℕ × ℕ} (hsL : size < b) (hcL : cell < b)
    (hsc : size ≠ cell) (hss : size ≠ shift.1) (hcs : cell ≠ shift.1)
    (v : Fin 2 → K) (w : K) (old : ∀ j : Fin 2, x.store.get cell (2 * lo + j) = some (v j))
    (savedAt : ∀ j : Fin 2, x.store.get b j = some (v j))
    (wx : x.store.get shift.1 shift.2 = some w)
    (len : b < y.store.length) (live : shift.1 < y.store.length)
    (cap : 0 < r → lo < y.store.len size) (space : 0 < r → 2 * lo + ax < y.store.len cell)
    (py : y.pos = pos) :
    let R := Store.inBlock size (lo + r) 1 ⊔ Store.inBlock cell (2 * (lo + r)) 2
    let L := Store.inBlock size lo 1 ⊔ Store.inBlock cell (2 * lo + ax) 1
    let G := if r < k then R else ⊥
    let right := fun (s : Store K) => r < k → s.get size (lo + r) = some (M.lit ((k - r : ℕ) : ℚ)) ∧
      ∀ j : Fin 2, s.get cell (2 * (lo + r) + j) = some (if j = ax then M.add (v ax) w else v j)
    Store.EqOff G x.store y.store → right y.store →
    Writes .total I τ leftChild
      ⟨(Env.frame [lo, k, r, ax] [(size, 0), (cell, 0), shift]).idx, [size, cell, shift.1, b]⟩
      ((G ⊔ (if 0 < r then L else ⊥)) ⊔ Fp.above b)
      (fun out => out.pos = pos ∧ right out.store ∧
        (0 < r → out.store.get size lo = some (M.lit (r : ℚ)) ∧
          ∀ j : Fin 2, out.store.get cell (2 * lo + j) =
            some (if j = ax then M.sub (v ax) w else v j))) y := by
  intro R L G right fy hy
  refine writes_ifPos (n := r) rfl ?_
  by_cases h : 0 < r
  · rw [if_pos h]
    have off (j : Fin 2) : ¬G cell (2 * lo + j) := by
      dsimp only [G,R]; split
      · rintro (hs|hc)
        · exact hsc hs.1.symm
        · have := hc.2.1; have := j.isLt; omega
      · exact False.elim
    have oldAt (j : Fin 2) := (fy.get_eq (off j)).trans (old j)
    have wat : y.store.get shift.1 shift.2 = some w := (fy.get_eq (by
      dsimp only [G,R]; split
      · rintro (hs|hc)
        · exact hss hs.1.symm
        · exact hcs hc.1.symm
      · exact False.elim)).trans wx
    have vat : y.store.get b ax = some (v ax) := (fy.get_eq (by
      dsimp only [G,R]; split
      · rintro (hs|hc)
        · exact hsL.ne' hs.1
        · exact hcL.ne' hc.1
      · exact False.elim)).trans (savedAt ax)
    have lh : L ≤ ((G ⊔ (if 0 < r then L else ⊥)) ⊔ Fp.above b) := by
      rw [if_pos h]; exact le_sup_right.trans le_sup_left
    refine (writes_indexLit hL rfl rfl (by simpa only [Nat.zero_add] using cap h)).seq_le (by
      simpa only [Nat.zero_add] using (show Store.inBlock size lo 1 ≤ _ from
        le_sup_left.trans lh)) ?_
    intro t ft ⟨pt, lent⟩
    change t.store.get size (0+lo) = _ at lent
    rw [Nat.zero_add] at lent
    refine (writes_call_bin (hS .sub) rfl rfl trivial
      (ft.keep (Store.readsOnly_get _ _ _) (Fp.disj_inBlock_of_ne hsL.ne) vat)
      (ft.keep (Store.readsOnly_get _ _ _) (Fp.disj_inBlock_of_ne hss) wat)
      rfl (fun _ => ⟨by
        have hb : b < t.store.length := ft.length_eq ▸ len
        have hc : cell < t.store.length := hcL.trans hb
        have hs : shift.1 < t.store.length := ft.length_eq ▸ live
        simp [Mem.Live, hb, hc, hs],
        by simpa only [ft.len_eq,Nat.zero_add] using space h⟩)).mono (by
        simpa only [Nat.zero_add] using
          (show Store.inBlock cell (2 * lo + ax) 1 ≤ _ from le_sup_right.trans lh)) ?_
    intro out fo ⟨po, vout⟩
    refine ⟨po.trans (pt.trans py), fun hr' => ⟨?_, fun j => ?_⟩,
      fun _ => ⟨(fo.get_eq (fun hin => hsc hin.1)).trans lent, fun j => ?_⟩⟩
    · refine (fo.get_eq (fun hin => hsc hin.1)).trans ((ft.get_eq ?_).trans (hy hr').1)
      intro hin; have := hin.2.2; omega
    · refine (fo.get_eq ?_).trans ((ft.get_eq (fun hin => hsc hin.1.symm)).trans ((hy hr').2 j))
      intro hin; have := hin.2.2; have := ax.isLt; omega
    · by_cases eq : j = ax
      · simpa only [eq, if_true, Nat.zero_add] using vout
      · rw [if_neg eq]
        have hne : j.val ≠ ax.val := fun he => eq (Fin.ext he)
        refine (fo.get_eq ?_).trans ((ft.get_eq (fun hin => hsc hin.1.symm)).trans (oldAt j))
        intro hin; have := hin.2.1; have := hin.2.2; omega
  · rw [if_neg h]
    exact ⟨py, hy, fun hr => False.elim (h hr)⟩

/-- Sizes and centers of the nonempty children in the actual buffers. Only the cut
coordinate changes. An empty side writes no slot, even when its nominal start would
be the first slot of a neighboring parent. -/
theorem recordCut_writes {K : Type} [Inhabited K] {M : Machine K}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {m : Mem K}
    (hL : IsIndexLit M I) (hS : IsScalar M I) {n lo k r : ℕ} (hr : r ≤ k)
    (hfit : lo + k ≤ n) (ax : Fin 2) {size cell : ℕ} {shift : ℕ × ℕ}
    (hl : m.Live [(size, 0), (cell, 0), shift]) (hsc : size ≠ cell)
    (hss : size ≠ shift.1) (hcs : cell ≠ shift.1)
    (hs : n ≤ m.store.len size) (hc : 2 * n ≤ m.store.len cell)
    (v : Fin 2 → K) (w : K)
    (hv : m.store.readBlock cell (2 * lo) 2 = some (List.ofFn v))
    (hw : m.store.get shift.1 shift.2 = some w) :
    let R := Store.inBlock size (lo + r) 1 ⊔ Store.inBlock cell (2 * (lo + r)) 2
    let L := Store.inBlock size lo 1 ⊔ Store.inBlock cell (2 * lo + ax) 1
    Writes .total I τ recordCut (Env.frame [lo,k,r,ax] [(size, 0),(cell, 0),shift])
      ((if r < k then R else ⊥) ⊔ (if 0 < r then L else ⊥))
      (fun out => out.pos = m.pos ∧
        (r < k → out.store.get size (lo + r) = some (M.lit ((k - r : ℕ) : ℚ)) ∧
          ∀ j : Fin 2, out.store.get cell (2 * (lo + r) + j) =
            some (if j = ax then M.add (v ax) w else v j)) ∧
        (0 < r → out.store.get size lo = some (M.lit (r : ℚ)) ∧
          ∀ j : Fin 2, out.store.get cell (2 * lo + j) =
            some (if j = ax then M.sub (v ax) w else v j))) m := by
  intro R L
  have hsL : size < m.store.length := hl (size, 0) (by simp)
  have hcL : cell < m.store.length := hl (cell, 0) (by simp)
  have hwL := hl shift (by simp)
  have hj (j : Fin 2) : (List.ofFn v).getD j default = v j := by
    fin_cases j <;> rfl
  have hvj (j : Fin 2) := (Store.get_of_readBlock hv j.isLt default).trans (congrArg some (hj j))
  let right := fun (s : Store K) => r < k → s.get size (lo + r) = some (M.lit ((k - r : ℕ) : ℚ)) ∧
    ∀ j : Fin 2, s.get cell (2 * (lo + r) + j) = some (if j = ax then M.add (v ax) w else v j)
  refine writes_allocs_preserving_post (lens := [.const 2]) (ns := [2]) rfl ?_ ?_
  · intro s t pos old ⟨hp, hR, hL'⟩
    refine ⟨hp, fun h => ⟨((old _ hsL).2 _).trans (hR h).1,
      fun j => ((old _ hcL).2 _).trans ((hR h).2 j)⟩, fun h => ⟨((old _ hsL).2 _).trans (hL' h).1,
      fun j => ((old _ hcL).2 _).trans ((hL' h).2 j)⟩⟩
  intro st hlen cap old
  let b := m.store.length
  have cb := cap 0 (by decide)
  change st.len b = 2 at cb
  change st.length = b+1 at hlen
  refine (writes_frame rfl rfl (by room [b]) (PairMatrix.copy_writes hS (by room [b])
    (by disjoint) (by simpa only [Nat.zero_add] using old.readBlock_of hcL hv)
    (by room [b]))).seq_le (by fp_sub) ?_
  intro x fx ⟨px, saved⟩
  have savedAt (j : Fin 2) : x.store.get b j = some (v j) := by
    have h := Store.get_of_readBlock saved (show j.val < 2 * (1*1) from j.isLt) default
    simpa only [Nat.zero_add, Nat.add_zero, b, hj] using h
  let G := (if r < k then R else ⊥)
  have ow := old.trans (fx.below_of_above (fun _ _ h => h.1.ge))
  have wx := ((ow _ hwL).2 _).trans hw
  refine (writes_ifPos (n := k - r) (F := G) (P := fun y => y.pos = m.pos ∧ right y.store)
    rfl ?_).seq_le (le_sup_left.trans le_sup_left) ?_
  · by_cases h : r < k
    · rw [if_pos (by omega)]
      simp only [G, if_pos h]
      refine (writes_indexLit hL rfl rfl (by room)).seq_le (by
        simpa only [Nat.zero_add] using (le_sup_left : Store.inBlock size (lo + r) 1 ≤ R)) ?_
      intro y fy ⟨py, len⟩
      change y.store.get size (0+lo + r) = _ at len
      rw [Nat.zero_add] at len
      refine (writes_frame rfl rfl (by room [b]) (PairMatrix.copy_writes hS (by room [b])
        (by disjoint) (by kept [b]) (by room))).seq_le (by
          simpa only [Nat.zero_add] using
            (le_sup_right : Store.inBlock cell (2 * (lo + r)) 2 ≤ R)) ?_
      intro t ft ⟨pt, copy⟩
      have vat := ft.keep (Store.readsOnly_get b ax (v ax)) (Fp.disj_inBlock_of_ne hcL.ne)
        (fy.keep (Store.readsOnly_get _ _ _) (Fp.disj_inBlock_of_ne hsL.ne) (savedAt ax))
      have wt := ft.keep (Store.readsOnly_get _ _ _) (Fp.disj_inBlock_of_ne hcs)
        (fy.keep (Store.readsOnly_get _ _ _) (Fp.disj_inBlock_of_ne hss) wx)
      refine (writes_call_bin (hS .add) rfl rfl trivial vat wt rfl
        (fun _ => ⟨by room [b], by room⟩)).mono ?_ ?_
      · apply le_trans _ le_sup_right
        apply Fp.inBlock_le_inBlock <;> have := ax.isLt <;> omega
      intro out fo ⟨po, vout⟩
      refine ⟨po.trans (pt.trans (py.trans px)), fun _ => ⟨?_, fun j => ?_⟩⟩
      · exact (fo.get_eq (fun h => hsc h.1)).trans ((ft.get_eq (fun h => hsc h.1)).trans len)
      · by_cases eq : j = ax
        · simpa only [eq, if_true, Nat.zero_add] using vout
        · rw [if_neg eq]
          have hne : j.val ≠ ax.val := fun he => eq (Fin.ext he)
          have hcj := Store.get_of_readBlock copy (show j.val < 2 * (1*1) from j.isLt) default
          change t.store.get cell ((0+2 * (lo + r)) + j) = _ at hcj
          rw [hj,Nat.zero_add] at hcj
          exact (fo.get_eq (fun hin => by have := hin.2.1; have := hin.2.2; omega)).trans hcj
    · rw [if_neg (by omega)]
      exact ⟨px, fun hr => False.elim (h hr)⟩
  intro y fy ⟨py, hy⟩
  exact leftChild_writes hL hS ax hsL hcL hsc hss hcs v w
    (fun j => ((ow _ hcL).2 _).trans (hvj j)) savedAt wx (by room [b]) (by room)
    (by intro hrpos; room) (by intro hrpos; have := ax.isLt; room) py fy hy


/-- The sizes installed by the two conditional writes of `recordCut` partition the
same rows, including a cut with an empty left or right child. -/
theorem partition_recordCut {n lo k r : ℕ} {before after : List (ℕ × ℕ)}
    (hp : IsRangePartition n (before ++ [(lo, k)] ++ after)) (hr : r ≤ k) :
    let right := if r < k then [(lo + r, k - r)] else []
    let left := if 0 < r then [(lo, r)] else []
    IsRangePartition n (before ++ (right ++ left) ++ after) := by
  have hpos := (hp.2.1 (lo, k) (by simp)).1
  rcases r with _ | i
  · simpa [show 0 < k by omega] using hp
  · by_cases h : i + 1 < k
    · simpa only [if_pos h, Nat.zero_lt_succ, if_true, List.cons_append, List.nil_append,
        Nat.add_assoc, Nat.sub_succ, Nat.sub_zero] using hp.split_append (i := i) h
    · obtain rfl : k = i + 1 := by omega
      simpa using hp

end NLAlib.SpectralSubdivision
