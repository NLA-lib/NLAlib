/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.TrapezoidCopy

/-!
# Functional correctness for full and trapezoidal complex matrix copies

The frame is the union of the individual destination word pairs. Input assumptions concern
only the selected rows, permitting uninitialized words in the opposite triangle and padding.

## Main results

* `NLAlib.Ops.CopyRegion.body_writes` proves total correctness on the selected footprint.
-/

@[expose] public section

namespace NLAlib.Ops.CopyRegion

/-- Scalar-entry index of the `i`th visited row in column `j`. -/
def entry (r : CopyRegion) (rows ld i j : ℕ) : ℕ := j * ld + ((r.column rows j).1 + i)

private theorem row_lt (r : CopyRegion) {rows i j : ℕ} (hi : i < r.height rows j) :
    (r.column rows j).1 + i < rows :=
  ((r.mem_column_iff rows ((r.column rows j).1 + i) j).mp
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩).1

private theorem start_mono (r : CopyRegion) (x : MatLayout) : Monotone (r.start x) := by
  intro i j hij
  have h := Nat.mul_le_mul_right x.ld hij
  cases r <;> simp only [start, column] <;> omega

private theorem scan_sound (r : CopyRegion) (x y : MatLayout) (nx ny i j : ℕ) :
    separated.scan r x y nx ny i j = true →
      ∀ c, i ≤ c → c < i + nx → ∀ d, j ≤ d → d < j + ny →
        r.height x.rows c = 0 ∨ r.height y.rows d = 0 ∨
          r.start x c + 2 * r.height x.rows c ≤ r.start y d ∨
          r.start y d + 2 * r.height y.rows d ≤ r.start x c := by
  fun_induction separated.scan r x y nx ny i j with
  | case1 | case2 => intros; omega
  | case3 nx ny i j h ih =>
    intro ok c hc hc' d hd hd'
    by_cases he : c = i
    · subst c
      have hm := r.start_mono y hd
      change r.height x.rows i = 0 ∨ _ at h
      omega
    · exact ih ok c (by omega) (by omega) d hd hd'
  | case4 nx ny i j _ h ih =>
    intro ok c hc hc' d hd hd'
    by_cases he : d = j
    · subst d
      have hm := r.start_mono x hc
      change r.height y.rows j = 0 ∨ _ at h
      omega
    · exact ih ok c hc hc' d (by omega) (by omega)
  | case5 => simp

/-- The executable linear alias check implies disjointness of the selected word footprints. -/
theorem disj_of_separated {K : Type} (r : CopyRegion) {x y : MatLayout}
    (hs : r.separated x y = true) :
    Fp.Disj ((EntryCodec.pair K).regionFp x.buf x.off x.cols (r.entry x.rows x.ld)
        (r.height x.rows))
      ((EntryCodec.pair K).regionFp y.buf y.off y.cols (r.entry y.rows y.ld)
        (r.height y.rows)) := by
  intro b w ha hb
  obtain ⟨i, c, ⟨hc, hi⟩ | ⟨_, h⟩, bx, ax, ex⟩ := ha <;> try omega
  obtain ⟨k, d, ⟨hd, hk⟩ | ⟨_, h⟩, by', ay, ey⟩ := hb <;> try omega
  have hx := r.row_lt hi
  unfold separated at hs
  split at hs
  · omega
  have h := r.scan_sound x y x.cols y.cols 0 0 hs c (by omega) (by omega) d (by omega) (by omega)
  change x.off + 2 * r.entry x.rows x.ld i c ≤ w at ax
  change w < x.off + 2 * r.entry x.rows x.ld i c + 2 at ex
  change y.off + 2 * r.entry y.rows y.ld k d ≤ w at ay
  change w < y.off + 2 * r.entry y.rows y.ld k d + 2 at ey
  simp only [entry, start, Nat.mul_add] at ax ex ay ey h
  omega

/-- Each selected component is copied exactly. The input and output selected regions are
disjoint, the input components are initialized and each output component has storage. -/
theorem body_writes {K Op Tst : Type} [Inhabited K] [Has ScalarOp Op]
    (r : CopyRegion) {M : Machine K} {I : Interp Op Tst K} (hS : IsScalar M I)
    {τ : Tape K} {m : Mem K} {rows cols lda ldb : ℕ} {x y : ℕ × ℕ}
    (A : ℕ → ℕ → K × K) (hl : m.Live [x, y]) (hld : rows ≤ ldb)
    (hX : m.store.HoldsEntryRegion (EntryCodec.pair K) x.1 x.2 cols
      (r.entry rows lda) (r.height rows) A)
    (hy : ∀ j < cols, ∀ i < r.height rows j,
      y.2 + 2 * r.entry rows ldb i j + 2 ≤ m.store.len y.1)
    (hxy : Fp.Disj
      ((EntryCodec.pair K).regionFp x.1 x.2 cols (r.entry rows lda) (r.height rows))
      ((EntryCodec.pair K).regionFp y.1 y.2 cols (r.entry rows ldb) (r.height rows))) :
    Writes .total I τ (r.body (Op := Op) (Tst := Tst))
      (Env.frame [rows, cols, lda, ldb] [x, y])
      ((EntryCodec.pair K).regionFp y.1 y.2 cols (r.entry rows ldb) (r.height rows))
      (fun m' => m'.store.HoldsEntryRegion (EntryCodec.pair K) y.1 y.2 cols
        (r.entry rows ldb) (r.height rows) A ∧ m'.pos = m.pos) m := by
  let C := EntryCodec.pair K
  unfold body
  refine writes_fillEntryRegion C y.1 y.2 cols (r.entry rows ldb) (r.height rows)
    ?_ rfl ?_ A (fun _ _ => m.pos) rfl (fun _ _ => rfl) ?_
  · rintro ⟨i, j⟩ hi ⟨k, l⟩ hk he
    have ha := (r.row_lt hi.2).trans_le hld
    have hb := (r.row_lt hk.2).trans_le hld
    have hd := congrArg (· / ldb) he
    have hm := congrArg (· % ldb) he
    simp only [entry, Idx.div_add ha, Idx.div_add hb] at hd
    simp only [entry, Idx.mod_add ha, Idx.mod_add hb] at hm
    subst l
    exact Prod.ext (Nat.add_left_cancel hm) rfl
  · intro j
    cases r <;> simp [countExpr, height, column, Env.frame, Env.pushIdx, IExp.eval]
    omega
  · intro j hj i hi m' hfr hp
    have hframe := hfr.mono (C.regionUpto_le_regionFp y.1 y.2 cols
      (r.entry rows ldb) (r.height rows) hj hi.le)
    have subsetEntry (b off ld : ℕ) : C.entryBlock b off (r.entry rows ld i j) ≤
        C.regionFp b off cols (r.entry rows ld) (r.height rows) :=
      fun _ _ hw => ⟨i, j, Or.inl ⟨hj, hi⟩, hw⟩
    have hread : m'.store.readBlock x.1 (x.2 + 2 * r.entry rows lda i j) 2 =
        some (List.ofFn (C.words (A i j))) := by
      apply Store.readBlock_eq_some_iff.mpr
      refine ⟨by simp [C, EntryCodec.pair], fun k hk => ?_⟩
      rw [hframe.get_eq ?_]
      · have hh : k = 0 ∨ k = 1 := by omega
        rcases hh with rfl | rfl <;> exact hX j hj i hi ⟨_, hk⟩
      · exact fun hw => hxy _ _ (subsetEntry x.1 x.2 lda _ _ (by
          refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
          change _ < x.2 + 2 * r.entry rows lda i j + 2
          omega)) hw
    have hroom := hy j hj i hi
    rw [← hframe.len_eq] at hroom
    have hw := unaryMap_writes_of_disj_or_eq (md := .total) (τ := τ) (f := id) (m := m')
      (x := (x.1, x.2 + 2 * r.entry rows lda i j))
      (y := (y.1, y.2 + 2 * r.entry rows ldb i j)) (n := 2) (hS .copy)
      (Or.inl (hxy.mono (subsetEntry x.1 x.2 lda) (subsetEntry y.1 y.2 ldb))) hread hroom
    simp only [List.map_id] at hw
    apply Writes.mono (hw.in_frame (by rfl) ?_ ?_) le_rfl
    · intro m'' _ ⟨hpos, hr⟩
      refine ⟨fun z => ?_, hpos.trans hp⟩
      have hg := Store.get_of_readBlock hr z.isLt default
      fin_cases z <;> simpa [vec, C, EntryCodec.pair] using hg
    · cases r <;> simp [entry, column, rowExpr, Env.frame, Env.pushIdx, Operand.evalList,
        Operand.eval, IExp.eval]
    · simpa [Mem.Live] using hl.congr hframe.length_eq

/-- Admitted upper and lower launches on initialized source components copy exactly those
components, including in shared buffers. No hypothesis concerns the source's opposite
triangle. Destination capacity is required only at the selected word pairs. -/
theorem run_of_holdsEntryRegion {K : Type} [Inhabited K] (r : CopyRegion) (ht : r ≠ .full)
    (M : Machine K) (τ : Tape K) (fmt : StorageFormat) (L : KernelLimits)
    (x y : MatLayout) (m : Mem K) (A : ℕ → ℕ → K × K)
    (hr : x.rows = y.rows) (hc : x.cols = y.cols)
    (hx : max 1 x.rows ≤ x.ld) (hy : max 1 y.rows ≤ y.ld)
    (hl : m.Live [(x.buf, x.off), (y.buf, y.off)]) (hs : r.separated x y = true)
    (ha : r.body.checkScalar M fmt L (Env.frame [x.rows, x.cols, x.ld, y.ld]
      [(x.buf, x.off), (y.buf, y.off)]) m .saturating = .ok ())
    (hX : m.store.HoldsEntryRegion (EntryCodec.pair K) x.buf x.off x.cols
      (r.entry x.rows x.ld) (r.height x.rows) A)
    (hroom : ∀ j < y.cols, ∀ i < r.height y.rows j,
      y.off + 2 * r.entry y.rows y.ld i j + 2 ≤ m.store.len y.buf) :
    ∃ out, r.run M τ fmt L x y m = .ok out ∧
      m.store.EqOff ((EntryCodec.pair K).regionFp y.buf y.off y.cols
        (r.entry y.rows y.ld) (r.height y.rows)) out.store ∧
      out.store.HoldsEntryRegion (EntryCodec.pair K) y.buf y.off y.cols
        (r.entry y.rows y.ld) (r.height y.rows) A ∧ out.pos = m.pos := by
  have w := r.body_writes (Op := ScalarOp) (Tst := Empty) (τ := τ)
    (isScalar_ofFns M M.fn (fun _ => rfl)) (m := m)
    (x := (x.buf, x.off)) (y := (y.buf, y.off))
    (rows := x.rows) (cols := x.cols) (lda := x.ld) (ldb := y.ld)
    A hl (hr ▸ (le_max_right 1 y.rows).trans hy) hX
    (by simpa only [hr, hc] using hroom)
    (by simpa only [hr, hc] using r.disj_of_separated (K := K) hs)
  obtain ⟨out, he, hframe, hentries, hpos⟩ := w
  have hrun := (r.body.runScalarBounded_eq_ok_iff M τ fmt L _ m out .saturating).mpr ⟨ha, he⟩
  have hx' : max 1 y.rows ≤ x.ld := hr ▸ hx
  refine ⟨out, ?_, ?_, ?_, hpos⟩
  · simpa [run, ht, hr, hc, hx', hy, hs, bind, Except.bind, pure, Except.pure] using hrun
  · simpa only [hr, hc] using hframe
  · simpa only [hr, hc] using hentries

end NLAlib.Ops.CopyRegion
