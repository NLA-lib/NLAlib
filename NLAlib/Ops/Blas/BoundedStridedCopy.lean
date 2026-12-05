/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.StridedCopy
public import NLAlib.Ops.BoundedLaunch
public import NLAlib.Ops.BoundedScalar

/-!
# Copying a strided row on a finite index machine

Copying between rows with different leading dimensions uses independent strides. A view
with base offset `b`, length `n > 0` and stride `s` visits its last word at
`b + s * (n - 1)`. This endpoint bounds every intermediate address in the actual copy loop.
Empty views still require representable arguments and live buffer handles.

## Main results

* `NLAlib.Ops.runScalarBounded_copyStridedRoutine` admits and executes the copy from its
  two layouts and budgets, preserving every word outside the destination view.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Bounds of an incremented scalar view, including offset and stride arguments on empty
views. In a nonempty view its last word must fit both the address space and the buffer. -/
structure StridedOperandFits {K : Type} (s : Store K) (limit n : ℕ) (base : ℕ × ℕ)
    (stride : ℕ) : Prop where
  /-- The buffer handle is live. -/
  live : base.1 < s.length
  /-- The caller can represent the handle, base offset and stride. -/
  arguments : base.1 < limit ∧ base.2 < limit ∧ stride < limit
  /-- The last visited word is addressable and has room in its buffer. -/
  last : 0 < n → base.2 + stride * (n - 1) < min limit (s.len base.1)

/-- Every visited word meets both bounds, including for a repeated source word. -/
theorem StridedOperandFits.word_lt {K : Type} {s : Store K} {limit n stride : ℕ}
    {base : ℕ × ℕ} (h : StridedOperandFits s limit n base stride) {i : ℕ} (hi : i < n) :
    base.2 + stride * i < min limit (s.len base.1) :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : i ≤ n - 1)) _).trans_lt
    (h.last (by omega))

private theorem checkScalar_copyStridedRoutine {K : Type} (M : Machine K) (fmt : StorageFormat)
    (L : KernelLimits) (m : Mem K) (n sx sy : ℕ) (x y : ℕ × ℕ)
    (hx : StridedOperandFits m.store L.indexValues n x sx)
    (hy : StridedOperandFits m.store L.indexValues n y sy)
    (hn : n < L.indexValues) (hm : m.store.shape.sum * fmt.bytes ≤ L.payloadBytes)
    (hw : 14 * n + 2 ≤ L.instructions) :
    (copyStridedRoutine (Op := ScalarOp) (Tst := Empty)).body.checkScalar M fmt L
      (Env.frame [n, sx, sy] [x, y]) m = .ok () := by
  obtain ⟨xb, xo, xs⟩ := hx.arguments
  obtain ⟨yb, yo, ys⟩ := hy.arguments
  have htype : (copyStridedRoutine (Op := ScalarOp) (Tst := Empty)).body.wellTyped
      (scalarKernelResources M fmt) [fmt, fmt] = true := by
    simp [copyStridedRoutine, Stmt.wellTyped, scalarKernelResources, Machine.fn, BlockFn.un,
      Operand.formatList, show Has.inj ScalarOp.copy = ScalarOp.copy from rfl]
  have hgas : 2 ≤ L.instructions := by omega
  suffices ha : ∀ testLens : Empty → List ℕ → List ℕ,
      (copyStridedRoutine (Op := ScalarOp) (Tst := Empty)).body.checkAccess
      (scalarKernelResources M fmt) (.ofFns M.fn testLens) L .checked
      ⟨[n, sx, sy, x.2, y.2], [x.1, y.1]⟩ m.store.shape (m.store.shape.sum * fmt.bytes)
      L.instructions = .ok (L.instructions - (14 * n + 2)) by
    simp [Stmt.checkScalar, Env.frame, xb, xo, xs, yb, yo, ys, hx.live, hy.live, hn, hm, htype, ha]
    rfl
  intro testLens
  change (Stmt.loop (.var 0) (.call ScalarOp.copy []
    [⟨0, .add (.var 3) (.mul (.var 1) (.var 5))⟩]
    [⟨1, .add (.var 4) (.mul (.var 2) (.var 5))⟩])).checkAccess _ _ _ _ _ _ _ _ = _
  simp only [Stmt.checkAccess, Bounded.value, IExp.evalUnsigned, List.getElem?_cons_zero,
    hn, decide_true, Option.filter_some, Option.elim_some, IExp.bookkeeping, List.length_cons,
    List.length_nil, Nat.reduceAdd, Bounded.charge, hgas, ↓reduceIte, bind, Except.bind]
  conv_rhs => rw [show L.instructions - (14 * n + 2) = L.instructions - 2 - n * 14 by omega]
  apply Bounded.rounds_charge (rate := 14)
  · intro i _ hi g hg
    have ⟨xi, xc⟩ := lt_min_iff.mp (hx.word_lt (by omega : i < n))
    have ⟨yi, yc⟩ := lt_min_iff.mp (hy.word_lt (by omega : i < n))
    have hij : i < L.indexValues := by omega
    have hxi : sx * i < L.indexValues := by omega
    have hyi : sy * i < L.indexValues := by omega
    have xl' : x.1 < m.store.shape.length := by simpa [Store.shape] using hx.live
    have yl' : y.1 < m.store.shape.length := by simpa [Store.shape] using hy.live
    have xlen : m.store.shape[x.1]'xl' = m.store.len x.1 := by
      simp [Store.shape, Store.len, List.getElem?_eq_getElem hx.live]
    have ylen : m.store.shape[y.1]'yl' = m.store.len y.1 := by
      simp [Store.shape, Store.len, List.getElem?_eq_getElem hy.live]
    simp [Bounded.args, Bounded.value, IExp.evalUnsigned, Env.pushIdx, Bounded.checkBlocks,
      OperandExtents.ofFns, Machine.fn, BlockFn.un, Option.filter, indexBookkeeping,
      operandBookkeeping, IExp.bookkeeping, hij, xs, ys, xo, yo, xb, yb, hxi, hyi, xi, yi,
      xl', yl', xlen, ylen, xc, yc, show x.2 + sx * i + 1 ≤ _ from xi,
      show y.2 + sy * i + 1 ≤ _ from yi, show 1 ≤ g by omega, show 13 ≤ g - 1 by omega, hm,
      scalarKernelResources, pure, bind, Except.bind, Except.pure]
    omega
  · omega

/-- Checked copying with independent increments. Every destination cell receives its source
word. Padding and other resident buffers are preserved. The index bound covers dimension
arguments, multiplication by each stride and addition of each base offset. -/
theorem runScalarBounded_copyStridedRoutine {K : Type} (M : Machine K) (τ : Tape K)
    (fmt : StorageFormat) (L : KernelLimits) (m : Mem K) (n sx sy : ℕ) (x y : ℕ × ℕ)
    (hx : StridedOperandFits m.store L.indexValues n x sx)
    (hy : StridedOperandFits m.store L.indexValues n y sy)
    (hn : n < L.indexValues) (hm : m.store.shape.sum * fmt.bytes ≤ L.payloadBytes)
    (hw : 14 * n + 2 ≤ L.instructions) (hsy : 0 < n → 0 < sy)
    (hsep : Fp.Disj (Fp.inView y.1 y.2 ⟨1, some (n, sy)⟩)
      (Fp.inView x.1 x.2 ⟨1, some (n, sx)⟩))
    {words : List K} (hread : m.store.readView x.1 x.2 ⟨1, some (n, sx)⟩ = some words) :
    ∃ out, (copyStridedRoutine (Op := ScalarOp) (Tst := Empty)).body.runScalarBounded
        M τ fmt L (Env.frame [n, sx, sy] [x, y]) m = .ok out ∧
      m.store.EqOff (Fp.inView y.1 y.2 ⟨1, some (n, sy)⟩) out.store ∧
      out.store.readView y.1 y.2 ⟨1, some (n, sy)⟩ = some words := by
  let R := copyStridedRoutine (Op := ScalarOp) (Tst := Empty)
  have hroom : (⟨1, some (n, sy)⟩ : View).Fits y.2 (m.store.len y.1) := by
    intro i hi
    rw [View.offset_runs_one]
    exact (lt_min_iff.mp (hy.word_lt (i := i) (by simpa [View.cells] using hi))).2
  have hblocks : R.SeparatedAt [n, sx, sy] [x, y] := by
    apply Routine.separatedAt_of_blocks rfl
    dsimp [R, copyStridedRoutine]
    routine_nf
    simp [Fp.ApartViews, Fp.views, Fp.disj_bot_left, Fp.disj_bot_right, hsep]
  have hstep := copyStridedRoutine_meets (Op := ScalarOp) (Tst := Empty)
    (isScalar_ofFns M M.fn fun _ => rfl) [n, sx, sy] [x, y] τ m [words] rfl rfl
    (by simp [Mem.Live, hx.live, hy.live]) hblocks
    (Mem.readViews_of_cons hread rfl) (by exact hsy)
    (show (⟨1, some (n, sy)⟩ : View).Fits y.2 (m.store.len y.1) ∧ True from ⟨hroom, trivial⟩)
  obtain ⟨out, hr, hf, _, ys, hreport, hpost⟩ := hstep
  refine ⟨out, (Stmt.runScalarBounded_eq_ok_iff ..).mpr ⟨?_, hr⟩, ?_, ?_⟩
  · exact checkScalar_copyStridedRoutine M fmt L m n sx sy x y hx hy hn hm hw
  · change m.store.EqOff (Fp.views [y] [⟨1, some (n, sy)⟩]) out.store at hf
    simpa only [Fp.views, sup_bot_eq] using hf
  · have hv : out.readViews [y] [⟨1, some (n, sy)⟩] = some ys := hreport
    obtain ⟨zs, zs', hys, hz, hnil⟩ := Mem.readViews_cons_eq_some.mp hv
    obtain rfl : zs' = [] := by simpa using hz.symm
    subst ys
    obtain rfl : zs = words := hpost
    exact hys

end NLAlib.Ops
