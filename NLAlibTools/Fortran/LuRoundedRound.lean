/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedPrimitives

/-!
# Rounded execution of an arbitrary generated LU round

The direct branch runs an entire inner loop of rounded scalar divisions. The other branch
calls DSCAL with one common rounded reciprocal. Singular columns record only the first zero.

## Main results

* `round_run` computes the physical result of the generated native loop body at any stage.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

variable {m n : Nat} {x : Call m n} {op : RoundedOps} {pick : Selector m n}
variable {I : Interp Op Test Value} {τ : Tape Value} {k : Fin (min m n)}

private theorem seq_of (h : Scalars I τ x op pick) {a b : Code} {s t v : Frame m n}
    (ha : Runs I τ x k a s t) (hb : Runs I τ x k b t v) : Runs I τ x k (.seq a b) s v :=
  Control.seq_code ha (h.outerLive _ _) hb

private theorem branch_true {a b : Code} {e : Expr} {s t : Frame m n}
    (he : Reads I x k e s true) (ha : Runs I τ x k a s t) :
    Runs I τ x k (.branch e a b) s t := Control.branch_code true he ha

private theorem branch_false {a b : Code} {e : Expr} {s t : Frame m n}
    (he : Reads I x k e s false) (hb : Runs I τ x k b s t) :
    Runs I τ x k (.branch e a b) s t := Control.branch_code false he hb

/-- The matrix and scratch after t scalar divisions, before the loop-exit setter. -/
private def prefixFrame (op : RoundedOps) (s : Frame m n) (k : Fin (min m n))
    (t : Nat) : Frame m n :=
  {s with a := dividePrefix op s.a k t, i := if t = 0 then s.i else some t}

private theorem direct_run (h : Scalars I τ x op pick) (s : Frame m n)
    (hj : s.j = some (k.val + 1)) (hn : s.a (stageRow k) (stageCol k) ≠ 0) :
    Runs I τ x k (.count "I" Source.divisions Source.divide) s
      {s with
        a := dividePrefix op s.a k (rowsBelow m k.val)
        i := some (rowsBelow m k.val + 1)} := by
  let state := fun t => prefixFrame op s k t
  have hstart : state 0 = s := by simp [state, prefixFrame]
  have hstep (t : Nat) (ht : t < rowsBelow m k.val) :
      eval I τ (.seq (setIndex "I" bodyDepth)
        (Source.divide.lower dgetf2.toInterface (bodyDepth + 2)))
        (x.inner k.val t) (x.mem (state t)) = some (x.mem (state (t+1))) := by
    apply Control.seq_run (h.innerIndex k t ht.le (state t))
    let w := {state t with i := some (t + 1)}
    have hp : w.a (stageRow k) (stageCol k) ≠ 0 := by
      simpa [w, state, prefixFrame, dividePrefix, stageRow] using hn
    have hd := h.divide k t ht w hj rfl hp
    simpa [w, state, prefixFrame, dividePrefix_succ] using hd
  have hend := h.innerIndex k (rowsBelow m k.val) le_rfl (state (rowsBelow m k.val))
  have hc := Control.run_count (I := I) (τ := τ) (ρ := x.outer k.val) (d := bodyDepth)
    "I" Source.divisions Source.divide (rowsBelow m k.val) (fun j => x.mem (state j))
    rfl (by have := x.hint; unfold rowsBelow; omega) (hstart ▸ h.innerCount k s hj)
    (fun j _ => h.innerLive k j (state j)) hstep hend
  unfold Runs
  rw [hstart] at hc
  simpa only [state, prefixFrame] using hc

private theorem swap_run (h : Scalars I τ x op pick) (hb : Blas I τ x op)
    (s : Frame m n) (p : Fin m) (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Runs I τ x k (.branch Source.moved Source.exchange .skip) s {s with a := swapRows s.a k p} := by
  by_cases he : p = stageRow k
  · subst p
    rw [swapRows_self]
    exact branch_false (by simpa using h.moved k s (stageRow k) hj hp) rfl
  · exact branch_true (by simpa [he] using h.moved k s p hj hp) (hb.exchange k s p hj hp he)

/-- Final I scratch on the positive-pivot scaling path. -/
def scaledIndex (sf : ℚ) (p : ℚ) (k : Fin (min m n)) (prior : Option Nat) :=
  if k.val + 1 < m ∧ |p| < sf then some (rowsBelow m k.val + 1) else prior

private theorem column_run (h : Scalars I τ x op pick) (hb : Blas I τ x op)
    (s : Frame m n) (hj : s.j = some (k.val + 1))
    (hn : s.a (stageRow k) (stageCol k) ≠ 0) :
    Runs I τ x k (.branch Source.below
      (.branch Source.safe Source.scale (.count "I" Source.divisions Source.divide)) .skip) s
        {s with
          a := roundedColumn op x.sf s.a k
          i := scaledIndex x.sf (s.a (stageRow k) (stageCol k)) k s.i} := by
  by_cases below : k.val + 1 < m
  · by_cases safe : x.sf ≤ |s.a (stageRow k) (stageCol k)|
    · rw [scaledIndex, if_neg (by simp [not_lt.mpr safe])]
      exact branch_true (by simpa [below] using h.below k s hj)
        (branch_true (by simpa [safe] using h.safe k s hj) (hb.scale k s hj below safe))
    · rw [scaledIndex, if_pos ⟨below, lt_of_not_ge safe⟩]
      refine branch_true (by simpa [below] using h.below k s hj)
        (branch_false (by simpa [safe] using h.safe k s hj) ?_)
      simpa only [rowsBelow, dividePrefix_full op x.sf s.a k hn (lt_of_not_ge safe)] using
        direct_run h s hj hn
  · have hk := (stageRow k).isLt
    have he : k.val + 1 = m := by change k.val < m at hk; omega
    rw [roundedColumn_empty op x.sf s.a k he]
    rw [scaledIndex, if_neg (by simp [below])]
    exact branch_false (by simpa [below] using h.below k s hj) rfl

private theorem ger_run (h : Scalars I τ x op pick) (hb : Blas I τ x op)
    (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Runs I τ x k (.branch Source.trailing Source.update .skip) s
      {s with a := roundedGer op s.a k} := by
  by_cases ht : k.val + 1 < min m n
  · exact branch_true (by simpa [ht] using h.trailing k s hj) (hb.update k s hj ht)
  · have he : k.val + 1 = m ∨ k.val + 1 = n := by omega
    rw [roundedGer_empty op s.a k he]
    exact branch_false (by simpa [ht] using h.trailing k s hj) rfl

/-- First zero pivot updates INFO; later stages retain the first reported position. -/
def stageInfo (a : Rect m n) (k : Fin (min m n)) (p : Fin m) (info : Nat) : Nat :=
  if a p (stageCol k) = 0 ∧ info = 0 then k.val + 1 else info

/-- Mathematical result and local scratch of the native outer round. The local I value is
private after the routine exits and depends on the selected scaling path. -/
def resultFrame (op : RoundedOps) (x : Call m n) (s : Frame m n)
    (k : Fin (min m n)) (p : Fin m) : Frame m n :=
  {(recordPivot s k p) with
    a := roundedStep op x.sf s.a k p
    info := stageInfo s.a k p s.info, j := some (k.val + 1), jp := some p
    i := if s.a p (stageCol k) = 0 then s.i else scaledIndex x.sf (s.a p (stageCol k)) k s.i}

private theorem report_run (h : Scalars I τ x op pick) (s : Frame m n)
    (p : Fin m) (hj : s.j = some (k.val + 1)) (hz : s.a p (stageCol k) = 0) :
    Runs I τ x k (.branch Source.unreported Source.report .skip) s
      {s with info := stageInfo s.a k p s.info} := by
  by_cases hzero : s.info = 0
  · simpa only [stageInfo, hz, hzero, and_self, if_true] using
      (branch_true (a := Source.report) (b := .skip) (by simpa [hzero] using h.unreported k s)
        (h.report k s hj))
  · rw [stageInfo, if_neg (by tauto)]
    exact branch_false (by simpa [hzero] using h.unreported k s) rfl

/-- Execute an arbitrary round of the actual generated outer DO. The selected row is the
first maximum of the current remaining column. The matrix, INFO and pivot log are determined;
the private I scratch follows the selected scaling path. -/
theorem round_run (h : Scalars I τ x op pick) (hb : Blas I τ x op)
    (hpick : ∀ a k, StagePivot a k (pick a k)) (s : Frame m n) (k : Fin (min m n)) :
    eval I τ roundTree (x.outer k.val) (x.mem s) =
      some (x.mem (resultFrame op x s k (pick s.a k))) := by
  let p := pick s.a k
  let jstate := {s with j := some (k.val + 1)}
  let mark := recordPivot {jstate with jp := some p} k p
  have start := h.outerIndex k.val k.isLt.le s
  have select := h.select k jstate rfl
  have save := h.save k {jstate with jp := some p} p rfl rfl
  by_cases hz : s.a p (stageCol k) = 0
  · have hpr : p = stageRow k := ((hpick s.a k).zero_column hz).1
    have prep : Runs I τ x k (.branch Source.nonzero Source.prepare
        (.branch Source.unreported Source.report .skip)) mark
        {mark with info := stageInfo s.a k p s.info} :=
      branch_false (by simpa [mark, recordPivot, jstate, hz]
        using h.nonzero k mark p rfl rfl) (report_run h mark p rfl hz)
    have finish := ger_run h hb {mark with info := stageInfo s.a k p s.info} (k := k) rfl
    refine Control.seq_run start (seq_of h select (seq_of h save (seq_of h prep ?_)))
    have hz' : s.a (stageRow k) (stageCol k) = 0 := hpr ▸ hz
    have ha : roundedStep op x.sf s.a k p = roundedGer op s.a k := by
      rw [roundedStep, hpr, swapRows_self, roundedColumn_zero op x.sf s.a k hz']
    change Runs I τ x k _ _ (resultFrame op x s k p)
    simpa only [resultFrame, ha, mark, jstate, recordPivot, hz, if_true] using finish
  · have hpiv : (swapRows mark.a k p) (stageRow k) (stageCol k) ≠ 0 := by
      simpa [swapRows, mark, recordPivot, jstate] using hz
    let idx := scaledIndex x.sf ((swapRows mark.a k p) (stageRow k) (stageCol k)) k mark.i
    have hscale := column_run h hb {mark with a := swapRows mark.a k p} rfl hpiv
    have prep := seq_of h (swap_run h hb mark p rfl rfl (k := k)) hscale
    have nz : Reads I x k Source.nonzero mark true := by
      simpa [mark, recordPivot, jstate, hz] using h.nonzero k mark p rfl rfl
    have go := branch_true (b := .branch Source.unreported Source.report .skip) nz prep
    have finish := ger_run h hb
      {mark with a := roundedColumn op x.sf (swapRows mark.a k p) k, i := idx} (k := k) rfl
    refine Control.seq_run start (seq_of h select (seq_of h save (seq_of h go ?_)))
    change Runs I τ x k _ _ (resultFrame op x s k p)
    have hv : (swapRows s.a k p) (stageRow k) (stageCol k) = s.a p (stageCol k) := by
      simp [swapRows]
    simpa only [resultFrame, roundedStep, stageInfo, idx, hv, mark, jstate, recordPivot, hz,
      false_and, if_false] using finish

end NLAlib.Fortran.Lu.RoundedRun
