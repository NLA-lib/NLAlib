/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuPhysical
public import NLAlibTools.Fortran.LuStorage

/-!
# First-maximum property of the physical IDAMAX binding

The scan consumes a finite strided view over exact rational cells. Equal absolute
values keep the earliest position. Indices returned to Fortran are one-based.

## Main results

* `exactIamax_firstMaximum` discharges the pivot-selection rule for any readable
  first column of a nonempty rectangular matrix.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

private theorem abs_branch (v : ℚ) : (if v < 0 then -v else v) = |v| := by
  split_ifs with hv
  · exact (abs_of_neg hv).symm
  · exact (abs_of_nonneg (le_of_not_gt hv)).symm

private theorem prefix_succ (s : Mem Value) (x : Address) (d k : Nat) (v : ℚ)
    (h : getReal s (atOffset x (k * d)) = some v) :
    pivotPrefix s x d (k + 1) = (pivotPrefix s x d k).map
      (fun best => if best.2 < |v| then (k + 1, |v|) else best) := by
  simp [pivotPrefix, List.range_succ, List.foldlM_append, h, abs_branch, Option.map_eq_bind]

private theorem prefix_spec {rows : Nat} (s : Mem Value) (x : Address) (d : Nat)
    (v : Fin (rows + 1) → ℚ)
    (hread : ∀ i, getReal s (atOffset x (i.val * d)) = some (v i))
    (k : Nat) (hk : 0 < k) (hbound : k ≤ rows + 1) :
    ∃ p : Fin (rows + 1), p.val < k ∧ pivotPrefix s x d k = some (p.val + 1, |v p|) ∧
      (∀ i : Fin (rows + 1), i.val < k → |v i| ≤ |v p|) ∧
      ∀ i : Fin (rows + 1), i < p → |v i| < |v p| := by
  induction k with
  | zero => omega
  | succ k ih =>
    let last : Fin (rows + 1) := ⟨k, by omega⟩
    have hs := prefix_succ s x d k (v last) (hread last)
    by_cases hzero : k = 0
    · subst k
      refine ⟨0, by simp, ?_, ?_, ?_⟩
      · rw [hs]
        simp only [pivotPrefix, List.range_zero, List.foldlM_nil, Option.map_some, pure]
        have hmag : (-1 : ℚ) < |v 0| := lt_of_lt_of_le (by decide : (-1 : ℚ) < 0)
          (abs_nonneg _)
        simp [hmag, last]
      · intro i hi
        have h : i = 0 := Fin.ext (by simpa using hi)
        simp [h]
      · intro i hi
        exact (Fin.not_lt_zero _ hi).elim
    obtain ⟨p, hp, hscan, hmax, hfirst⟩ := ih (by omega) (by omega)
    rw [hscan, Option.map_some] at hs
    by_cases hbig : |v p| < |v last|
    · refine ⟨last, by simp [last], by simpa [hbig] using hs, ?_, ?_⟩
      · intro i hi
        by_cases hj : i.val < k
        · exact (hmax i hj).trans hbig.le
        have he : i = last := Fin.ext (by change i.val = k; omega)
        simp [he]
      · intro i hi
        exact (hmax i hi).trans_lt hbig
    · refine ⟨p, by omega, by simpa [hbig] using hs, ?_, hfirst⟩
      intro i hi
      by_cases hj : i.val < k
      · exact hmax i hj
      have he : i = last := Fin.ext (by change i.val = k; omega)
      simpa [he] using le_of_not_gt hbig

/-- On any readable positive-stride first column, the physical IDAMAX implementation
returns one plus the earliest row attaining the maximum absolute value. -/
theorem exactIamax_firstMaximum {m n : Nat} (s : Mem Value) (x : Address) (d : Nat)
    (hd : 0 < d) (a : Panel m n)
    (hread : ∀ i : Fin (m + 1), getReal s (atOffset x (i.val * d)) = some (a i 0)) :
    ∃ p : Fin (m + 1), FirstMaximum a p ∧
      exactIamax (m + 1 : Nat) x (d : Int) s = some (p.val + 1 : Nat) := by
  obtain ⟨p, _, hs, hmax, hfirst⟩ := prefix_spec s x d (fun i => a i 0) hread
    (m + 1) (by omega) le_rfl
  refine ⟨p, ⟨fun i => hmax i i.isLt, hfirst⟩, ?_⟩
  have hd' : ¬ (d : Int) < 1 := by omega
  simp [exactIamax, hd', hs]


/-- IDAMAX on the first physical column chooses the earliest absolute maximum among
all active rows, independently of matrix padding and base offset. -/
theorem Input.active_first_maximum {m n : Nat} (x : Input m n) (s : State m n) :
    ∃ p : Fin (m + 1), FirstMaximum s.a p ∧
      exactIamax (m + 1 : Nat) (2, x.offA) 1 (x.active s) = some (p.val + 1 : Nat) := by
  apply exactIamax_firstMaximum (x.active s) (2, x.offA) 1 (by decide) s.a
  intro i
  have h := x.active_get_matrix s i 0
  simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at h
  simp [getReal, atOffset, h]

private def selectEnv {m n : Nat} (x : Input m n) (name : String) : Option Address :=
  [("J", (10,0)), ("M", (0,0)), ("A", (2,x.offA)), ("LDA", (3,0))].lookup name

private theorem write_selected {m n : Nat} (x : Input m n) (s : State m n) (p : Fin (m + 1)) :
    (x.active s).write (11, 0) [.int (p.val + 1)] = some (x.active {s with jp := some p}) := by
  have hu : (x.active s).upd (11, 0) (.int (p.val + 1)) = x.active {s with jp := some p} := by
    apply Layout.image_upd_of_word
    intro b k old
    by_cases hb : b = 11
    · subst b
      by_cases hk : k = 0 <;> simp [Layout.word, hk]
    · rw [if_neg (by tauto)]
      unfold Layout.word
      split <;> first | rfl | contradiction
  rw [Mem.write_eq_some, Mem.updBlock_singleton, hu]
  simp [Input.active, Layout.image, Input.layout, Store.len]

private abbrev reader {m n : Nat} (x : Input m n) (s : State m n) (fn : FunctionBindings) :=
  resolveActual dgetf2.toInterface fn (selectEnv x) (x.active s)

private abbrev countExpr := Source.add Source.mLeft Source.one
private abbrev queryExpr := Source.ap "IDAMAX" [countExpr, Source.jj, Source.one]

variable {m n : Nat} (x : Input m n) (s : State m n) (fn : FunctionBindings)

private theorem operation (name : String) (args : List Expr) (h : dgetf2.find? name = none) :
    reader x s fn (.app name args) =
      ⟨actualFunction fn (x.active s) name (args.map (reader x s fn)), none⟩ := by
  simp only [reader, resolveActual, h]

private theorem index_value : reader x s fn Source.j = ⟨some (.int 1), some (10,0)⟩ := by
  have h : (x.active s).store.get 10 0 = some (.int 1) := by
    unfold Input.active; rw [Layout.image_get]; rfl
  have a : selectEnv x "J" = some (10,0) := by cbv
  simp [reader, Source.j, resolveActual, readExpr, a, h]

private theorem rows_value :
    reader x s fn (Source.v "M") = ⟨some (.int (m + 1)), some (0,0)⟩ := by
  have h : (x.active s).store.get 0 0 = some (.int (m + 1)) := by
    unfold Input.active; rw [Layout.image_get]; rfl
  have a : selectEnv x "M" = some (0,0) := by cbv
  simp [reader, resolveActual, readExpr, a, h]

private theorem one_value : reader x s fn Source.one = ⟨some (.int 1), none⟩ := by
  simp [reader, Source.one, resolveActual, readExpr, checkedInteger]

private theorem matrix_start : (reader x s fn Source.jj).location = some (2, x.offA) := by
  let decl : Decl := {name := "A", ty := .double, shape := ["LDA","*"], access := .inout}
  have hf : dgetf2.find? "A" = some decl := by cbv
  have aa : selectEnv x "A" = some (2,x.offA) := by cbv
  have al : selectEnv x "LDA" = some (3,0) := by cbv
  have hl : (x.active s).store.get 3 0 = some (.int x.lda) := by
    unfold Input.active; rw [Layout.image_get]; rfl
  have hld : (1 : Int) ≤ x.lda := by have := x.stride_ok; omega
  let rd := reader x s fn
  have hA : (rd Source.jj).location = (do
      let args ← [rd Source.j, rd Source.j].mapM Actual.value
      elementAddress dgetf2.toInterface "A" (selectEnv x) (← selectEnv x "A") args
        (x.active s)) := by
    simp only [rd, reader, Source.jj, Source.a, resolveActual, List.map_cons, List.map_nil, hf]
    rw [aa]; rfl
  rw [hA]
  simp [rd, index_value, aa, al, elementAddress, hf, decl, hl, hld]

private theorem binary_result (name : String) (a b : Expr) (va vb : Actual)
    (h : dgetf2.find? name = none) (ha : reader x s fn a = va)
    (hb : reader x s fn b = vb) :
    reader x s fn (.app name [a,b]) = ⟨actualFunction fn (x.active s) name [va,vb], none⟩ := by
  rw [operation x s fn name _ h]
  simp only [List.map_cons, List.map_nil, ha, hb]

private theorem checked_nat (i : Nat) (h : i ≤ 2147483647) :
    checkedInteger i = some (.int i) := by
  unfold checkedInteger
  rw [if_pos (by constructor <;> omega)]

private theorem subtract_row (fn : FunctionBindings) (mem : Mem Value) (m : Nat)
    (h : m ≤ 2147483647) (locl locr : Option Address) :
    actualFunction fn mem "-" [⟨some (.int (m + 1)),locl⟩, ⟨some (.int 1),locr⟩] =
      some (.int m) := by
  change checkedInteger ((m + 1 : Int) - 1) = _
  simpa using checked_nat m h

private theorem actualPlus (fn : FunctionBindings) (mem : Mem Value) (x y : Value)
    (a b : Option Address) :
    actualFunction fn mem "+" [⟨some x, a⟩, ⟨some y, b⟩] = applyOperator "+" [x, y] := by
  simp [actualFunction]
private theorem applyPlus (x y : Int) :
    applyOperator "+" [.int x, .int y] = checkedInteger (x + y) := by
  simp only [applyOperator]
private theorem checkedSucc (k : Nat) (h : k + 1 ≤ 2147483647) :
    checkedInteger ((k : Int) + 1) = some (.int (k + 1)) := by
  unfold checkedInteger
  rw [if_pos (by constructor <;> omega)]
private theorem add_one (fn : FunctionBindings) (mem : Mem Value) (k : Nat)
    (h : k + 1 ≤ 2147483647) (locl locr : Option Address) :
    actualFunction fn mem "+" [⟨some (.int k), locl⟩, ⟨some (.int 1), locr⟩] =
      some (.int (k + 1)) :=
  (actualPlus fn mem _ _ _ _).trans ((applyPlus _ _).trans (checkedSucc k h))

private theorem pivot_offset : reader x s fn (Source.sub Source.j Source.one) =
    ⟨some (.int 0), none⟩ := by
  rw [binary_result x s fn "-" _ _ _ _ (by cbv) (index_value x s fn) (one_value x s fn)]
  rfl

private theorem remaining : reader x s fn Source.mLeft = ⟨some (.int m), none⟩ := by
  rw [binary_result x s fn "-" _ _ _ _ (by cbv) (rows_value x s fn) (index_value x s fn)]
  rw [subtract_row fn (x.active s) m]
  have := x.stride_ok
  have : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
  omega

private theorem count_value : reader x s fn countExpr = ⟨some (.int (m + 1)), none⟩ := by
  rw [binary_result x s fn "+" _ _ _ _ (by cbv) (remaining x s fn) (one_value x s fn)]
  rw [add_one fn (x.active s) m]
  have := x.stride_ok
  have : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
  omega

private theorem query_raw (f : FunctionBindings) (mem : Mem Value) (length index : Nat)
    (mid : Actual) (a : Address) (hloc : mid.location = some a)
    (hq : f.iamax length a 1 mem = some (index : Int)) (hi : index ≤ 2147483647) :
    actualFunction f mem "IDAMAX" [⟨some (.int length), none⟩, mid, ⟨some (.int 1),none⟩] =
      some (.int index) := by
  simp only [actualFunction, integerValue, Option.pure_def, Bind.bind, Option.bind_some, hloc, hq]
  exact checked_nat index hi

private theorem search_value (p : Fin (m + 1))
    (hp : fn.iamax (m + 1 : Nat) (2, x.offA) 1 (x.active s) = some (p.val + 1 : Nat)) :
    reader x s fn queryExpr = ⟨some (.int (p.val + 1)), none⟩ := by
  rw [operation x s fn "IDAMAX" _ (by cbv)]
  simp only [List.map_cons, List.map_nil, count_value, one_value]
  have hi : p.val + 1 ≤ 2147483647 := by
    have := x.stride_ok
    have : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
    omega
  have h := query_raw fn _ (m + 1) (p.val + 1) _ _ (matrix_start x s fn) hp hi
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun v => (⟨v, none⟩ : Actual)) h

private theorem add_zero_left (f : FunctionBindings) (mem : Mem Value) (v : Nat)
    (h : v ≤ 2147483647) :
    actualFunction f mem "+" [⟨some (.int 0),none⟩, ⟨some (.int v),none⟩] =
      some (.int v) := by
  simp only [actualFunction, List.mapM_cons, List.mapM_nil, Option.pure_def, Bind.bind,
    Option.bind_some, applyOperator, zero_add]
  exact checked_nat v h

private theorem select_expression (p : Fin (m + 1))
    (hp : fn.iamax (m + 1 : Nat) (2, x.offA) 1 (x.active s) = some (p.val + 1 : Nat)) :
    (reader x s fn (Source.add (Source.sub Source.j Source.one) queryExpr)).value =
      some (.int (p.val + 1)) := by
  rw [binary_result x s fn "+" _ _ _ _ (by cbv) (pivot_offset x s fn) (search_value x s fn p hp)]
  have hi : p.val + 1 ≤ 2147483647 := by
    have := x.stride_ok
    have : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
    omega
  exact add_zero_left fn (x.active s) (p.val + 1) hi

/-- A first-maximum law for the external function suffices to discharge the complete
generated nested integer expression, its range checks and the write to JP. -/
theorem Input.select_of_iamax {m n : Nat} (x : Input m n) (s : State m n)
    (fn : FunctionBindings) (ext : Externals) (τ : Tape Value) (p : Fin (m + 1))
    (hp : fn.iamax (m + 1 : Nat) (2, x.offA) 1 (x.active s) = some (p.val + 1 : Nat)) :
    Runs (interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface fn)) τ x
      Source.select s {s with jp := some p} := by
  unfold Runs Source.select
  apply eval_call_of (dims := []) (a := [(10,0),(0,0),(2,x.offA),(3,0)]) (b := [(11,0)])
    rfl (by conv => lhs; arg 2; cbv
            rfl) rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]
  · rw [x.active_shape, x.active_shape]
  · simp only [interpretation, readAt, withFunctions]
    conv => pattern List.eraseDups _; cbv
    change (reader x s fn (Source.add (Source.sub Source.j Source.one) queryExpr)).value.bind
      (fun v => (x.active s).write (11, 0) [v]) = _
    rw [select_expression x s fn p hp]
    exact write_selected x s p

end NLAlib.Fortran.Lu
