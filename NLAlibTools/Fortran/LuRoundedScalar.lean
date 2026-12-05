/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedPrimitives
public import NLAlibTools.Fortran.LuRoundedPhysical

/-!
# Physical scalar operations of the rounded LU loop

The generated scalar operations access the signed arguments and locals of an arbitrary
loop round. The range hypothesis on the ABI includes the values after the last iteration.

## Main results

* `outer_index` and `inner_index` execute the generated loop setters.
* `below_reads` and `trailing_reads` identify the physical size comparisons.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat} (x : Call m n) (op : RoundedOps) (f : FunctionBindings)
    (ext : Externals) (τ : Tape Value)

local notation "I" => roundedInterp op f ext

/-- Reduce declaration metadata once before evaluating operand addresses. -/
macro "rounded_addresses" : tactic => `(tactic|
  (conv => lhs; arg 2; cbv
   rfl))

/-- Establish the signed default integer range for a size or loop value. -/
theorem Call.checked {a : Nat} (hi : a ≤ maxInteger) :
    checkedInteger a = some (.int a) := by
  unfold checkedInteger
  have : a ≤ 2147483647 := hi
  rw [if_pos (by constructor <;> omega)]

/-- Every non-array scratch update keeps the original buffer lengths. -/
theorem Call.same_shape (s t : Frame m n) : (x.mem s).store.shape = (x.mem t).store.shape := by
  simp [Call.mem, Call.scope, Call.caller, Store.shape, Call.matrix, Call.pivots]

/-- Physical running flag at a native loop boundary. -/
theorem flag_at (ρ : Env) (s : Frame m n)
    (h : Operand.evalList ρ [dgetf2.flag] = some [(12, 0)]) : Live I ρ (x.mem s) := by
  unfold Live
  rw [Interp.testAt_eq (d := []) (a := [(12, 0)]) rfl h]
  rfl

/-- Set the outer one-based iteration counter, including at the final count. -/
theorem outer_index (j : Nat) (hj : j ≤ min m n) (s : Frame m n) :
    eval I τ (setIndex "J" dgetf2.depth) (x.outer j) (x.mem s) =
      some (x.mem {s with j := some (j + 1)}) := by
  apply eval_call_of (dims := [j + 1]) (a := []) (b := [(10, 0)]) rfl rfl rfl
  · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · exact x.same_shape _ _
  · have h := x.hint
    have hc := Call.checked (a := j + 1) (by omega)
    simp only [roundedInterp, interpretation, hc]
    change (x.mem s).write (10, 0) [.int (j + 1 : Nat)] = _
    rfl

/-- Set the inner one-based iteration counter, including at the final count. -/
theorem inner_index (k : Fin (min m n)) (t : Nat) (ht : t ≤ rowsBelow m k.val) (s : Frame m n) :
    eval I τ (setIndex "I" bodyDepth) (x.inner k.val t) (x.mem s) =
      some (x.mem {s with i := some (t + 1)}) := by
  apply eval_call_of (dims := [t + 1]) (a := []) (b := [(9, 0)]) rfl rfl rfl
  · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · exact x.same_shape _ _
  · have h := x.hint
    have hc := Call.checked (a := t + 1) (by unfold rowsBelow at ht; omega)
    simp only [roundedInterp, interpretation, hc]
    change (x.mem s).write (9, 0) [.int (t + 1 : Nat)] = _
    rfl

/-- Bind physical addresses to their source names for one elementary read or assignment. -/
abbrev addresses (names : List String) (ins : List Address) (v : String) : Option Address :=
  (names.zip ins).lookup v

/-- Interpret a division-free generated expression with external named functions. -/
abbrev actual (f : FunctionBindings) (addr : String → Option Address) (μ : Mem Value) :=
  resolveActual dgetf2.toInterface f addr μ

/-- Reading a scalar preserves its address as a possible sequence-associated actual. -/
theorem var_actual (f : FunctionBindings) (addr : String → Option Address) (μ : Mem Value)
    (name : String) (a : Address) (v : Value) (ha : addr name = some a)
    (hv : μ.store.get a.1 a.2 = some v) :
    actual f addr μ (.var name) = ⟨some v, some a⟩ := by
  simp [actual, resolveActual, readExpr, ha, hv]

/-- Dispatch a binary operation only after both actuals are resolved. -/
theorem binary_actual (f : FunctionBindings) (addr : String → Option Address) (μ : Mem Value)
    (name : String) (hname : dgetf2.find? name = none) (a b : Expr) (va vb : Actual)
    (ha : actual f addr μ a = va) (hb : actual f addr μ b = vb) :
    actual f addr μ (.app name [a, b]) = ⟨actualFunction f μ name [va, vb], none⟩ := by
  rw [actual, resolveActual]
  simp only [List.map_cons, List.map_nil, hname]
  change (⟨actualFunction f μ name [actual f addr μ a, actual f addr μ b], none⟩ : Actual) = _
  rw [ha, hb]

/-- The current J scratch cell as a one-based value. -/
theorem Call.j_word (s : Frame m n) {k : Nat} (hj : s.j = some (k + 1)) :
    (x.mem s).store.get 10 0 = some (.int (k + 1 : Nat)) := by
  simp [Call.mem, Call.scope, Call.caller, Store.get, hj]

/-- The selected-row scratch cell carries the absolute one-based pivot. -/
theorem Call.jp_word (s : Frame m n) {p : Fin m} (hp : s.jp = some p) :
    (x.mem s).store.get 11 0 = some (.int (p.val + 1 : Nat)) := by
  change s.jp.map _ = _
  rw [hp]; rfl

/-- Read a division-free condition through the actual generated operand bindings. -/
theorem reads_of (k : Fin (min m n)) (s : Frame m n) (e : Expr) (b : Bool)
    (names : List String) (ins : List Address) (ha : Operand.evalList (x.outer k.val)
      (dgetf2.inputs [e]) = some ins) (hn : ([e].flatMap (Expr.refs dgetf2.toInterface)).eraseDups
      = names) (hd : containsQuotient e = false)
    (h : (actual f (addresses names ins) (x.mem s) e).value = some (.logical b)) :
    Reads I x k e s b := by
  unfold Reads
  rw [Interp.testAt_eq (d := []) (a := ins) rfl ha]
  simp only [roundedInterp, interpretation, readAt, hn]
  change ((roundedActual _ _ _ _ _ e).value.bind _) = _
  rw [roundedActual_of_no_divide _ _ _ _ _ _ hd]
  change ((actual f (addresses names ins) (x.mem s) e).value.bind _) = _
  rw [h]; rfl

/-- Read a division-free native loop count through its generated named operands. -/
theorem count_of (s : Frame m n) (e : Expr) (ρ : Env) (v : Nat)
    (names : List String) (ins : List Address)
    (ha : Operand.evalList ρ (dgetf2.inputs [e]) = some ins)
    (hn : ([e].flatMap (Expr.refs dgetf2.toInterface)).eraseDups = names)
    (hd : containsQuotient e = false)
    (h : (actual f (addresses names ins) (x.mem s) e).value = some (.int v)) :
    Count I e ρ (x.mem s) v := by
  refine ⟨ins, ha, ?_⟩
  simp only [roundedInterp, interpretation, readAt, hn]
  change ((roundedActual _ _ _ _ _ e).value.bind _) = _
  rw [roundedActual_of_no_divide _ _ _ _ _ _ hd]
  change ((actual f (addresses names ins) (x.mem s) e).value.bind _) = _
  rw [h]; rfl

/-- Integer addition in the selected finite kind. -/
theorem plus_nat (f : FunctionBindings) (μ : Mem Value) (a b c : Nat)
    (l r : Option Address) (h : a + b = c) (hc : c ≤ maxInteger) :
    actualFunction f μ "+" [⟨some (.int a), l⟩, ⟨some (.int b), r⟩] = some (.int c) := by
  have he : (a : Int) + b = (c : Int) := by omega
  change checkedInteger ((a : Int) + b) = _
  rw [he, Call.checked hc]

/-- Integer subtraction in the selected finite kind, with a nonnegative result. -/
theorem minus_nat (f : FunctionBindings) (μ : Mem Value) (a b c : Nat)
    (l r : Option Address) (h : a = b + c) (hc : c ≤ maxInteger) :
    actualFunction f μ "-" [⟨some (.int a), l⟩, ⟨some (.int b), r⟩] = some (.int c) := by
  have he : (a : Int) - b = (c : Int) := by omega
  change checkedInteger ((a : Int) - b) = _
  rw [he, Call.checked hc]

/-- Minimum of the two dimensions as computed by the Fortran intrinsic. -/
theorem active_actual (s : Frame m n) (addr : String → Option Address)
    (hm : addr "M" = some (0, 0)) (hn : addr "N" = some (1, 0)) :
    actual f addr (x.mem s) Source.active = ⟨some (.int (min m n : Nat)), none⟩ := by
  rw [binary_actual _ _ _ "MIN" rfl _ _ _ _
    (var_actual _ _ _ "M" (0, 0) (.int m) hm rfl)
    (var_actual _ _ _ "N" (1, 0) (.int n) hn rfl)]
  change (⟨some (.int (min (m : Int) (n : Int))), none⟩ : Actual) = _
  simp

/-- The outer count is the smaller physical input dimension. -/
theorem outer_count (s : Frame m n) : Count I Source.active x.envScope (x.mem s) (min m n) := by
  apply count_of x op f ext s _ _ _ ["M", "N"] [(0, 0), (1, 0)]
    (by rounded_addresses) (by cbv) (by cbv)
  exact congrArg Actual.value (active_actual x f s _ rfl rfl)

/-- Current remaining row count. -/
theorem remaining_actual (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1))
    (addr : String → Option Address) (hm : addr "M" = some (0, 0))
    (hJ : addr "J" = some (10, 0)) :
    actual f addr (x.mem s) Source.divisions = ⟨some (.int (rowsBelow m k.val)), none⟩ := by
  unfold Source.divisions
  rw [binary_actual _ _ _ "-" rfl _ _ _ _
    (var_actual _ _ _ "M" (0, 0) (.int m) hm rfl)
    (var_actual _ _ _ "J" (10, 0) _ hJ (x.j_word _ hj))]
  have hfit := x.hint
  have he := minus_nat f (x.mem s) m (k.val + 1) (rowsBelow m k.val)
    (some (0, 0)) (some (10, 0)) (by unfold rowsBelow; omega) (by unfold rowsBelow; omega)
  rw [he]

/-- The inner loop evaluates M-J in the physical state that established the loop. -/
theorem inner_count (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Count I Source.divisions (x.outer k.val) (x.mem s) (rowsBelow m k.val) := by
  apply count_of x op f ext s _ _ _ ["M", "J"] [(0, 0), (10, 0)]
    (by rounded_addresses) (by cbv) (by cbv)
  exact congrArg Actual.value (remaining_actual x f k s hj _ rfl rfl)

/-- Test whether there are rows strictly below the pivot. -/
theorem below_reads (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Reads I x k Source.below s (decide (k.val + 1 < m)) := by
  apply reads_of x op f ext k s _ _ ["J", "M"] [(10, 0), (0, 0)]
    (by rounded_addresses) (by cbv) (by cbv)
  unfold Source.below
  rw [binary_actual _ _ _ ".LT." rfl _ _ _ _
    (var_actual _ _ _ "J" (10, 0) _ rfl (x.j_word _ hj))
    (var_actual _ _ _ "M" (0, 0) (.int m) rfl rfl)]
  change some (Value.logical (decide (((k.val + 1 : Nat) : Int) < m))) = _
  simp; omega

/-- Test whether both trailing dimensions are positive. -/
theorem trailing_reads (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Reads I x k Source.trailing s (decide (k.val + 1 < min m n)) := by
  apply reads_of x op f ext k s _ _ ["J", "M", "N"] [(10, 0), (0, 0), (1, 0)]
    (by rounded_addresses) (by cbv) (by cbv)
  unfold Source.trailing
  rw [binary_actual _ _ _ ".LT." rfl _ _ _ _
    (var_actual _ _ _ "J" (10, 0) _ rfl (x.j_word _ hj)) (active_actual x f s _ rfl rfl)]
  change some (Value.logical (decide (((k.val + 1 : Nat) : Int) < (min m n : Nat)))) = _
  by_cases hh : k.val + 1 < min m n
  · have hi : ((k.val + 1 : Nat) : Int) < (min m n : Nat) := by omega
    simp only [hh, hi, decide_true]
  · have hi : ¬((k.val + 1 : Nat) : Int) < (min m n : Nat) := by omega
    simp only [hh, hi, decide_false]

/-- Compare the selected physical row to the one-based loop index. -/
theorem moved_reads (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Reads I x k Source.moved s (decide (p ≠ stageRow k)) := by
  apply reads_of x op f ext k s _ _ ["JP", "J"] [(11, 0), (10, 0)]
    (by rounded_addresses) (by cbv) (by cbv)
  unfold Source.moved
  rw [binary_actual _ _ _ ".NE." rfl _ _ _ _
    (var_actual _ _ _ "JP" (11, 0) _ rfl (x.jp_word _ hp))
    (var_actual _ _ _ "J" (10, 0) _ rfl (x.j_word _ hj))]
  by_cases he : p = stageRow k
  · subst p; simp [actualFunction, applyOperator, stageRow]
  · have hn : p.val ≠ k.val := fun hh => he (Fin.ext hh)
    simp [actualFunction, applyOperator, he, hn]

/-- The physical state reports a zero pivot at most once. -/
theorem unreported_reads (k : Fin (min m n)) (s : Frame m n) :
    Reads I x k Source.unreported s (decide (s.info = 0)) := by
  apply reads_of x op f ext k s _ _ ["INFO"] [(5, 0)]
    (by rounded_addresses) (by cbv) (by cbv)
  unfold Source.unreported
  have hz : actual f (addresses ["INFO"] [(5, 0)]) (x.mem s) (.int 0) =
      ⟨some (.int 0), none⟩ := by simp [actual, resolveActual, readExpr, checkedInteger]
  rw [binary_actual _ _ _ ".EQ." rfl _ _ _ _
    (var_actual _ _ _ "INFO" (5, 0) (.int s.info) rfl rfl) hz]
  by_cases h : s.info = 0 <;> simp [actualFunction, applyOperator, h]

/-- A source assignment from a division-free expression writes its actual target. -/
theorem assign_of (k : Fin (min m n)) (s t : Frame m n) (name : String)
    (e : Expr) (v : Value) (a : Address) (names : List String) (ins : List Address)
    (hi : Operand.evalList (x.outer k.val) (dgetf2.inputs [e]) = some ins)
    (ho : Operand.evalList (x.outer k.val) [dgetf2.operand name] = some [a])
    (hn : ([e].flatMap (Expr.refs dgetf2.toInterface)).eraseDups = names)
    (hd : containsQuotient e = false) (hl : (x.mem s).Live (ins ++ [a]))
    (hv : (actual f (addresses names ins) (x.mem s) e).value = some v)
    (hw : (x.mem s).write a [v] = some (x.mem t)) :
    Runs I τ x k (.assign name e) s t := by
  apply eval_call_of (dims := []) (a := ins) (b := [a]) rfl hi ho hl (x.same_shape t s)
  simp only [roundedInterp, interpretation, readAt, hn]
  change ((roundedActual _ _ _ _ _ e).value.bind _) = _
  rw [roundedActual_of_no_divide _ _ _ _ _ _ hd]
  change ((actual f (addresses names ins) (x.mem s) e).value.bind _) = _
  rw [hv]; exact hw

/-- Copy J into the caller's INFO word for the first zero pivot. -/
theorem report_runs (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Runs I τ x k Source.report s {s with info := k.val + 1} := by
  apply assign_of x op f ext τ k s _ "INFO" Source.j (.int (k.val + 1 : Nat)) (5, 0)
    ["J"] [(10, 0)] (by rounded_addresses) rfl (by cbv) (by cbv)
  · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · exact congrArg Actual.value (var_actual f _ _ "J" (10, 0) _ rfl (x.j_word _ hj))
  · rfl

end NLAlib.Fortran.Lu.RoundedRun
