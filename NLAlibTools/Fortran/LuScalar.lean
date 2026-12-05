/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuStorage
public import NLAlibTools.Fortran.LuPhysical

/-!
# Scalar execution of the generated first LU iteration

The pure scalar instructions of the iteration can be evaluated on the physical
image for arbitrary external functions and subroutine calls.
-/

-- Check the generated expression reductions sequentially to bound peak elaboration memory.
set_option Elab.async false

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

variable {m n : Nat}

/-- Interpret DGETF2 scalar instructions with the supplied external bindings. -/
abbrev scalarInterp (fn : FunctionBindings) (ext : Externals) :=
  interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface fn)

/-- Reduce a scalar fetch without normalizing the other buffers in the physical image. -/
local macro "lu_cell" : tactic => `(tactic|
  (unfold Input.active
   rw [Layout.image_get]
   rfl))

/-- The caller image initializes and preserves the private running flag. -/
theorem active_running (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) :
    (scalarInterp fn ext).testAt .running [] [dgetf2.flag] x.env (x.active s) = some true := by
  rw [Interp.testAt_eq (d := []) (a := [(12, 0)]) rfl rfl]
  have h : (x.active s).store.get 12 0 = some (.logical true) := by lu_cell
  simp only [scalarInterp, interpretation, h, Bind.bind, Option.bind_some, Option.pure_def]

/-- The inner loop extends the index environment without changing the running flag. -/
theorem active_inner_running (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (j : Nat) :
    (scalarInterp fn ext).testAt .running [] [dgetf2.flag] ((x.env.pushIdx m).pushIdx j)
      (x.active s) = some true := by
  rw [Interp.testAt_eq (d := []) (a := [(12, 0)]) rfl rfl]
  have h : (x.active s).store.get 12 0 = some (.logical true) := by lu_cell
  simp only [scalarInterp, interpretation, h, Bind.bind, Option.bind_some, Option.pure_def]

/-- Resolve the closed Ops operands before inserting caller-dependent addresses. -/
local macro "lu_addresses" : tactic => `(tactic|
  (conv => lhs; arg 2; cbv
   rfl))

/-- Reduce fixed source expression metadata before interpreting scalar words. -/
local macro "lu_guard" : tactic => `(tactic|
  (simp only [scalarInterp, interpretation, readAt, withFunctions, resolveActual,
     readExpr, List.map_cons, List.map_nil]
   repeat' (conv => pattern List.eraseDups _; cbv)
   repeat' (conv => pattern Interface.find? _ _; cbv)
   repeat' (conv => pattern List.lookup _ _; cbv)
   simp only [actualFunction, List.mapM_cons, List.mapM_nil, Option.pure_def, Bind.bind,
     Option.bind_some]))

/-- The row-count test reads the current one-based J and the physical M argument. -/
theorem active_below (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) : Reads (scalarInterp fn ext) x Source.below s (decide (0 < m)) := by
  unfold Reads Source.below
  rw [Interp.testAt_eq (d := []) (a := [(10, 0), (0, 0)]) rfl
    (by lu_addresses)]
  lu_guard
  have hj : (x.active s).store.get 10 0 = some (.int 1) := by lu_cell
  have hm : (x.active s).store.get 0 0 = some (.int (m + 1)) := by lu_cell
  simp [hj, hm, applyOperator]

/-- The empty trailing-panel test reads M, N and J from the caller and scratch. -/
theorem active_trailing (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) :
    Reads (scalarInterp fn ext) x Source.trailing s (decide (0 < m ∧ 0 < n)) := by
  unfold Reads Source.trailing
  rw [Interp.testAt_eq (d := []) (a := [(10, 0), (0, 0), (1, 0)]) rfl
    (by lu_addresses)]
  lu_guard
  have hj : (x.active s).store.get 10 0 = some (.int 1) := by lu_cell
  have hm : (x.active s).store.get 0 0 = some (.int (m + 1)) := by lu_cell
  have hn : (x.active s).store.get 1 0 = some (.int (n + 1)) := by lu_cell
  simp [hj, hm, hn, applyOperator]

/-- The equality-to-zero test reads the current INFO cell. -/
theorem active_unreported (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) :
    Reads (scalarInterp fn ext) x Source.unreported s (decide (s.info = 0)) := by
  unfold Reads Source.unreported
  rw [Interp.testAt_eq (d := []) (a := [(5, 0)]) rfl
    (by lu_addresses)]
  lu_guard
  have h : (x.active s).store.get 5 0 = some (.int s.info) := by lu_cell
  by_cases he : s.info = 0 <;> simp [h, applyOperator, checkedInteger, he]

/-- JP differs from J precisely when the selected pivot is below the first row. -/
theorem active_moved (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (p : Fin (m + 1)) (hp : s.jp = some p) :
    Reads (scalarInterp fn ext) x Source.moved s (decide (p ≠ 0)) := by
  unfold Reads Source.moved
  rw [Interp.testAt_eq (d := []) (a := [(11, 0), (10, 0)]) rfl
    (by lu_addresses)]
  lu_guard
  have hj : (x.active s).store.get 10 0 = some (.int 1) := by lu_cell
  have h : (x.active s).store.get 11 0 = some (.int (p.val + 1)) := by
    unfold Input.active
    rw [Layout.image_get]
    change s.jp.map _ = _
    rw [hp]; rfl
  by_cases h0 : p = 0
  · subst p; simp [h, hj, applyOperator]
  · have hp0 : (p.val : Int) + 1 ≠ 1 := by
      have : p.val ≠ 0 := fun hp => h0 (Fin.ext hp)
      omega
    simp [hj, h, applyOperator, h0, hp0]

/-- The small-pivot scalar loop reads the upper bound M−1 once, within the
signed integer range supplied by the physical input. -/
theorem active_count (x : Input m n) (fn : FunctionBindings) (ext : Externals) :
    ∃ args, Operand.evalList x.env (dgetf2.inputs [Source.divisions]) = some args ∧
      ∀ s, (scalarInterp fn ext).index (.count Source.divisions) args (x.active s) = some m := by
  refine ⟨[(0, 0), (10, 0)], by lu_addresses, ?_⟩
  intro s
  let addr : String → Option Address := fun k => List.lookup k [("M", (0, 0)), ("J", (10, 0))]
  let rd := resolveActual dgetf2.toInterface fn addr (x.active s)
  have hm : (x.active s).store.get 0 0 = some (.int (m + 1)) := by lu_cell
  have hj : (x.active s).store.get 10 0 = some (.int 1) := by lu_cell
  have fetch (name : String) (a : Address) (v : Value)
      (ha : addr name = some a) (hv : (x.active s).store.get a.1 a.2 = some v) :
      rd (.var name) = ⟨some v, some a⟩ := by simp [rd, resolveActual, readExpr, ha, hv]
  have hM := fetch "M" (0, 0) _ rfl hm
  have hJ := fetch "J" (10, 0) _ rfl hj
  have hchecked : checkedInteger m = some (.int m) := by
    have h1 := x.stride_ok
    have h2 : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
    unfold checkedInteger
    rw [if_pos (by constructor <;> omega)]
  have hv : (rd Source.divisions).value = some (.int m) := by
    change (resolveActual _ _ _ _ (.app "-" [.var "M", .var "J"])).value = _
    rw [resolveActual]
    have hsub : dgetf2.find? "-" = none := rfl
    simp only [List.map_cons, List.map_nil, hsub]
    change actualFunction fn (x.active s) "-" [rd (.var "M"), rd (.var "J")] = _
    rw [hM, hJ]
    change checkedInteger ((m : Int) + 1 - 1) = some (.int m)
    simpa only [add_sub_cancel_right] using hchecked
  have hnames : ([Source.divisions].flatMap (Expr.refs dgetf2.toInterface)).eraseDups =
      ["M", "J"] := by cbv
  simp only [scalarInterp, interpretation, readAt, withFunctions, hnames]
  change (rd Source.divisions).value.bind _ = _
  rw [hv]
  rfl

private theorem write_one {s vout : Mem Value} {a : Address} {v : Value}
    (h : a.2 + 1 ≤ s.store.len a.1) (hu : s.upd a v = vout) :
    s.write a [v] = some vout := by
  rw [Mem.write_eq_some h, Mem.updBlock_singleton, hu]

private theorem image_i (l : Layout) (s : State m n) (i : Nat) :
    (l.image s).upd (9, 0) (.int i) = l.image {s with i := some i} := by
  apply Layout.image_upd_of_word
  intro b k old
  by_cases hb : b = 9
  · subst b; by_cases hk : k = 0 <;> simp [Layout.word, hk]
  · rw [if_neg (fun h => hb h.1)]
    unfold Layout.word
    split <;> first | contradiction | rfl

private theorem image_info (l : Layout) (s : State m n) (i : Int) :
    (l.image s).upd (5, l.offInfo) (.int i) = l.image {s with info := i} := by
  apply Layout.image_upd_of_word
  intro b k old
  by_cases hb : b = 5
  · subst b; by_cases hk : k = l.offInfo <;> simp [Layout.word, hk]
  · rw [if_neg (fun h => hb h.1)]
    unfold Layout.word
    split <;> first | contradiction | rfl

/-- The outer DO setter changes only the allocated J cell, setting it to one. -/
theorem active_enter (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (τ : Tape Value) :
    eval (scalarInterp fn ext) τ (setIndex "J" dgetf2.depth) x.env (x.layout.image s) =
      some (x.active s) := by
  apply eval_call_of (dims := [1]) (a := []) (b := [(10, 0)]) rfl rfl rfl
  · simp [Mem.Live, Layout.image, Input.layout]
  · exact (x.active_shape s).trans (x.layout.image_shape s).symm
  · change (x.layout.image s).write (10, 0) [.int 1] = _
    apply write_one
    · simp [Layout.image, Input.layout, Store.len]
    · apply Layout.image_upd_of_word
      intro b k old
      by_cases hb : b = 10
      · subst b; by_cases hk : k = 0 <;> simp [Layout.word, hk]
      · rw [if_neg (fun h => hb h.1)]
        unfold Layout.word
        split <;> first | contradiction | rfl

/-- The inner loop setter changes only I, including the final one-past control value. -/
theorem active_index (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (τ : Tape Value) (t : Nat) (ht : t ≤ m) :
    eval (scalarInterp fn ext) τ (setIndex "I" bodyDepth) ((x.env.pushIdx m).pushIdx t)
      (x.active s) = some (x.active {s with i := some (t + 1)}) := by
  apply eval_call_of (dims := [t + 1]) (a := []) (b := [(9, 0)]) rfl rfl rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]
  · rw [x.active_shape, x.active_shape]
  · have hcheck : checkedInteger ((t + 1 : Nat) : Int) = some (.int (t + 1)) := by
      unfold checkedInteger
      have h1 := x.stride_ok
      have h2 : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
      rw [if_pos (by constructor <;> omega)]
      rfl
    simp only [scalarInterp, interpretation, hcheck]
    change (x.active s).write (9, 0) [.int (t + 1)] = _
    apply write_one
    · simp [Input.active, Layout.image, Input.layout, Store.len]
    · exact image_i x.layout _ (t + 1)

/-- The first zero-pivot report copies J into INFO, preserving every other word. -/
theorem active_report (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (τ : Tape Value) :
    Runs (scalarInterp fn ext) τ x Source.report s {s with info := 1} := by
  unfold Runs Source.report
  apply eval_call_of (dims := []) (a := [(10, 0)]) (b := [(5, 0)]) rfl (by lu_addresses) rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]
  · rw [x.active_shape, x.active_shape]
  · lu_guard
    have hj : (x.active s).store.get 10 0 = some (.int 1) := by lu_cell
    rw [hj, Option.bind_some]
    apply write_one
    · simp [Input.active, Layout.image, Input.layout, Store.len]
    · exact image_info x.layout _ 1

end NLAlib.Fortran.Lu
