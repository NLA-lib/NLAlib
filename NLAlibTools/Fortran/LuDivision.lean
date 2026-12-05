/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuScalar

/-!
# First-column tests and direct division in the imported LU kernel

The generated instructions read and write exact rational entries in LAPACK’s first
column, using actual array offsets and leading dimensions.
-/

-- The three matrix-expression reductions share their physical read lemmas. Check them in order.
set_option Elab.async false

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

variable {m n : Nat}

/-- Reduce a scalar fetch without normalizing the other buffers in the physical image. -/
local macro "lu_cell" : tactic => `(tactic|
  (unfold Input.active
   rw [Layout.image_get]
   rfl))

/-- Resolve the closed Ops operands before inserting caller-dependent addresses. -/
local macro "lu_addresses" : tactic => `(tactic|
  (conv => lhs; arg 2; cbv
   rfl))

private theorem scalar_actual (fn : FunctionBindings) (addr : String → Option Address)
    (memory : Mem Value) (name : String) (a : Address) (v : Value)
    (ha : addr name = some a) (hget : memory.store.get a.1 a.2 = some v) :
    resolveActual dgetf2.toInterface fn addr memory (.var name) = ⟨some v, some a⟩ := by
  simp [resolveActual, readExpr, ha, hget]

/-- The element at one-based coordinates (r + 1, 1) lies at offset offA + r in the
caller’s first column, with the stride read from the actual LDA scalar. -/
private theorem first_address (x : Input m n) (s : State m n)
    (addr : String → Option Address) (r : Fin (m + 1))
    (hl : addr "LDA" = some (3, 0)) :
    elementAddress dgetf2.toInterface "A" addr (2, x.offA) [.int (r.val + 1), .int 1]
      (x.active s) = some (2, x.offA + r.val) := by
  have hd : (x.active s).store.get 3 0 = some (.int x.lda) := by lu_cell
  have hdecl : dgetf2.find? "A" = some ⟨"A", .double, ["LDA", "*"], none, .inout⟩ := rfl
  have hbound : (r.val : Int) + 1 ≤ x.lda := by have := x.stride_ok; omega
  simp [elementAddress, hdecl, hl, hd, hbound]

/-- Physical lookup of a rational value and sequence-associated address for a first-column
actual. The scalar argument row may itself be a nontrivial index expression. -/
private theorem first_actual (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (addr : String → Option Address) (r : Fin (m + 1)) (row : Expr)
    (ha : addr "A" = some (2, x.offA)) (hl : addr "LDA" = some (3, 0))
    (hr : (resolveActual dgetf2.toInterface fn addr (x.active s) row).value =
      some (.int (r.val + 1))) (hj : addr "J" = some (10, 0)) :
    resolveActual dgetf2.toInterface fn addr (x.active s) (Source.a row Source.j) =
      ⟨some (.real (s.a r 0)), some (2, x.offA + r.val)⟩ := by
  have hd : dgetf2.find? "A" = some ⟨"A", .double, ["LDA", "*"], none, .inout⟩ := rfl
  have hJ : (x.active s).store.get 10 0 = some (.int 1) := by lu_cell
  have hm : (x.active s).store.get 2 (x.offA + r.val) = some (.real (s.a r 0)) := by
    simpa using x.active_get_matrix s r 0
  simp [Source.a, Source.ap, Source.j, Source.v, resolveActual, readExpr, hd, ha, hj, hJ,
    hr, first_address x s addr r hl, hm]

/-- A nonzero first-column test reads the selected physical row. -/
theorem active_nonzero (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (p : Fin (m + 1)) (hp : s.jp = some p) :
    Reads (scalarInterp fn ext) x Source.nonzero s (decide (s.a p 0 ≠ 0)) := by
  let addr : String → Option Address := fun k => List.lookup k
    [("A", (2, x.offA)), ("LDA", (3, 0)), ("JP", (11, 0)), ("J", (10, 0)), ("ZERO", (7, 0))]
  have hpv : (x.active s).store.get 11 0 = some (.int (p.val + 1)) := by
    unfold Input.active
    rw [Layout.image_get]
    change s.jp.map _ = _
    rw [hp]; rfl
  have hpAct := scalar_actual fn addr (x.active s) "JP" (11, 0) _ rfl hpv
  have hword := first_actual x s fn addr p Source.p rfl rfl (congrArg Actual.value hpAct) rfl
  have hz := scalar_actual fn addr (x.active s) "ZERO" (7, 0) (.real 0) rfl (by lu_cell)
  have hval : (resolveActual dgetf2.toInterface fn addr (x.active s) Source.nonzero).value =
      some (.logical (decide (s.a p 0 ≠ 0))) := by
    unfold Source.nonzero
    rw [resolveActual]
    simp only [List.map_cons, List.map_nil, hword, hz]
    have hd : dgetf2.find? ".NE." = none := by rfl
    by_cases he : s.a p 0 = 0 <;> simp [hd, actualFunction, applyOperator, he]
  unfold Reads
  rw [Interp.testAt_eq (d := []) (a := [(2, x.offA), (3, 0), (11, 0), (10, 0), (7, 0)]) rfl
    (by lu_addresses)]
  have hnames : ([Source.nonzero].flatMap (Expr.refs dgetf2.toInterface)).eraseDups =
      ["A", "LDA", "JP", "J", "ZERO"] := by cbv
  simp only [scalarInterp, interpretation, readAt, withFunctions, hnames]
  change ((resolveActual dgetf2.toInterface fn addr (x.active s) Source.nonzero).value.bind _) = _
  rw [hval]
  rfl

/-- Safe-minimum comparison reads the post-swap first entry and the positive SFMIN
established on loop entry. Magnitude uses the exact rational scalar interpretation. -/
theorem active_safe (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) : Reads (scalarInterp fn ext) x Source.safe s
      (decide (x.sfmin ≤ |s.a 0 0|)) := by
  let addr : String → Option Address := fun k => List.lookup k
    [("A", (2, x.offA)), ("LDA", (3, 0)), ("J", (10, 0)), ("SFMIN", (8, 0))]
  have hj := scalar_actual fn addr (x.active s) "J" (10, 0) (.int 1) rfl (by lu_cell)
  have hword := first_actual x s fn addr 0 Source.j rfl rfl (congrArg Actual.value hj) rfl
  have hs := scalar_actual fn addr (x.active s) "SFMIN" (8, 0) (.real x.sfmin) rfl (by lu_cell)
  have habs : resolveActual dgetf2.toInterface fn addr (x.active s)
      (Expr.app "ABS" [Source.jj]) = ⟨some (.real |s.a 0 0|), none⟩ := by
    rw [resolveActual]
    simp only [List.map_cons, List.map_nil, hword]
    have hd : dgetf2.find? "ABS" = none := rfl
    by_cases he : s.a 0 0 < 0
    · simp [hd, actualFunction, applyOperator, he, abs_of_neg he]
    · simp [hd, actualFunction, applyOperator, he, abs_of_nonneg (le_of_not_gt he)]
  have hval : (resolveActual dgetf2.toInterface fn addr (x.active s) Source.safe).value =
      some (.logical (decide (x.sfmin ≤ |s.a 0 0|))) := by
    unfold Source.safe
    rw [resolveActual]
    simp only [List.map_cons, List.map_nil, habs, hs]
    have hd : dgetf2.find? ".GE." = none := rfl
    simp [hd, actualFunction, applyOperator]
  unfold Reads
  rw [Interp.testAt_eq (d := []) (a := [(2, x.offA), (3, 0), (10, 0), (8, 0)]) rfl
    (by lu_addresses)]
  have hnames : ([Source.safe].flatMap (Expr.refs dgetf2.toInterface)).eraseDups =
      ["A", "LDA", "J", "SFMIN"] := by cbv
  simp only [scalarInterp, interpretation, readAt, withFunctions, hnames]
  change ((resolveActual dgetf2.toInterface fn addr (x.active s) Source.safe).value.bind _) = _
  rw [hval]
  rfl

private def divisionAddr (x : Input m n) (k : String) : Option Address :=
  List.lookup k [("A", (2, x.offA)), ("LDA", (3, 0)), ("J", (10, 0)), ("I", (9, 0))]

private abbrev innerRow := Source.add Source.j (Source.v "I")

private abbrev innerQuotient := Expr.app "/" [Source.a innerRow Source.j, Source.jj]

private theorem inner_index_value (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (r : Fin (m + 1)) (hi : s.i = some r.val) :
    (resolveActual dgetf2.toInterface fn (divisionAddr x) (x.active s) innerRow).value =
      some (.int (r.val + 1)) := by
  have hj := scalar_actual fn (divisionAddr x) (x.active s) "J" (10, 0) (.int 1) rfl (by lu_cell)
  have hScratch : (x.active s).store.get 9 0 = some (.int r.val) := by
    unfold Input.active
    rw [Layout.image_get]
    simp [Input.layout, Layout.word, hi]
  have hiWord := scalar_actual fn (divisionAddr x) (x.active s) "I" (9, 0) _ rfl hScratch
  change (resolveActual _ _ _ _ (.app "+" [Source.j, Source.v "I"])).value = _
  rw [resolveActual]
  have hplus : dgetf2.find? "+" = none := rfl
  simp only [List.map_cons, List.map_nil, hj, hiWord, hplus]
  have hhi : (r.val : Int) + 1 ≤ 2147483647 := by
    have := x.stride_ok
    have hfit : max x.lda (n + 1) ≤ 2147483647 := x.sizes_fit
    omega
  have hlo : (-2147483648 : Int) ≤ r.val + 1 := by omega
  simp [actualFunction, applyOperator, checkedInteger, Int.add_comm 1 (r.val : Int), hhi, hlo]

private theorem inner_quotient_value (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (r : Fin (m + 1)) (hi : s.i = some r.val) (hn : s.a 0 0 ≠ 0) :
    (resolveActual dgetf2.toInterface fn (divisionAddr x) (x.active s) innerQuotient).value =
      some (.real (s.a r 0 / s.a 0 0)) := by
  have hJ := scalar_actual fn (divisionAddr x) (x.active s) "J" (10, 0) (.int 1) rfl (by lu_cell)
  have hr := inner_index_value x s fn r hi
  have hrword := first_actual x s fn (divisionAddr x) r innerRow rfl rfl hr rfl
  have hbase := first_actual x s fn (divisionAddr x) 0 Source.j rfl rfl
    (congrArg Actual.value hJ) rfl
  unfold innerQuotient
  rw [resolveActual]
  have hslash : dgetf2.find? "/" = none := rfl
  simp [hslash, hrword, hbase, actualFunction, applyOperator, hn]

private theorem inner_inputs :
    dgetf2.inputs [.app "A" [innerRow, Source.j], innerQuotient] =
      [⟨2, .var 4⟩, ⟨3, .var 5⟩, ⟨10, .const 0⟩, ⟨9, .const 0⟩] := by cbv

private theorem inner_names :
    ([Source.a innerRow Source.j, innerQuotient].flatMap (Expr.refs dgetf2.toInterface)).eraseDups =
      ["A", "LDA", "J", "I"] := by cbv

-- The kernel reduces nested parsed indices and the physical layout in this instruction.
set_option maxRecDepth 20000 in
/-- The direct-division branch writes precisely row t + 2 of the first column and
preserves all other active entries, padding, scratch and caller memory. -/
theorem active_divide_assignment (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (τ : Tape Value) (t : Nat) (ht : t < m) (hi : s.i = some (t + 1))
    (hn : s.a 0 0 ≠ 0) :
    eval (scalarInterp fn ext) τ (Source.divide.lower dgetf2.toInterface (bodyDepth + 2))
      ((x.env.pushIdx m).pushIdx t) (x.active s) =
      some (x.active {s with a := divideRow s.a (t + 1)}) := by
  let addr := divisionAddr x
  let r : Fin (m + 1) := ⟨t + 1, by omega⟩
  have hJ := scalar_actual fn addr (x.active s) "J" (10, 0) (.int 1) rfl (by lu_cell)
  have hr := inner_index_value x s fn r hi
  have hdiv := inner_quotient_value x s fn r hi hn
  have hwrite : (x.active s).write (2, x.offA + r.val) [.real (s.a r 0 / s.a 0 0)] =
      some (x.active {s with a := divideRow s.a (t + 1)}) := by
    rw [Mem.write_eq_some, Mem.updBlock_singleton, x.active_divide]
    simp [Input.active, Layout.image, Input.layout, Store.len]
    have := x.a_fits
    dsimp [r]; omega
  apply eval_call_of (dims := []) (a := [(2, x.offA), (3, 0), (10, 0), (9, 0)])
    (b := [(2, x.offA)])
    rfl (by rw [inner_inputs]; rfl) rfl
  · simp [Mem.Live, Input.active, Layout.image, Input.layout]
  · rw [x.active_shape, x.active_shape]
  · simp only [scalarInterp, interpretation]
    rw [inner_names]
    change (do
      let ks ← [innerRow, Source.j].mapM (withFunctions dgetf2.toInterface fn addr (x.active s))
      let a ← elementAddress dgetf2.toInterface "A" addr (2, x.offA) ks (x.active s)
      let v ← withFunctions dgetf2.toInterface fn addr (x.active s) innerQuotient
      (x.active s).write a [v]) = _
    dsimp only [addr] at hJ ⊢
    simp [withFunctions, hr, hJ, hdiv, first_address x s (divisionAddr x) r rfl, hwrite]

end NLAlib.Fortran.Lu
