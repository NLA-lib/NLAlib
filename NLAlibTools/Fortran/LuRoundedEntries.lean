/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedScalar
public import NLAlibTools.Fortran.LuRoundedStorage

/-!
# Rounded LU accesses to caller arrays

Index arithmetic is evaluated from one-based scalar locals in the generated instruction.
Each matrix result is read at the caller's base and stride. A division writes just one
word and uses the selected rounded operation.

## Main results

* `matrix_actual` obtains an entry value and its sequence-associated address.
* `save_runs` records an absolute pivot in the caller log.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat} (x : Call m n) (op : RoundedOps) (f : FunctionBindings)
    (ext : Externals) (τ : Tape Value)

local notation "I" => roundedInterp op f ext

/-- Compute a zero-based physical address from two valid one-based array subscripts. -/
theorem matrix_address (s : Frame m n) (addr : String → Option Address) (i : Fin m) (j : Fin n)
    (hld : addr "LDA" = some (3, 0)) :
    elementAddress dgetf2.toInterface "A" addr (2, x.offA)
      [.int (i.val + 1 : Nat), .int (j.val + 1 : Nat)] (x.mem s) =
      some (2, x.offA + (j.val * x.lda + i.val)) := by
  have hd : dgetf2.find? "A" = some ⟨"A", .double, ["LDA", "*"], none, .inout⟩ := rfl
  have hl : (x.mem s).store.get 3 0 = some (.int x.lda) := rfl
  have hstride := x.hld
  have hi : (i.val : Int) + 1 ≤ x.lda := by omega
  have he : (j.val : Int) * x.lda + (i.val + 1) =
      ((j.val * x.lda + i.val + 1 : Nat) : Int) := by push_cast; ring
  suffices hh : ((j.val : Int) * x.lda + (i.val + 1)).toNat - 1 =
      j.val * x.lda + i.val by simpa [elementAddress, hd, hld, hl, hi] using hh
  rw [he, Int.toNat_natCast, Nat.add_sub_cancel]

/-- The source subscript A(row,column) retains both value and address of the physical entry. -/
theorem matrix_actual (s : Frame m n) (addr : String → Option Address) (i : Fin m) (j : Fin n)
    (row col : Expr) (ha : addr "A" = some (2, x.offA)) (hld : addr "LDA" = some (3, 0))
    (hr : (actual f addr (x.mem s) row).value = some (.int (i.val + 1 : Nat)))
    (hc : (actual f addr (x.mem s) col).value = some (.int (j.val + 1 : Nat))) :
    actual f addr (x.mem s) (Source.a row col) =
      ⟨some (.real (s.a i j)), some (2, x.offA + (j.val * x.lda + i.val))⟩ := by
  have hd : dgetf2.find? "A" = some ⟨"A", .double, ["LDA", "*"], none, .inout⟩ := rfl
  rw [actual, resolveActual]
  simp only [List.map_cons, List.map_nil, hd, ha, List.mapM_cons, List.mapM_nil,
    Option.pure_def, Bind.bind, Option.bind_some]
  simp only [actual] at hr hc
  simp only [hr, hc, Option.bind_some]
  rw [matrix_address x s addr i j hld]
  simp only [Option.bind_some, x.read_entry]

/-- Comparing the selected cell with zero in an arbitrary active column. -/
theorem nonzero_reads (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Reads I x k Source.nonzero s (decide (s.a p (stageCol k) ≠ 0)) := by
  let names := ["A", "LDA", "JP", "J", "ZERO"]
  let ins := [(2, x.offA), (3, 0), (11, 0), (10, 0), (7, 0)]
  let addr := addresses names ins
  apply reads_of x op f ext k s _ _ names ins (by rounded_addresses) (by cbv) (by cbv)
  have hpWord := var_actual f addr _ "JP" (11, 0) _ rfl (x.jp_word _ hp)
  have hjWord := var_actual f addr _ "J" (10, 0) _ rfl (x.j_word _ hj)
  have hm := matrix_actual x f s addr p (stageCol k) Source.p Source.j rfl rfl
    (congrArg Actual.value hpWord) (congrArg Actual.value hjWord)
  have hz := var_actual f addr (x.mem s) "ZERO" (7, 0) (.real 0) rfl rfl
  unfold Source.nonzero
  rw [binary_actual _ addr _ ".NE." rfl _ _ _ _ hm hz]
  by_cases h : s.a p (stageCol k) = 0 <;> simp [actualFunction, applyOperator, h]

/-- The safe-minimum branch reads the stored pivot and exact machine parameter. -/
theorem safe_reads (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Reads I x k Source.safe s (decide (x.sf ≤ |s.a (stageRow k) (stageCol k)|)) := by
  let names := ["A", "LDA", "J", "SFMIN"]
  let ins := [(2, x.offA), (3, 0), (10, 0), (8, 0)]
  let addr := addresses names ins
  apply reads_of x op f ext k s _ _ names ins (by rounded_addresses) (by cbv) (by cbv)
  have hJ := var_actual f addr _ "J" (10, 0) _ rfl (x.j_word _ hj)
  have hm := matrix_actual x f s addr (stageRow k) (stageCol k) Source.j Source.j rfl rfl
    (congrArg Actual.value hJ) (congrArg Actual.value hJ)
  have hS := var_actual f addr (x.mem s) "SFMIN" (8, 0) (.real x.sf) rfl rfl
  have ha : actual f addr (x.mem s) (.app "ABS" [Source.jj]) =
      ⟨some (.real |s.a (stageRow k) (stageCol k)|), none⟩ := by
    rw [actual, resolveActual]
    have hd : dgetf2.find? "ABS" = none := rfl
    simp only [List.map_cons, List.map_nil, hd]
    change (⟨actualFunction _ _ _ [actual _ _ _ _], none⟩ : Actual) = _
    rw [hm]
    by_cases h : s.a (stageRow k) (stageCol k) < 0
    · simp [actualFunction, applyOperator, abs_of_neg h, h]
    · simp [actualFunction, applyOperator, abs_of_nonneg (le_of_not_gt h), h]
  unfold Source.safe
  rw [binary_actual _ addr _ ".GE." rfl _ _ _ _ ha hS]
  simp [actualFunction, applyOperator]

/-- Write one absolute pivot into the signed vector, preserving all other cells. -/
theorem save_runs (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Runs I τ x k Source.save s (recordPivot s k p) := by
  let addr := addresses ["IPIV", "J", "JP"] [(4, x.offP), (10, 0), (11, 0)]
  have hJ := var_actual f addr _ "J" (10, 0) _ rfl (x.j_word _ hj)
  have hP := var_actual f addr _ "JP" (11, 0) _ rfl (x.jp_word _ hp)
  have hd : dgetf2.find? "IPIV" = some ⟨"IPIV", .integer, ["*"], none, .inout⟩ := rfl
  have he : elementAddress dgetf2.toInterface "IPIV" addr (4, x.offP)
      [.int (k.val + 1 : Nat)] (x.mem s) = some (4, x.offP + k.val) := by
    simp [elementAddress, hd]
  unfold Runs Source.save
  apply eval_call_of (dims := []) (a := [(4, x.offP), (10, 0), (11, 0)]) (b := [(4, x.offP)])
    rfl (by rounded_addresses) rfl
  · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · exact x.same_shape _ _
  · have hnames : ([Expr.app "IPIV" [Source.j], Source.p].flatMap
        (Expr.refs dgetf2.toInterface)).eraseDups = ["IPIV", "J", "JP"] := by cbv
    simp only [roundedInterp, interpretation, hnames]
    let rd := roundedActual op dgetf2.toInterface f addr (x.mem s)
    change (do
      let ks ← [Source.j].mapM fun e => (rd e).value
      let a ← elementAddress dgetf2.toInterface "IPIV" addr (4, x.offP) ks (x.mem s)
      let v ← (rd Source.p).value
      (x.mem s).write a [v]) = _
    have hj' : (rd Source.j).value = some (.int (k.val + 1 : Nat)) := by
      dsimp only [rd]; rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
      exact congrArg Actual.value hJ
    have hp' : (rd Source.p).value = some (.int (p.val + 1 : Nat)) := by
      dsimp only [rd]; rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
      exact congrArg Actual.value hP
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Bind.bind, hj', hp',
      Option.bind_some, he]
    exact x.write_pivot s k p

end NLAlib.Fortran.Lu.RoundedRun
