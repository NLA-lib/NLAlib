/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedEntries

/-!
# Rounded scalar division at every physical DGETF2 stage

The small-pivot path advances the generated I counter, adds J and I with the selected
integer range checks, reads the pivot and destination, and writes only the resulting quotient.

## Main results

* `divide_runs` verifies the direct-division instruction on its actual array operands.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops LuRuntime

variable {m n : Nat} (x : Call m n)

private abbrev innerRow := Source.add Source.j (Source.v "I")
private abbrev quotient := Expr.app "/" [Source.a innerRow Source.j, Source.jj]
private def innerAddr (x : Call m n) :=
  addresses ["A", "LDA", "J", "I"] [(2, x.offA), (3, 0), (10, 0), (9, 0)]

private theorem row_actual (f : FunctionBindings) (s : Frame m n) (k : Fin (min m n))
    (t : Nat) (ht : t < rowsBelow m k.val) (hj : s.j = some (k.val + 1))
    (hi : s.i = some (t + 1)) :
    actual f (innerAddr x) (x.mem s) innerRow = ⟨some (.int (k.val + t + 1 + 1 : Nat)), none⟩ := by
  have hJ := var_actual f (innerAddr x) (x.mem s) "J" (10, 0) _ rfl (x.j_word s hj)
  have hword : (x.mem s).store.get 9 0 = some (.int (t + 1 : Nat)) := by
    simp [Call.mem, Call.scope, Call.caller, Store.get, hi]
  have hI := var_actual f (innerAddr x) (x.mem s) "I" (9, 0) _ rfl hword
  rw [binary_actual f _ _ "+" rfl _ _ _ _ hJ hI]
  have hfit := x.hint
  rw [plus_nat f _ (k.val + 1) (t + 1) (k.val + t + 1 + 1) _ _
    (by omega) (by unfold rowsBelow at ht; omega)]

private def nextRow (k : Fin (min m n)) (t : Nat) (ht : t < rowsBelow m k.val) : Fin m :=
  ⟨k.val + t + 1, by unfold rowsBelow at ht; omega⟩

/-- The rounded scalar quotient writes precisely the target in the current physical column. -/
theorem divide_runs (op : RoundedOps) (f : FunctionBindings) (ext : Externals)
    (τ : Tape Value) (k : Fin (min m n)) (t : Nat) (ht : t < rowsBelow m k.val)
    (s : Frame m n) (hj : s.j = some (k.val + 1)) (hi : s.i = some (t + 1))
    (hn : s.a (stageRow k) (stageCol k) ≠ 0) :
    eval (roundedInterp op f ext) τ (Source.divide.lower dgetf2.toInterface (bodyDepth + 2))
      (x.inner k.val t) (x.mem s) = some (x.mem {s with a := divideEntry op s.a k t}) := by
  let r := nextRow k t ht
  let addr := innerAddr x
  let rd := roundedActual op dgetf2.toInterface f addr (x.mem s)
  have hJ := var_actual f addr _ "J" (10, 0) _ rfl (x.j_word _ hj)
  have hr := row_actual x f s k t ht hj hi
  have hrword := matrix_actual x f s addr r (stageCol k) innerRow Source.j rfl rfl
    (congrArg Actual.value hr) (congrArg Actual.value hJ)
  have hpword := matrix_actual x f s addr (stageRow k) (stageCol k) Source.j Source.j rfl rfl
    (congrArg Actual.value hJ) (congrArg Actual.value hJ)
  have hrd : (rd innerRow).value = some (.int (r.val + 1 : Nat)) := by
    dsimp only [rd]; rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
    exact congrArg Actual.value hr
  have hJd : (rd Source.j).value = some (.int (k.val + 1 : Nat)) := by
    dsimp only [rd]; rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
    exact congrArg Actual.value hJ
  have hdiv : (rd quotient).value =
      some (.real (op.divide (s.a r (stageCol k)) (s.a (stageRow k) (stageCol k)))) := by
    change (roundedActual _ _ _ _ _ _).value = _
    refine congrArg Actual.value (rounded_quotient op dgetf2.toInterface f addr (x.mem s)
      (Source.a innerRow Source.j) Source.jj (s.a r (stageCol k))
      (s.a (stageRow k) (stageCol k)) ?_ ?_ hn)
    · rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
      exact congrArg Actual.value hrword
    · rw [roundedActual_of_no_divide _ _ _ _ _ _ (by cbv)]
      exact congrArg Actual.value hpword
  have hw := x.write_divide s op k t r rfl
  have ha := matrix_address x s addr r (stageCol k) rfl
  have hnames : ([Source.a innerRow Source.j, quotient].flatMap
      (Expr.refs dgetf2.toInterface)).eraseDups = ["A", "LDA", "J", "I"] := by cbv
  apply eval_call_of (dims := []) (a := [(2, x.offA), (3, 0), (10, 0), (9, 0)]) (b := [(2, x.offA)])
    rfl (by rounded_addresses) rfl
  · simp [Mem.Live, Call.mem, Call.scope, Call.caller]
  · exact x.same_shape _ _
  · simp only [roundedInterp, interpretation, hnames]
    change (do
      let ks ← [innerRow, Source.j].mapM fun e => (rd e).value
      let a ← elementAddress dgetf2.toInterface "A" addr (2, x.offA) ks (x.mem s)
      let v ← (rd quotient).value
      (x.mem s).write a [v]) = _
    simp only [List.mapM_cons, List.mapM_nil, hrd, hJd, hdiv, Option.pure_def,
      Bind.bind, Option.bind_some]
    dsimp only [stageCol] at ha
    rw [ha, Option.bind_some]
    exact hw

end NLAlib.Fortran.Lu.RoundedRun
