/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Matrix.Factorizations.LU.PivotIndices
import NLAlib.Ops.Tools.Machines
/-!
# Actual one-based pivot-index export regressions

The finite Float runs check one-based values, the last legal index, independent row/column
history examples, and bounded histories without the GETRF activity restriction. Offset and
sentinel checks retain the source, shape and tape position. Every scalar primitive is rejected
by the interpreter, so the actual exporter must use only index queries and index literals.
Empty execution also checks invalid aliased handles. These tests assert no universal IEEE
arithmetic or native Fortran INTEGER representation model.
-/

set_option linter.hashCommand false
open NLAlib.Ops NLAlib.Ops.Tools

namespace NLAlibTools.PivotIndicesOpsSmoke
private def indexOnly : Interp (ScalarOp ⊕ IndexOp) Qry Float :=
  withQueries fun op => match op with
    | .inl o => {floatMachine.fn o with fn := fun _ _ _ => none}
    | .inr o => floatMachine.indexOperation o
private def check (rows : ℕ) (hs expected : List Float) : Bool := Id.run do
  let n := hs.length
  let source := vals ([11, 13] ++ hs ++ [17])
  let initial : Mem Float := ⟨[source, vals [19] ++ blank n ++ vals [23]], 29⟩
  let some final := eval indexOnly (fun _ _ => 0)
    (NLAlib.LU.exportPivotIndices (Op := ScalarOp ⊕ IndexOp) (Tst := Qry)).body
    (Env.frame [n, rows] [(0, 2), (1, 1)]) initial | return false
  return final.store.readBlock 1 1 n == some expected && final.store[0]? == some source &&
    final.store.get 1 0 == some 19 && final.store.get 1 (n + 1) == some 23 &&
    final.store.shape == initial.store.shape && final.pos == 29
private def emptyInvalid (rows : ℕ) : Bool :=
  let initial : Mem Float := ⟨[], 29⟩
  match eval indexOnly (fun _ _ => 0)
      (NLAlib.LU.exportPivotIndices (Op := ScalarOp ⊕ IndexOp) (Tst := Qry)).body
      (Env.frame [0, rows] [(11, 4), (11, 4)]) initial with
  | some final => final.store.isEmpty && final.pos == 29
  | none => false
#guard check 0 [] []
#guard emptyInvalid 0
#guard check 1 [0] [1]
#guard check 3 [2, 2, 2] [3, 3, 3]
#guard check 3 [2, 1, 2] [3, 2, 3]
#guard check 3 [0, 0, 0] [1, 1, 1]
#guard check 5 [4, 3] [5, 4]
#guard check 2 [1, 0, 1, 1] [2, 1, 2, 2]
#guard check 1000000 [] []
#guard emptyInvalid 1000000

end NLAlibTools.PivotIndicesOpsSmoke
