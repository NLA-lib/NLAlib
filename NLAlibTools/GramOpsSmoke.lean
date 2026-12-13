/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Eigensolvers.Sign.Alg
import NLAlib.Ops.Catalog.Dense
import NLAlib.Ops.WeightedCost
import NLAlib.Ops.Blas.Gram
import NLAlib.Ops.Tools.Machines

/-!
# Executable Hermitian Gram regressions

Exercise the packed row convention, empty inner dimension, overlapping output and a
noncommutative perturbation allowed by a relative scalar multiplication contract.
-/

set_option linter.hashCommand false

open NLAlib.Ops NLAlib.Ops.Tools

namespace NLAlibTools.GramOpsSmoke

private def check (M : Machine Float) (n p : ℕ) (input expected : List Float)
    (overlap square : Bool := false) : Bool := Id.run do
  let out := if overlap then 0 else 1
  let source := vals (17 :: input) ++ blank (expected.length - input.length) ++ vals [19]
  let dest := vals [23] ++ blank expected.length ++ vals [29]
  let initial : Mem Float := ⟨[source, dest], 7⟩
  let routine := if square then PairMatrix.hermitianSquare else PairMatrix.rowGram
  let dims := if square then [n] else [n, p]
  let some final := eval (withQueries M.fn) (fun _ _ => 0)
    (routine : Routine ScalarOp Qry).body
    (Env.frame dims [(0, 1), (out, 1)]) initial | return false
  return final.store.readBlock out 1 expected.length == some expected &&
    final.pos == 7 && final.store.length == 2 && final.store.get 0 0 == some 17 &&
    final.store.get 0 (source.length - 1) == some 19 &&
    final.store.get 1 (dest.length - 1) == some 29 &&
    (overlap || final.store[0]? == some source)

private def asymmetric : Machine Float := { floatMachine with
  mul := fun x y => if x == 1 && y == 2 then 2.25 else x*y }

#guard check floatMachine 0 3 [] []
#guard check floatMachine 2 0 [] [0,0,0,0,0,0,0,0]
#guard check floatMachine 2 1 [1,2,3,4] [5,0,11,-2,11,2,25,0] true
#guard check floatMachine 2 3 [1,0,0,1,2,0,0,2,3,0,0,3] [14,0,0,14,0,-14,14,0]
#guard check asymmetric 2 1 [1,0,2,0] [1,0,2.25,0,2.25,0,4,0]

#guard check floatMachine 0 0 [] [] true true
#guard check floatMachine 2 2 [1,0,0,-1,0,1,1,0] [2,0,0,-2,0,2,2,0] true true
#guard check asymmetric 2 2 [1,0,2,0,2,0,0,0] [5,0,2.25,0,2.25,0,4,0] false true

/-- Count one kernel at its exact dimension tuple in a stopping test or iteration. -/
private def kernelCalls (stage : Stmt DenseOp (CmpTst ⊕ IdxTst)) (op : MatrixOp)
    (dims idx : List ℕ) : ℕ :=
  let price : DenseOp → List ℕ → ℕ := fun o d => if o = .matrix op ∧ d = dims then 1 else 0
  stmtWeightedCost price (fun _ _ => 0) stage idx

private def testStage := NLAlib.Sign.test (Tst := CmpTst ⊕ IdxTst) (Op := DenseOp)
  NLAlib.Sign.cachedSquare
private def roundStage := NLAlib.Sign.round (Tst := CmpTst ⊕ IdxTst) (Op := DenseOp)
  NLAlib.Sign.cachedSquare (Has.inj MatrixOp.mul)

#guard kernelCalls testStage .hermitianSquare [3] [3,0,0,0,0,0,0,0] == 1
#guard kernelCalls testStage .mul [3,3,3] [3,0,0,0,0,0,0,0] == 0
#guard kernelCalls roundStage .hermitianSquare [3] [3,0,0,0,0,0,0,0,0] == 1
#guard kernelCalls roundStage .mul [3,3,3] [3,0,0,0,0,0,0,0,0] == 1

end NLAlibTools.GramOpsSmoke
