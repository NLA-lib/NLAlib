/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Matrix.Factorizations.Cholesky.Strided
import NLAlib.Ops.Tools.Machines

/-!
# Strided scalar Cholesky execution regressions

The real programs run on padded/offset windows with uninitialized holes. Expected factors
are specified independently. Every other cell, buffer shape and tape position is checked.
These finite diagnostic executions are not a universal binary64 accuracy theorem.
-/

set_option linter.hashCommand false

open NLAlib.Ops NLAlib.Ops.Tools

namespace NLAlibTools.CholeskyStridedOpsSmoke

private def interpreter : Interp ScalarOp Qry Float := withQueries floatMachine.fn

private def window (n ld off : ℕ) (a expected : List Float) : Bool := Id.run do
  let len := off + n * ld + 3
  let mut cells := (List.range len).map fun k => some (Float.ofNat (1000 + k))
  for j in List.range n do
    for i in List.range ld do
      cells := cells.set (off + j * ld + i)
        (if i < n then some (a.getD (j * n + i) 0) else none)
  let initial : Mem Float := ⟨[cells, vals [73, 79]], 31⟩
  let some final := eval interpreter (fun _ _ => 0)
    (NLAlib.Cholesky.rightLookingStrided (Op := ScalarOp) (Tst := Qry)).body
    (Env.frame [n, ld] [(0, off), (0, off)]) initial | return false
  return final.pos == initial.pos && final.store.shape == initial.store.shape &&
    final.store[1]? == initial.store[1]? && (List.range len).all fun k =>
      let q := k - off
      let logical := off ≤ k && q / ld < n && q % ld < n
      let want := if logical then some (expected.getD ((q / ld) * n + q % ld) 0)
        else cells.getD k none
      final.store.get 0 k == want

-- The exact lower factor of [[4,2],[2,5]] is [[2,0],[1,2]].
#guard window 2 2 0 [4, 2, 2, 5] [2, 1, 0, 2]
#guard window 2 4 1 [4, 2, 2, 5] [2, 1, 0, 2]
#guard window 2 5 3 [4, 2, 2, 5] [2, 1, 0, 2]
#guard window 1 4 2 [9] [3]
#guard window 0 0 0 [] []
#guard window 0 7 4 [] []

end NLAlibTools.CholeskyStridedOpsSmoke
