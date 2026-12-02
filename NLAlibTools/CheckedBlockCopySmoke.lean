/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Ops.Blas.CheckedBlockCopy
import NLAlib.Ops.Tools.Machines

/-!
# Checked full complex matrix copy regressions

The examples exercise strided entries, padding, aliasing, empty matrices and exact limits.
-/

set_option linter.hashCommand false

open NLAlib.Ops NLAlib.Ops.Tools

namespace NLAlibTools.CheckedBlockCopySmoke

-- Two columns of one complex entry, in disjoint windows of the same arena.
private def src : MatLayout := ⟨0, 1, 1, 2, 3⟩
private def dst : MatLayout := ⟨0, 3, 1, 2, 1⟩
private def arena : Mem ℚ :=
  ⟨[[none, some 11, some 12, none, none, none, none, some 21, some 22], [some 97]], 31⟩
private def limits : KernelLimits := ⟨9, 80, 98⟩

private def run (l := limits) (x := src) (y := dst) (m := arena) :=
  copyStridedChecked ratMachine (fun _ _ => 0) .fp64 l x y m

private def fails (fault : KernelFault) : Except KernelFault (Mem ℚ) → Bool
  | .error e => decide (e = fault)
  | .ok _ => false

-- Word eight and byte 79 are valid. Every unvisited word and the tape position are retained.
#guard match run limits src dst arena with
  | .ok m => m.store == [none :: vals [11, 12, 11, 12, 21, 22, 21, 22], vals [97]] && m.pos == 31
  | .error _ => false

#guard fails .index (run { limits with indexValues := 8 })
#guard fails .memory (run { limits with payloadBytes := 79 })
#guard fails .work (run { limits with instructions := 97 })
#guard fails .overlap (run limits src { dst with off := 2 })
#guard fails .overlap (run limits src { dst with ld := 2 })
#guard fails .layout (run limits src { dst with rows := 2 })
#guard fails .buffer (run limits { src with buf := 2 })
#guard fails .buffer (run { limits with indexValues := 32 } src { dst with off := 8 })
#guard fails .execution (run limits src dst { arena with store := [List.replicate 9 none] })

-- Two rows and three columns, different strides, offsets and buffer handles. The final
-- column has exactly enough storage for its entries, with no trailing padding.
private def rectangular : Bool := Id.run do
  let x : MatLayout := ⟨1, 0, 2, 3, 2⟩
  let y : MatLayout := ⟨0, 1, 2, 3, 3⟩
  let srcWords := vals ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℚ)
  let m : Mem ℚ := ⟨[List.replicate 17 (some 99), srcWords], 4⟩
  let .ok out := run ⟨17, 232, 281⟩ x y m | return false
  return out.store == [vals [99, 1, 2, 3, 4, 99, 99, 5, 6, 7, 8, 99, 99, 9, 10, 11, 12],
    srcWords] && out.pos == 4

#guard rectangular

-- Empty views require live handles and valid leading dimensions, and need no addressable cell.
private def emptyRows : MatLayout := ⟨0, 3, 0, 2, 1⟩
private def emptyMem : Mem ℚ := ⟨[[]], 0⟩
#guard (run ⟨4, 0, 8⟩ emptyRows emptyRows emptyMem).isOk
#guard fails .work (run ⟨4, 0, 7⟩ emptyRows emptyRows emptyMem)
#guard fails .layout (run limits { emptyRows with ld := 0 } emptyRows emptyMem)
#guard (run ⟨4, 0, 2⟩ { emptyRows with rows := 1, cols := 0 }
  { emptyRows with rows := 1, cols := 0 } emptyMem).isOk

-- The final result alone fits in each example. A bad intermediate still invalidates the expression.
example : ¬ (IExp.div (.add (.const 7) (.const 1)) (.const 2)).FitsUnsigned 8 [] := by
  simp [IExp.FitsUnsigned, IExp.eval]
example : ¬ (IExp.sub (.const 0) (.const 1)).FitsUnsigned 8 [] := by
  simp [IExp.FitsUnsigned, IExp.eval]
example : ¬ (IExp.div (.const 0) (.const 0)).FitsUnsigned 8 [] := by
  simp [IExp.FitsUnsigned, IExp.eval]

end NLAlibTools.CheckedBlockCopySmoke
