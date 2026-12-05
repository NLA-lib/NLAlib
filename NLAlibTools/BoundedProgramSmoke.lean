/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Eigensolvers.ShiftedQR.CheckedBlockCopy
import NLAlib.Matrix.Factorizations.Cholesky.RightLooking
import NLAlib.Ops.Blas.TrapezoidCopy
import NLAlib.Ops.Examples.WorkedInstances.EarlyExit
import NLAlib.Ops.Examples.WorkedInstances.Strided
import NLAlib.Ops.Examples.VectorSum
import NLAlib.Ops.FiniteCertificate
import NLAlib.Ops.Tools.Machines

/-!
# Bounded execution regressions across algorithm families

Run shipped programs at numerical, index, work and payload boundaries. Region copies also
exercise uninitialized cells outside the selected triangle and shared-arena views.
-/

set_option linter.hashCommand false

open NLAlib.Ops NLAlib.Ops.Examples NLAlib.Ops.Examples.WorkedInstances NLAlib.Ops.Tools

namespace NLAlibTools.BoundedProgramSmoke

private def failed {α : Type} (e : KernelFault) : Except KernelFault α → Bool
  | .error x => x == e
  | .ok _ => false

-- These are computations on dimensions and slot lengths alone. Even an empty vector
-- operation has three caller buffers whose handles must fit. Crossing length four adds a bit.
private noncomputable def vectorWidth (n cap bytes gas : ℕ) : Option ℕ :=
  Examples.VectorSum.vaddDomain.indexWidth? Examples.VectorSum.vaddProgram
    (Examples.VectorSum.vaddModel exactMachine).resources
    (.ofFns exactMachine.fn (fun q _ => q.lens)) .checked ![n] cap bytes gas

example : vectorWidth 0 8 0 2 = some 2 := rfl
example : vectorWidth 3 8 9 44 = some 2 := rfl
example : vectorWidth 4 8 12 58 = some 3 := rfl
example : vectorWidth 4 2 12 58 = none := rfl
example : vectorWidth 4 8 11 58 = none := rfl
example : vectorWidth 4 8 12 57 = none := rfl

private def intMachine : KernelMachine ScalarOp Empty ℤ where
  operation := Strided.machine.fn
  testLens q := nomatch q
  test q := nomatch q
  index q := nomatch q
  wordFits _ := true

private def scale (L : KernelLimits) (F := intMachine) :=
  Strided.program.execBounded F Strided.resources (fun _ => .cell) L (fun _ _ => 0) ![3, 2]
    Strided.initial

#guard match scale ⟨8, 6, 59⟩ with
  | .ok out => out.mem.store == [vals [5], vals [5, 100, 10, 200, 15]] && out.log.length == 59
  | _ => false
#guard failed .work (scale ⟨8, 6, 58⟩)
#guard failed .memory (scale ⟨8, 5, 59⟩)
#guard failed .index (scale ⟨4, 6, 59⟩)
#guard failed .execution (scale ⟨8, 6, 59⟩ { intMachine with wordFits := (· < 150) })

private def counters : KernelMachine COp CTst ℕ where
  operation
    | .inc => .un fun x => some (x + 1)
    | .dec => .un fun x => some (x - 1)
  testLens _ _ := [1]
  test _ _ xs := do return (← (← xs[0]?)[0]?) != 0
  index _ xs := xs[0]?
  wordFits n := n < 32

private def runControl (t : Stmt COp CTst) (m : Mem ℕ) (L : KernelLimits := ⟨16, 3, 200⟩) :=
  (Program.mk t : Program COp CTst 0 1).execBounded counters EarlyExit.resources (fun _ => .cell)
    L (fun _ _ => 0) ![] m

-- The ordinary program evaluates a dynamic divisor in an operand offset. A zero divisor
-- must not redirect the write to cell zero. Positive quotients round down.
private def quotientWrite (den : ℕ) :=
  let p : Program COp CTst 1 1 := ⟨.call .inc [] [⟨0, .const 0⟩] [⟨0, .const 3 / .var 0⟩]⟩
  NLAlib.Ops.run p counters.abstractInterp EarlyExit.resources (fun _ => .cell)
    (fun _ _ => 0) ![den] (twoCells 4 8)

#guard (quotientWrite 0).isNone
#guard (quotientWrite 2).map (·.store) == some [vals [4, 5]]
#guard ((IExp.const 0 * (.const 3 / .const 0)).eval []).isNone
#guard (IExp.const 2 - .const 5).eval [] == some 0
#guard (IExp.const (2 ^ 100) / .const 2).eval [] == some (2 ^ 99)

#guard match runControl countdown (twoCells 2 0) with
  | .ok out => out.mem.store == [vals [0, 2]]
  | _ => false
#guard match runControl incIf (twoCells 1 3) with
  | .ok out => out.mem.store == [vals [1, 4]]
  | _ => false
-- The index-query result is the last variable in this program's environment.
private def byIndex : Stmt COp CTst :=
  .bindIdx .toNat [⟨0, .const 0⟩] (.const 4) (.loop (.var 1)
    (.call .inc [] [⟨0, .const 1⟩] [⟨0, .const 1⟩]))
#guard match runControl byIndex (twoCells 3 0) with
  | .ok out => out.mem.store == [vals [3, 3]]
  | _ => false
#guard failed .execution (runControl byIndex (twoCells 5 0))
#guard failed .execution (runControl incIf (twoCells 1 31))
#guard failed .buffer (runControl (.call .inc [] [⟨0, .const 2⟩] [⟨0, .const 0⟩]) (twoCells 0 0))
#guard failed .index (runControl (.loop (.div (.add (.const 15) (.const 1)) (.const 8)) .skip)
  (twoCells 0 0))
#guard failed .index (runControl (.loop (.div (.const 0) (.const 0)) .skip) (twoCells 0 0))
#guard failed .index (runControl (.loop (.sub (.const 0) (.const 1)) .skip) (twoCells 0 0))
#guard failed .execution (runControl .abort (twoCells 0 0))
#guard failed .memory (runControl (.allocAs .cell (.const 2) .skip) (twoCells 0 0))
#guard match runControl (.allocAs .cell (.const 1) .skip) (twoCells 0 0) with
  | .ok out => out.peak == 1 && out.mem.store == [vals [0, 0]]
  | _ => false

private def sample (stream pos word : ℕ) :=
  let F := { counters with operation := fun o =>
    { counters.operation o with stream := stream, win := fun _ => 1 } }
  let p : Program COp CTst 0 1 := ⟨.call .inc [] [⟨0, .const 0⟩] [⟨0, .const 0⟩]⟩
  p.execBounded F EarlyExit.resources (fun _ => .cell) ⟨16, 3, 200⟩ (fun _ _ => word) ![]
    { twoCells 0 0 with pos := pos }

#guard match sample 15 14 31 with
  | .ok out => out.mem.pos == 15 && out.mem.store == [vals [1, 0]]
  | _ => false
#guard failed .execution (sample 16 14 31)
#guard failed .execution (sample 15 15 31)
#guard failed .execution (sample 15 14 32)

private def triCopy (mode : CopyRegion) (src expected : List (Option ℚ)) : Bool :=
  let x : MatLayout := ⟨0, 0, 2, 2, 2⟩
  let y : MatLayout := ⟨1, 0, 2, 2, 2⟩
  match mode.run ratMachine (fun _ _ => 0) .fp64 ⟨16, 128, 256⟩ x y
    ⟨[src, List.replicate 8 (some 99)], 7⟩ with
  | .ok out => out.store == [src, expected] && out.pos == 7
  | _ => false

#guard triCopy .upper (vals [1, 2] ++ [none, none] ++ vals [5, 6, 7, 8])
  (vals [1, 2, 99, 99, 5, 6, 7, 8])
#guard triCopy .lower (vals [1, 2, 3, 4] ++ [none, none] ++ vals [7, 8])
  (vals [1, 2, 3, 4, 99, 99, 7, 8])

-- This input gives exact rational square roots at both pivots.
private def factorTwo (subtraction : IndexSubtraction) :=
  (NLAlib.Cholesky.rightLooking (Op := ScalarOp) (Tst := Empty)).close 1 2
    |>.execBounded (.ofWordFns ratMachine.fn subtraction) (scalarKernelResources ratMachine .cell)
      (fun _ => .cell) ⟨32, 64, 10000⟩ (fun _ _ => 0) ![2]
      ⟨[vals [4, 2, 2, 5], List.replicate 4 none], 0⟩

#guard match factorTwo .saturating with
  | .ok out => out.mem.store == [vals [4, 2, 2, 5], vals [2, 1, 0, 2]]
  | _ => false
#guard failed .index (factorTwo .checked)

private def roundTrip : Bool := Id.run do
  let buf := vals ([1, 2, 3, 4, 5, 6, 7, 8] : List ℚ)
  let m : Mem ℚ := ⟨[buf, [none, none]], 0⟩
  let run := fun dir => NLAlib.ShiftedQR.BlockTransfer.run dir ratMachine (fun _ _ => 0) .fp64
    ⟨8, 80, 256⟩ 2 1 1 (0, 0) (1, 0)
  let .ok w := run .toWork m | return false
  unless w.store == [buf, vals [7, 8]] do return false
  let .ok a := run .toGlobal { w with store := [buf, vals [11, 12]] } | return false
  return a.store == [vals [1, 2, 3, 4, 5, 6, 11, 12], vals [11, 12]]

#guard roundTrip
-- Even empty inner loops evaluate the outer frame's base computation.
#guard failed .index (NLAlib.ShiftedQR.BlockTransfer.toWork.run ratMachine (fun _ _ => 0) .cell
  ⟨8, 0, 256⟩ 2 2 0 (0, 0) (1, 0) ⟨[[], []], 0⟩)

end NLAlibTools.BoundedProgramSmoke
