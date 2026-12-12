/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Matrix.Factorizations.TriangularSolve.Recursive
import NLAlib.Matrix.FinitePrecision.WordAdd
import NLAlib.Ops.AdaptiveExecution
import NLAlib.Ops.Blas.PairwiseControl
import NLAlib.Ops.Control.Bounded
import NLAlib.Ops.Profiles.ScalarIndex
import NLAlib.Ops.RAM.CopyReduction
import NLAlib.Ops.Tools.Machines

/-!
# Recursive and looping control, and addressed machine boundaries

The solve uses offset views and a padded leading dimension. The word copy ends at the
last address. Its input, output, padding, halt and short-budget outcomes are checked.
-/

set_option linter.hashCommand false

namespace NLAlibTools.ControlRAMSmoke

open NLAlib.Ops NLAlib.Ops.Tools

private def lower : Buf ℚ :=
  [some 99, some 2, some 1, some 3, none, none, some 3, some 1, none, none, none, some 4, none]

private def solveInput : Mem ℚ := ⟨[lower, vals [88, 2, 7, 17, 99]], 7⟩

private def solve (n : ℕ) (m : Mem ℚ := solveInput) :=
  NLAlib.TriangularSolve.Recursive.forwardRun ratMachine (fun _ _ => 0) 4 n (0, 1) (1, 1) m

#guard match solve 3 with
  | .returned m => m.store == [lower, vals [88, 1, 2, 3, 99]] && m.pos == 7
  | _ => false
#guard match solve 0 with
  | .returned m => m.store == solveInput.store && m.pos == 7
  | _ => false
#guard match solve 2 with
  | .returned m => m.store == [lower, vals [88, 1, 2, 17, 99]] && m.pos == 7
  | _ => false
#guard match solve 3 ⟨[lower.set 7 none, vals [88, 2, 7, 17, 99]], 7⟩ with
  | .fault => true
  | _ => false
#guard match Control.run (fun _ => some NLAlib.TriangularSolve.Recursive.procedure)
    (NLAlib.TriangularSolve.Recursive.interp ratMachine) (fun _ _ => 0) 6
    NLAlib.TriangularSolve.Recursive.forward (Env.frame [4, 3] [(0, 1), (1, 1)]) solveInput with
  | .exhausted => true
  | _ => false

-- Count actual additions in the tape cursor. Arithmetic and memory effects come from the
-- ordinary machine, so the cancellation case observes the grouping of the executed adds.
private def tally : Interp ScalarOp Empty Float :=
  let I : Interp ScalarOp Empty Float := Interp.ofFns floatMachine.fn
  { I with call := fun op d ins outs τ m =>
      (I.call op d ins outs τ m).map fun out =>
        match op with | .add => out.advance 1 | _ => out }

private def checkSum (xs : List Float) (expected : Float) : Bool :=
  let input := vals ([83] ++ xs ++ [89])
  let m : Mem Float := ⟨[input, vals [71, 0, 73]], 11⟩
  match Blas.pairwiseRun tally (fun _ _ => 0) xs.length (0, 1) (1, 1) m with
  | .returned out => out.store == [input, vals [71, expected, 73]] &&
      out.pos == 11 + (xs.length - 1)
  | _ => false

#guard checkSum [] 0
#guard checkSum [7] 7
#guard checkSum [1, 2, 3, 4, 5] 15
#guard checkSum [1e16, 1, -1e16, 1] 0
#guard match Blas.pairwiseRun tally (fun _ _ => 0) 3 (0, 0) (1, 0)
    ⟨[[some 1, none, some 3], blank 1], 0⟩ with
  | .fault => true | _ => false

private def counter : Interp Unit Bool ℕ where
  call _ _ _ _ _ m := some {m with pos := m.pos + 1}
  test q _ _ m := some (!q || m.pos < 3)
  index _ _ _ := none

private def loop (q : Bool) : Control Unit Unit Bool :=
  .whileDo q [] [] (.core (.call () [] [] []))

private def checkControl (n : ℕ) (s : Control Unit Unit Bool) :=
  Control.run (fun _ => none) counter (fun _ _ => 0) n s (Env.frame [] []) ⟨[], 0⟩

#guard match checkControl 5 (loop true) with | .returned m => m.pos == 3 | _ => false
#guard match checkControl 50 (loop false) with | .exhausted => true | _ => false
#guard match checkControl 5 (.invoke () [] []) with | .fault => true | _ => false

-- Search in a temporary cell, then write the round index to the resident output.
-- The two initial buffer offsets occupy index positions zero and one.
private def doubling : AdaptiveProgram ScalarIndex.Operation ScalarIndex.Queries 0 2 :=
  let x : Operand := ⟨0, .const 0⟩
  let threshold : Operand := ⟨0, .const 1⟩
  let out : Operand := ⟨1, .const 0⟩
  let temp : Operand := ⟨2, .const 0⟩
  ⟨.search .cell (.const 1) (.call (.inl .copy) [] [x] [temp])
    (.inl .lt) [] [temp, threshold] (.call (.inl .add) [] [temp, temp] [temp])
    (.block (.call (.inr .lit) [.var 2] [] [out]))⟩

private def searchRun (depth : ℕ) (x : ℚ) (threshold : Option ℚ := some 1) :=
  doubling.simulate (withQueries (ScalarIndex.functions ratMachine)) ScalarIndex.resources
    (fun _ => .cell) (fun _ _ => 0) ![] ⟨[[some x, threshold], blank 1], 7⟩ depth

-- Three doublings require a fourth, false guard. A larger allowance has the same outcome.
#guard match searchRun 3 (1/8) with | .exhausted => true | _ => false
#guard [4, 50].all fun depth =>
  match searchRun depth (1/8) with
  | .returned m => m.store == [vals [1/8, 1], vals [3]] && m.pos == 7
  | _ => false
#guard match searchRun 1 1 with
  | .returned m => m.store == [vals [1, 1], vals [0]] && m.pos == 7
  | _ => false
#guard match searchRun 4 1 none with | .fault => true | _ => false
#guard match searchRun 50 0 with | .exhausted => true | _ => false

open NLAlib.RAM NLAlib.RAM.StridedCopy

private def source : State Reg Unit (BitVec 6) 64 where
  pc := 0
  addr
    | .src => 4
    | .dst => 58
    | .srcStride | .dstStride => 4
    | .height | .cols => 2
    | _ => 37
  data _ := 55
  heap a := if a < 10 then some (BitVec.ofNat 6 a) else none

private def copyWords (n : ℕ) (s := source) :=
  runWord 6 code n s

#guard match copyWords 58 with
  | .done t => [58,59,60,61,62,63].map t.heap ==
    [some 4, some 5, none, none, some 8, some 9]
  | _ => false
#guard match copyWords 57 with | .exhausted t => t.pc == 3 | _ => false
#guard match copyWords 100 {source with heap := fun _ => none} with | .fault => true | _ => false
#guard match copyWords 100 {source with addr := Function.update source.addr .dst 59} with
  | .fault => true | _ => false
#guard match copyWords 4 {source with addr := Function.update source.addr .cols 0} with
  | .done t => t.heap 58 == none | _ => false
#guard match copyWords 14 {source with addr := Function.update source.addr .height 0} with
  | .done t => t.heap 58 == none | _ => false
#guard (wordRAM 6).binary .add 63 1 == some 0
#guard (wordRAM 6).binary .div 63 0 == none
#guard match runWord 6 [.jump 64] 1 source with | .fault => true | _ => false

private def realInput (x : ℝ) : State Reg Unit ℝ 64 where
  pc := 0
  addr
    | .src => 4
    | .dst => 63
    | .height | .cols => 1
    | _ => 0
  data _ := 0
  heap a := if a = 4 then some x else none

-- Exact real data can be arbitrary. All branch decisions in this program use address words.
example (x : ℝ) :
    (match runReal 6 code 20 (realInput x) with
      | .done t => t.heap 63
      | _ => none) = some x := by rfl

open NLAlib.Computation

-- Range rejection must propagate to the instruction, even with enough room for fallthrough.
example (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits) (r : ℝ → ℤ)
    (hr : ∀ x, AbsRelErr 0 (1 / 2) x (r x : ℝ)) (s : State Unit Bool (BinaryFloat fmt) 64)
    (pc : s.pc = 0) (overflow : fmt.maxFinite < |(s.data true).val + (s.data false).val|) :
    step (boundedBinary fmt he r hr) [.binary .add true true false, .halt] s = .fault := by
  classical
  simp [step, decode, pc, boundedBinary, realRAM, binaryFloatQuantize, not_le.mpr overflow,
    State.setData]

section BinaryAddition

open NLAlib.RAM.BinaryAdd

-- Two precision bits and two exponent bits. In least-subnormal units the finite values
-- are 0, ±1, ±2, ±3, ±4 and ±6, stored with a bias of eight.
private def tiny : Float.Model.Format := ⟨1, by decide, 2, by decide⟩
private def finiteCodes : List ℕ := [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]

#guard (List.range 64).all fun i =>
  (decodeWord tiny (BitVec.ofNat 6 i)).isSome == finiteCodes.contains i

-- Independent oracle over all encodings for this format. The only missing interior
-- integers are the two midpoints, and both ties increase the result code.
private def expected (x y : ℕ) : Option ℕ := do
  guard (finiteCodes.contains x && finiteCodes.contains y)
  guard (10 ≤ x + y && x + y ≤ 22)
  let v := x + y - 8
  return if v == 3 || v == 13 then v + 1 else v

#guard (List.range 64).all fun a => (List.range 64).all fun b =>
  (addEncoded tiny (BitVec.ofNat 6 a) (BitVec.ofNat 6 b)).map BitVec.toNat == expected a b

#guard (addEncoded tiny (8 : BitVec 5) 8).isNone
#guard span Float.Model.Format.binary64 == 2045
#guard instructions (span Float.Model.Format.binary64) == 8204

-- Exercise the existing named pairwise procedure using word-RAM addition at every node.
private def sumWords : Interp ScalarOp Empty (BitVec 6) := Interp.ofFns fun
  | .copy => .un fun a => (decodeWord tiny a).map fun _ => a
  | .lit 0 => .const 8
  | .add => .bin (addEncoded tiny)
  | _ => .un fun _ => none

private def sumRun (xs : List (BitVec 6)) :=
  Blas.pairwiseRun sumWords (fun _ _ => 0) xs.length (0, 0) (1, 0) ⟨[vals xs, [none]], 0⟩

-- First half cancels into the least subnormal, second half rounds a positive tie.
#guard match sumRun [12, 5, 12, 9] with
  | .fault => true -- (4 − 3) + round(4 + 1) exceeds the largest finite value.
  | _ => false
#guard match sumRun [12, 5, 4, 7] with
  | .returned m => m.store.get 1 0 == some 5 -- 1 + round(−4 − 1) = −3.
  | _ => false

end BinaryAddition

end NLAlibTools.ControlRAMSmoke
