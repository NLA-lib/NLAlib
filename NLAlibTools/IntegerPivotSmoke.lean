/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Eigensolvers.ShiftedQR.IntegerWorklist
import NLAlib.Eigensolvers.SpectralBisection.IntegerMetadata
import NLAlib.Matrix.Factorizations.Cholesky.IntegerPivots
import NLAlib.Matrix.Factorizations.LU.IntegerPivots
import NLAlib.Eigensolvers.ShiftedQR.StableStep
import NLAlib.Ops.Tools.Machines

/-! # Mixed integer and scalar buffers in numerical programs -/

set_option linter.hashCommand false

namespace NLAlibTools.IntegerPivotSmoke

open NLAlib.Ops NLAlib.Ops.Tools NLAlib.LU.IntegerPivots

private def Value (f : StorageFormat) : Type := if f = .cell then ℚ else Fin 256
private abbrev W := TypedMemory.Word Value
private def unsigned : Value (IntegerMemory.indexFormat 8) ≃ Fin (2 ^ 8) := Equiv.refl _
private def backend : ScalarInteger.Scalars (Value .cell) :=
  (⟨ratMachine.fn, cmpTest, fun _ => true, fun _ => 1⟩ : ScalarInteger.Scalars ℚ)
private def profile : ScalarInteger.Profile Value 8 := ⟨.cell, backend, unsigned⟩
private def limits : KernelLimits := ⟨256, 1024, 100000⟩
private def tape : Tape W := fun _ _ => ⟨.cell, (0 : ℚ)⟩

private def indexBuffer (ns : List (Fin 256)) : Buf W :=
  TypedMemory.buffer (IntegerMemory.indexFormat 8) (vals ns)
private def scalarBuffer (xs : List ℚ) : Buf W := TypedMemory.buffer .cell (vals xs)
private def matrix : Buf W := scalarBuffer [0, 2, 1, 3]

private instance (f : StorageFormat) : DecidableEq (Value f) := by
  unfold Value
  split <;> infer_instance

-- One row exchange. The same history is passed to the replay and IPIV export routines.
#guard match factor profile .partialPivot limits tape 2
    ⟨[matrix, blank 4, blank 4, blank 2], 0⟩ with
  | .ok s => Id.run do
    let h := s.mem.store[3]?.getD []
    let lhs := s.mem.store == [matrix, scalarBuffer [1, 0, 0, 1], scalarBuffer [2, 0, 3, 1], h]
    let rhs := replay profile limits tape 2 ⟨[h, scalarBuffer [5, 7]], 0⟩
    let ipiv := exportOneBased profile limits tape 2 2 ⟨[h, blank 2], 0⟩
    return lhs && h == indexBuffer [1, 1] &&
      (match rhs with | .ok t => t.mem.store == [h, scalarBuffer [7, 5]] | _ => false) &&
      (match ipiv with | .ok t => t.mem.store == [h, indexBuffer [2, 2]] | _ => false)
  | _ => false

-- Every pivot policy uses the same matrix and history representation.
private def rowFactorOK (policy : Policy) : Bool :=
  let a := scalarBuffer [1, 0, 0, 2]
  match factor profile policy limits tape 2 ⟨[a, blank 4, blank 4, blank 2], 0⟩ with
  | .ok st => st.mem.store == [a, scalarBuffer [1, 0, 0, 1], a, indexBuffer [0, 1]]
  | .error _ => false

#guard rowFactorOK .scaled
#guard rowFactorOK (.threshold 1)

private def bothFactorsOK (policy : Policy) (diag : List ℚ) (swaps : List (Fin 256)) : Bool :=
  let a := scalarBuffer [1, 0, 0, 2]
  match factor profile policy limits tape 2 ⟨[a, blank 4, blank 4, blank 2, blank 2], 0⟩ with
  | .ok st => st.mem.store ==
      [a, scalarBuffer [1, 0, 0, 1], scalarBuffer diag, indexBuffer swaps, indexBuffer swaps]
  | .error _ => false

#guard bothFactorsOK .complete [2, 0, 0, 1] [1, 1]
#guard bothFactorsOK .rook [1, 0, 0, 2] [0, 1]

-- Partial and complete factor-then-solve use internally allocated integer histories.
private def solveOK (policy : SolvePolicy) : Bool :=
  let rhs := scalarBuffer [2, 8]
  match solve profile policy limits tape 2 ⟨[matrix, rhs, blank 2], 0⟩ with
  | .ok st => st.mem.store == [matrix, rhs, scalarBuffer [1, 2]]
  | .error _ => false

#guard solveOK .partialPivot
#guard solveOK .complete

-- Largest-diagonal pivoting produces a swap and a factor in the selected order.
#guard
  let a := scalarBuffer [1, 0, 0, 4]
  match NLAlib.Cholesky.IntegerPivots.factor profile limits tape 2
      ⟨[a, blank 4, blank 2], 0⟩ with
  | .ok st => st.mem.store == [a, scalarBuffer [2, 0, 0, 1], indexBuffer [1, 1]]
  | .error _ => false

-- The same profile handles persistent spectral-bisection sizes, leaf kinds and scalar bases.
open NLAlib.SpectralBisection.IntegerMetadata

private def identity₂ : Buf W := scalarBuffer [1, 0, 0, 0, 0, 0, 1, 0]

#guard match initializeSizes profile limits tape 2 0 ⟨[blank 5], 0⟩ with
  | .ok st => Id.run do
    let sz := st.mem.store[0]?.getD []
    let result := finishLevel profile limits tape 2 0 ⟨[sz, blank 8, blank 2], 0⟩
    return sz == indexBuffer [2, 0, 0, 0, 0] &&
      (match result with
       | .ok z => z.mem.store == [sz, identity₂, scalarBuffer [0, 0]]
       | _ => false)
  | _ => false

#guard
  let a := scalarBuffer [3, 0, 0, 0, 0, 0, 5, 0]
  match terminal profile true limits tape 2 ⟨[a, blank 8, blank 2, blank 1], 0⟩ with
  | .ok st => st.mem.store == [a, identity₂, scalarBuffer [3, 5], indexBuffer [1]]
  | _ => false

#guard match finishLevel profile limits tape 2 0 ⟨[indexBuffer [0, 2], blank 8, blank 2], 0⟩ with
  | .error _ => true | _ => false

-- The shifted-QR stack shares the same unsigned format for counts, ranges and popped pairs.
open NLAlib.ShiftedQR in
#guard match IntegerWorklist.start profile limits tape 2 9 3 ⟨[blank 5], 0⟩ with
  | .ok start =>
    match IntegerWorklist.push profile limits tape 2 12 4 start.mem with
    | .ok pushed =>
      let stack := pushed.mem.store[0]?.getD []
      match IntegerWorklist.pop profile limits tape 2 ⟨[stack, blank 2], 0⟩ with
      | .ok popped => popped.mem.store == [indexBuffer [1, 9, 3, 12, 4], indexBuffer [12, 4]]
      | _ => false
    | _ => false
  | _ => false

open NLAlib.ShiftedQR in
#guard match IntegerWorklist.push profile limits tape 1 12 4
    ⟨[indexBuffer [1, 9, 3, 0, 0]], 0⟩ with
  | .error .execution => true | _ => false

open NLAlib.ShiftedQR in
#guard match IntegerWorklist.pop profile limits tape 1
    ⟨[indexBuffer [0, 9, 3], blank 2], 0⟩ with
  | .error .execution => true | _ => false

-- An unused initialized scalar in an integer history is rejected even when the loop is empty.
#guard match replay profile limits tape 0 ⟨[scalarBuffer [0], []], 0⟩ with
  | .error .layout => true | _ => false
#guard match replay profile {limits with indexValues := 128} tape 1
    ⟨[indexBuffer [0], scalarBuffer [1]], 0⟩ with
  | .error .index => true | _ => false
#guard match replay profile limits tape 2
    ⟨[indexBuffer [2, 0], scalarBuffer [1, 2]], 0⟩ with
  | .error _ => true | _ => false

-- Exact integer outside the consecutive binary64 integer range. Read the primitive directly
-- so this boundary case needs neither a giant allocation nor an enormous pivot table.
private def wide (f : StorageFormat) : Type := if f = .fp64 then Float else Fin (2 ^ 64)
private def unsigned64 : wide (IntegerMemory.indexFormat 64) ≃ Fin (2 ^ 64) := Equiv.refl _

#guard (IntegerMemory.store (V := wide) (w := 64) unsigned64 (2^53 + 1)).map
  (IntegerMemory.load unsigned64) == some (2^53 + 1)
#guard (IntegerMemory.store (V := Value) (w := 8) unsigned 256).isNone
#guard (TypedMemory.read (IntegerMemory.indexFormat 8) (⟨.cell, (1 : ℚ)⟩ : W)).isNone
#guard (IntegerMemory.indexFormat 9).bytes == 2

-- Store the same dimension once as an unsigned word and once as a rounded scalar.
private def wideProfile : ScalarInteger.Profile wide 64 where
  scalar := .fp64
  scalars := (⟨floatMachine.fn, cmpTest, Float.isFinite, fun _ => 3⟩ : ScalarInteger.Scalars Float)
  unsigned := unsigned64

private def bothLiterals : Program ScalarIndex.Operation ScalarIndex.Queries 1 2 :=
  ⟨ops% [n] () → (indexOut, scalarOut) {
    call (Has.inj IndexOp.lit) [n] () → (indexOut);
    call (Has.inj IndexOp.toScalar) [n] () → (scalarOut)
  }⟩

#guard match wideProfile.run bothLiterals ![IntegerMemory.indexFormat 64, .fp64]
    ⟨2^64, 16, 100⟩ (fun _ _ => ⟨.fp64, (0 : Float)⟩) ![2^53 + 1] ⟨[blank 1, blank 1], 0⟩ with
  | .ok st =>
    let index := (st.mem.store.get 0 0).bind (TypedMemory.read (IntegerMemory.indexFormat 64))
    let scalar : Option Float := (st.mem.store.get 1 0).bind (TypedMemory.read .fp64)
    index.map (IntegerMemory.load unsigned64) == some (2^53 + 1) &&
      scalar == some (Float.ofNat (2^53))
  | .error _ => false

-- Equal widths and identical Lean payload types still do not identify two formats.
#guard (TypedMemory.read .bf16 (⟨.fp16, (1 : Fin 256)⟩ : W)).isNone

-- A random primitive can read only its declared sample format.
private def draw : TypedMemory.Block Value ⟨[], [.fp16]⟩ where
  sample := .fp16
  win _ := 1
  inLens _ := []
  outLens _ := [1]
  fn _ xs _ := some (xs, ())

#guard (draw.erase.fn [] [⟨.bf16, (7 : Fin 256)⟩] []).isNone
#guard (draw.erase.fn [] [⟨.fp16, (7 : Fin 256)⟩] []) == some [[⟨.fp16, (7 : Fin 256)⟩]]

-- Write the inputs of a quarter-turn into the second slot, accept that slot, and replay
-- the recorded plane 1 on a 3-by-3 diagonal matrix. Slot 0 stays inactive.
private def loggedRotation (direction : NLAlib.GivensTypedLog.Direction) : Bool := Id.run do
  let .ok opened := NLAlib.GivensTypedLog.runClear profile limits tape ![2, 1]
      ⟨[blank 4, blank 8], 0⟩ | return false
  let [meta₀, pq₀] := opened.mem.store | return false
  let .ok recorded := NLAlib.GivensTypedLog.runWrite profile
      limits tape ![1, 1, 0, 1] ⟨[scalarBuffer [0, 0], scalarBuffer [1, 0], meta₀, pq₀], 0⟩
    | return false
  let [_, _, meta₁, pq] := recorded.mem.store | return false
  let .ok valid := NLAlib.GivensTypedLog.runValidate profile limits tape ![1, 1]
      ⟨[meta₁], 0⟩ | return false
  let [flags] := valid.mem.store | return false
  let diag := scalarBuffer [1,0, 0,0, 0,0, 0,0, 2,0, 0,0, 0,0, 0,0, 3,0]
  let .ok out := NLAlib.GivensTypedLog.runReplay profile direction limits tape ![3, 0, 0, 3, 2, 1]
      ⟨[flags, pq, diag], 11⟩ | return false
  let expected := match direction with
    | .rows => scalarBuffer [1,0, 0,0, 0,0, 0,0, 0,0, -2,0, 0,0, 3,0, 0,0]
    | .columns => scalarBuffer [1,0, 0,0, 0,0, 0,0, 0,0, 3,0, 0,0, -2,0, 0,0]
  return flags == indexBuffer [0, 0, 1, 1] && out.mem.store == [flags, pq, expected] &&
    out.mem.pos == 11

#guard loggedRotation .rows
#guard loggedRotation .columns

-- A real shifted QR step on a symmetric two-by-two matrix records the pair (0, 1)
-- from its work matrix and returns the signed similarity. Replaying the two sides
-- of its own log on the original matrix must recover the step's output.
private def shiftedQRRotation : Bool := Id.run do
  let src := scalarBuffer [0,0, 1,0, 1,0, 0,0]
  let zero := scalarBuffer [0,0]
  let .ok opened := NLAlib.GivensTypedLog.runClear profile limits tape ![1, 1]
      ⟨[blank 2, blank 4], 0⟩ | return false
  let [meta₀, pq₀] := opened.mem.store | return false
  let .ok step := NLAlib.ShiftedQR.runStepWithTypedLog profile limits tape ![2, 1, 0, 0]
      ⟨[src, zero, blank 8, blank 2, meta₀, pq₀], 0⟩ | return false
  let [_, _, target, diagonal, meta₁, pq] := step.mem.store | return false
  let .ok accepted := NLAlib.GivensTypedLog.runValidate profile limits tape ![1, 0] ⟨[meta₁], 0⟩
    | return false
  let [flags] := accepted.mem.store | return false
  let dims : Fin 6 → ℕ := ![2, 0, 0, 2, 1, 1]
  let .ok left := NLAlib.GivensTypedLog.runReplay profile .rows limits tape dims
      ⟨[flags, pq, src], 0⟩ | return false
  let .ok both := NLAlib.GivensTypedLog.runReplay profile .columns limits tape dims left.mem
    | return false
  return flags == indexBuffer [1,0] && pq == scalarBuffer [0,0,1,0] &&
    diagonal == scalarBuffer [-1,0] && target == scalarBuffer [0,0,-1,0,-1,0,0,0] &&
    both.mem.store == [flags, pq, target]

#guard shiftedQRRotation

-- The distinct shifts 0 and 3/4 give radii 1 and 5/4. The second recorded pair
-- comes from the first step's updated matrix. Left and right replay of both entries
-- must reproduce the output of the multishift producer.
private def multiShiftRotations : Bool := Id.run do
  let src := scalarBuffer [0,0, 1,0, 1,0, 0,0]
  let shifts := scalarBuffer [0,0, 3/4,0]
  let .ok step := NLAlib.ShiftedQR.runMultiStepWithTypedLog profile limits tape 2 2
      ⟨[src, shifts, blank 4, blank 3, blank 8], 17⟩ | return false
  let [target, _, ds, flags, pq] := step.mem.store | return false
  let dims : Fin 6 → ℕ := ![2, 0, 0, 2, 1, 2]
  let .ok left := NLAlib.GivensTypedLog.runReplay profile .rows limits tape dims
      ⟨[flags, pq, src], 17⟩ | return false
  let .ok both := NLAlib.GivensTypedLog.runReplay profile .columns limits tape dims left.mem
    | return false
  return flags == indexBuffer [1,0,0] && pq == scalarBuffer [0,0,1,0, -3/4,0,-1,0] &&
    ds == scalarBuffer [-1,0,-7/20,0] && target == scalarBuffer [-24/25,0,7/25,0,7/25,0,24/25,0] &&
    both.mem.store == [flags, pq, target] && both.mem.pos == 17

#guard multiShiftRotations

#guard Id.run do
  let src := scalarBuffer [0,0,1,0,1,0,0,0]
  let .ok step := NLAlib.ShiftedQR.runMultiStepWithTypedLog profile limits tape 2 0
      ⟨[src, [], [], blank 1, []], 17⟩ | return false
  return step.mem.store == [src, [], [], indexBuffer [1], []] && step.mem.pos == 17

-- Rejecting a trial reads none of its entries or its matrix. Uninitialized numerical
-- and plane words therefore survive a replay of that trial.
#guard Id.run do
  let m : Mem W := ⟨[indexBuffer [0] ++ blank 1, blank 4, blank 18], 8⟩
  let .ok out := NLAlib.GivensTypedLog.runReplay profile .rows limits tape ![3, 0, 0, 3, 1, 1] m
    | return false
  return out.mem.store == m.store && out.mem.pos == 8

-- The physical buffers have room for two slots. An entry at position 1 in a width-one
-- slot fails before it can overwrite the next slot.
#guard (NLAlib.GivensTypedLog.runWrite profile limits tape ![1, 0, 1, 0]
  ⟨[scalarBuffer [0, 0], scalarBuffer [0, 0], blank 4, blank 8], 0⟩).isOk == false

-- An out-of-range flag fails before its plane or missing coefficient inputs are read.
#guard (NLAlib.GivensTypedLog.runReplay profile .rows limits tape ![3, 0, 0, 3, 1, 1]
  ⟨[indexBuffer [2, 0], blank 4, blank 18], 0⟩).isOk == false

end NLAlibTools.IntegerPivotSmoke
