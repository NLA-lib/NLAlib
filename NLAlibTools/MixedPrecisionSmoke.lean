/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import NLAlib.Ops.Examples.Mixed
import NLAlib.Ops.Tools.Machines

/-!
# Mixed-precision scalar operations on typed buffers

The dot product widens both binary32 operands before binary64 multiplication and accumulation.
Two other calls use the same binary64 buffer layout but select different arithmetic precisions.
The carriers and casts in this executable example are Lean's native `Float32` and `Float`.
-/

set_option linter.hashCommand false

namespace NLAlibTools.MixedPrecisionSmoke

open NLAlib.Ops

private def Value (f : StorageFormat) : Type :=
  if f = .fp32 then Float32 else if f = .fp64 then Float else Empty

private abbrev Word := TypedMemory.Word Value

private inductive Op where
  | zero | widen | mul64 | add64 | add32On64
  deriving DecidableEq

private def price : Op → ℕ
  | .zero => 1
  | .widen => 2
  | .mul64 => 5
  | .add64 => 3
  | .add32On64 => 9

-- Count numerical primitives, with cast and arithmetic prices independent of source gas.
private def resources : ResourceModel Op Empty where
  formats := [.fp32, .fp64]
  operation
    | .zero => ⟨[], [.fp64]⟩
    | .widen => ⟨[.fp32], [.fp64]⟩
    | .mul64 | .add64 | .add32On64 => ⟨[.fp64, .fp64], [.fp64]⟩
  testInputs := Empty.elim
  indexInputs := Empty.elim
  workspace _ _ := 0
  queryWorkspace := Empty.elim
  operationWork o _ := price o
  operationSpan o _ := price o
  queryWork := Empty.elim
  querySpan := Empty.elim
  coreWork _ _ := 0
  coreSpan _ _ := 0
  operation_span_le _ _ := le_rfl
  query_span_le q := nomatch q
  core_span_le _ _ := le_rfl

private def binary (op : Float → Float → Float) :
    TypedMemory.Block Value ⟨[.fp64, .fp64], [.fp64]⟩ where
  inLens _ := [1, 1]
  outLens _ := [1]
  fn _ _ xs := match xs with
    | ([x], [y], ()) => some ([op x y], ())
    | _ => none

private def model : TypedMemory.Model Value resources where
  operation
    | .zero => {
        inLens := fun _ => []
        outLens := fun _ => [1]
        fn := fun _ _ _ => some ([(0 : Float)], ()) }
    | .widen => {
        inLens := fun _ => [1]
        outLens := fun _ => [1]
        fn := fun _ _ xs => match xs with
          | ([x], ()) => some ([Float32.toFloat x], ())
          | _ => none }
    | .mul64 => binary (· * ·)
    | .add64 => binary (· + ·)
    | .add32On64 => binary fun x y => (x.toFloat32 + y.toFloat32).toFloat
  testLens := Empty.elim
  test q := nomatch q
  index q := nomatch q

private def tape : Tape Word := fun _ _ => ⟨.fp64, (0 : Float)⟩

private def output (m : Mem Word) : Option Float :=
  (m.store.get 2 0).bind (TypedMemory.read .fp64)

private def scalar (i : ℕ) : Operand := ⟨i, .const 0⟩

private def add (op : Op) (x y : Float) :=
  let p : Program Op Empty 0 3 := ⟨.call op [] [scalar 0, scalar 1] [scalar 2]⟩
  let mem : Mem Word := ⟨[[some ⟨.fp64, x⟩], [some ⟨.fp64, y⟩], [none]], 0⟩
  TypedMemory.run p model (fun _ => .fp64) ⟨32, 24, 100⟩ tape ![] mem

-- Observe operand narrowing and rounding of the sum independently.
private def checkAdd (x y exact rounded : Float) : Bool :=
  match add .add64 x y, add .add32On64 x y with
  | .ok a, .ok b => output a.mem == some exact && output b.mem == some rounded
  | _, _ => false

#guard checkAdd (1 + 1 / 33554432) (-1) (1 / 33554432) 0
#guard checkAdd 16777216 1 16777217 16777216

-- x and y have one binary32 element per term. Scratch holds two binary64 elements.
private def dot : Program Op Empty 1 3 :=
  let x : Operand := ⟨0, .var 4⟩
  let y : Operand := ⟨1, .var 4⟩
  let z := scalar 2
  let a := scalar 3
  let b : Operand := ⟨3, .const 1⟩
  ⟨.seq (.call .zero [] [] [z]) (.allocAs .fp64 (.const 2) (.loop (.var 0)
    (.seq (.call .widen [] [x] [a]) (.seq (.call .widen [] [y] [b])
      (.seq (.call .mul64 [] [a, b] [a]) (.call .add64 [] [z, a] [z]))))))⟩

private def inputs (xs ys : List Float32) : Mem Word :=
  ⟨[TypedMemory.buffer .fp32 (xs.map some), TypedMemory.buffer .fp32 (ys.map some), [none]], 0⟩

private def runDot (n : ℕ) (m : Mem Word) (bytes : ℕ) :=
  TypedMemory.run dot model ![.fp32, .fp32, .fp64] ⟨256, bytes, 1000⟩ tape ![n] m

private def checkDot (m : Mem Word) (n bytes : ℕ) (expected : Float) : Bool :=
  match runDot n m bytes with
  | .ok s =>
    let calls := s.log.filterMap fun k => match k.1 with
      | .inl (.inl o) => some o
      | _ => none
    let work := Tools.logWeight
      (Sum.elim (Sum.elim resources.operationWork resources.coreWork) resources.queryWork) s.log
    output s.mem == some expected && s.peak == 16 && s.cur == 0 &&
      calls.count .zero == 1 && calls.count .widen == 2 * n &&
      calls.count .mul64 == n && calls.count .add64 == n &&
      work == 1 + (2 * 2 + 5 + 3) * n
  | .error _ => false

-- 4097² has 25 significant bits. Rounding the product before widening loses its low bit.
private def vectors := inputs [4097, 1, -4097] [4097, 1, 4096]

#guard checkDot vectors 3 48 4098
#guard checkDot (inputs [] []) 0 24 0
#guard match runDot 3 vectors 47 with | .error .memory => true | _ => false

-- Even at zero length, a binary64 word in a binary32 entry buffer is a layout error.
#guard match runDot 0 ⟨[[some ⟨.fp64, (0 : Float)⟩], [], [none]], 0⟩ 48 with
  | .error .layout => true | _ => false

-- A cast cannot change the representation of an aliased source buffer in place.
#guard
  let p : Program Op Empty 0 1 := ⟨.call .widen [] [scalar 0] [scalar 0]⟩
  match TypedMemory.run p model ![.fp32] ⟨32, 8, 100⟩ tape ![]
      ⟨[TypedMemory.buffer .fp32 [some (1 : Float32)]], 0⟩ with
  | .error .layout => true | _ => false

private def lowMachine : Machine Float32 where
  lit q := (Tools.floatMachine.lit q).toFloat32
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg := (- ·)
  sqrt := Float32.sqrt

-- The low product of 4097 and 4097 rounds to 16785408, giving exact cancellation at high
-- precision. All three independent bounds are attained by the fixed program.
private def multiplyAdd (L : KernelLimits) :=
  Examples.runMulAddMixed (V := Value) (fun _ => 1) lowMachine Tools.floatMachine
    Float32.toFloat tape L (4097 : Float32) (4097 : Float32) (-16785408 : Float)

#guard match multiplyAdd ⟨6, 36, 27⟩ with
  | .ok s =>
    let z : Option Float := (s.mem.store.get 3 0).bind (TypedMemory.read .fp64)
    z == some 0 && s.peak == 12 && s.log.length == 27
  | _ => false
#guard match multiplyAdd ⟨5, 36, 27⟩ with | .error .index => true | _ => false
#guard match multiplyAdd ⟨6, 35, 27⟩ with | .error .memory => true | _ => false
#guard match multiplyAdd ⟨6, 36, 26⟩ with | .error .work => true | _ => false

end NLAlibTools.MixedPrecisionSmoke
