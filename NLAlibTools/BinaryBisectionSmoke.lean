/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
import Batteries.Data.Float.Rat
import NLAlib.Eigensolvers.SpectralBisection.BinaryPrograms
import NLAlib.Ops.Tools.Machines

/-!
# Extreme stored magnitudes in binary Hermitian bisection

Run the actual linked driver on binary64, rejecting nonfinite intermediate results.
Singleton inputs isolate input normalization and output rescaling from spectral error.
-/

set_option linter.hashCommand false

namespace NLAlibTools.BinaryBisectionSmoke

open NLAlib.Ops NLAlib.Ops.Tools NLAlib.SpectralBisection.BinaryPrograms

private def finite (x : Float) : Option Float := if x.isFinite then some x else none

private def functions : SampledBinary.Operation → BlockFn Float
  | .inl (.inl (.lit q)) => .const (floatMachine.lit q)
  | .inl (.inl .add) => .bin fun x y => finite (x + y)
  | .inl (.inl .sub) => .bin fun x y => finite (x - y)
  | .inl (.inl .mul) => .bin fun x y => finite (x * y)
  | .inl (.inl .div) => .bin fun x y => finite (x / y)
  | .inl (.inl .neg) => .un fun x => some (-x)
  | .inl (.inl .copy) => .un some
  | .inl (.inr .sqrt) => .un fun x => finite x.sqrt
  | .inl (.inr .floor) => .un fun x => some x.floor
  | .inl (.inr .ceil) => .un fun x => some x.ceil
  | .inl (.inr .exponent) => .un fun x =>
      if x == 0 then none else some (ratToFloat (x.frExp.2 - 1 : Int))
  | .inl (.inr .scaleB) => .bin fun x k => do
      let e ← k.toRat?
      guard (e.den == 1)
      finite (x.scaleB e.num)
  | .inr (.inr i) => floatMachine.indexOperation i
  | .inr (.inl (.draw s)) => .draw s

private def singleton (x : Float) : Bool := Id.run do
  let m : Mem Float := ⟨[vals [x, 0], vals [0.001], vals [0.1], blank 2, blank 1], 0⟩
  let some st := eval (withQueries functions) (fun _ _ => 0.25) automatic.body
    (Program.environment (b := 5) (![1, 1074, 1074] : Fin 3 → ℕ)) m | return false
  return st.store.readBlock 4 0 1 == some [x] && st.store.readBlock 3 0 2 == some [1, 0]

#guard singleton 0
#guard singleton (Float.ofBits 0x0000000000000001)
#guard singleton (Float.ofBits 0x8000000000000001)
#guard singleton (Float.ofBits 0x7fefffffffffffff)
#guard singleton (Float.ofBits 0xffefffffffffffff)

private def twoEigenvalues (x : Float) : Bool := Id.run do
  let m : Mem Float := ⟨[vals [x, 0, 0, 0, 0, 0, -x, 0], vals [0.01], vals [0.1],
    blank 8, blank 2], 0⟩
  let tape : Tape Float := fun i s =>
    if s == Stream.unif then 0.25 else Float.ofNat ((i * i + 3 * i + 5) % 13) / 7 - 0.5
  let some st := eval (withQueries functions) tape automatic.body
    (Program.environment (b := 5) (![2, 1074, 1074] : Fin 3 → ℕ)) m | return false
  let some [a, b] := st.store.readBlock 4 0 2 | return false
  let ordered := fun v w => (v / x - 1).abs < 0.01 && (w / x + 1).abs < 0.01
  return ordered a b || ordered b a

#guard twoEigenvalues ((1 : Float).scaleB 700)
#guard twoEigenvalues ((1 : Float).scaleB (-700))

end NLAlibTools.BinaryBisectionSmoke
