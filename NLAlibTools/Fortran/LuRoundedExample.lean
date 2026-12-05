/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedPhysical

/-!
# A complete rounded rectangular LAPACK LU run

A fixed grid of width one eighth makes the rounded reciprocal and the rounded scalar
division observable. The second pivot exchanges previously stored multipliers.
The full rectangular array, its stride padding, both pivots and INFO are compared
after normal execution of the generated native routine.
-/

@[expose] public section

namespace NLAlib.Fortran.LuRuntime

open Ops Lu

/-- Round to a nearest multiple of one eighth, with ties rounded upward. Used only
on the explicit fixture below; the relative error model is range dependent. -/
def eighth (x : ℚ) : ℚ := (((8 * x + 1 / 2).floor : Int) : ℚ) / 8

/-- Rounded divisions, scale products, and fused rank-one entry updates for the fixture. -/
def eighthOps : RoundedOps :=
  ⟨fun x y => eighth (x / y), fun a x => eighth (a * x), fun b l r => eighth (b - l * r)⟩

/-- Input matrix with columns (1,3,2) and (1,1,0) at leading dimension four. -/
def eighthInput : Mem Value :=
  ⟨[[some (.int 3)], [some (.int 2)], [none, some (.real 1), some (.real 3), some (.real 2),
    none, some (.real 1), some (.real 1), some (.real 0), none], [some (.int 4)],
    [none, none, none, none], [none]], 0⟩

/-- Packed result with the rounded reciprocal 3/8 and rounded final quotient -7/8.
Both padding buffers have the same inactive words as at entry. -/
def eighthOutput : Mem Value :=
  ⟨[[some (.int 3)], [some (.int 2)], [none, some (.real 3), some (.real (3 / 4)),
    some (.real (3 / 8)), none, some (.real 1), some (.real (-3 / 4)), some (.real (-7 / 8)),
    none], [some (.int 4)], [none, some (.int 2), some (.int 3), none], [some (.int 0)]], 0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
-- Reduction follows both native loops, the external views and exact rational rounding.
/-- Two pivot exchanges and two different division paths through the complete generated
DGETF2 routine. The final packed array exhibits rounding in both branches. -/
theorem dgetf2_rounded_eighth :
    let f := exactLuFunctions 1
    let I := roundedInterp eighthOps f (roundedCalls eighthOps f (fun _ _ _ _ _ => none))
    let env := Env.frame [7, 2] [(0,0), (1,0), (2,1), (3,0), (4,1), (5,0)]
    eval I (fun _ _ => .int 0) dgetf2.routine.body env eighthInput = some eighthOutput := by
  cbv

/-- All the nonempty updates in the example meet the relative error contracts with
u=1/8. The rounded reciprocal is shared by the two first-column entries. -/
theorem dgetf2_eighth_range :
    eighthOps.MultiplierRange (1 / 8) 1 3 1 ∧
    eighthOps.MultiplierRange (1 / 8) 1 3 2 ∧
    eighthOps.MultiplierRange (1 / 8) 1 (-3 / 4) (5 / 8) ∧
    eighthOps.UpdateRange (1 / 8) 1 (3 / 8) 1 ∧
    eighthOps.UpdateRange (1 / 8) 0 (3 / 4) 1 := by
  norm_num [RoundedOps.MultiplierRange, RoundedOps.UpdateRange, RoundWithin, eighthOps, eighth]
  cbv

end NLAlib.Fortran.LuRuntime
