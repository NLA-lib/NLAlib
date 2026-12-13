/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import NLAlib.Ops.Profiles.RealKernels

/-!
# Elementary functions on real cells

The mathematical functions of IEEE 754-2019 Table 9.1 have exact real results on their stated
domains. Calls outside those domains fail. Integer parameters occupy integral-valued real cells.

## Main results

* `NLAlib.Ops.RealKernels.elementaryArithmetic` extends exact scalar arithmetic with these calls.
-/

@[expose] public section

namespace NLAlib.Ops.RealKernels

/-- Elementary scalar operations, each with its own positive price. -/
inductive ElementaryOp where
  /-- The real exp function. -/
  | exp
  /-- The real expm1 function. -/
  | expm1
  /-- The real log function. -/
  | log
  /-- The real logp1 function. -/
  | logp1
  /-- The real exp2 function. -/
  | exp2
  /-- The real exp2m1 function. -/
  | exp2m1
  /-- The real log2 function. -/
  | log2
  /-- The real log2p1 function. -/
  | log2p1
  /-- The real exp10 function. -/
  | exp10
  /-- The real exp10m1 function. -/
  | exp10m1
  /-- The real log10 function. -/
  | log10
  /-- The real log10p1 function. -/
  | log10p1
  /-- The real sin function. -/
  | sin
  /-- The real sinPi function. -/
  | sinPi
  /-- The real cos function. -/
  | cos
  /-- The real cosPi function. -/
  | cosPi
  /-- The real tan function. -/
  | tan
  /-- The real tanPi function. -/
  | tanPi
  /-- The real asin function. -/
  | asin
  /-- The real asinPi function. -/
  | asinPi
  /-- The real acos function. -/
  | acos
  /-- The real acosPi function. -/
  | acosPi
  /-- The real atan function. -/
  | atan
  /-- The real atanPi function. -/
  | atanPi
  /-- The real sinh function. -/
  | sinh
  /-- The real cosh function. -/
  | cosh
  /-- The real tanh function. -/
  | tanh
  /-- The real asinh function. -/
  | asinh
  /-- The real acosh function. -/
  | acosh
  /-- The real atanh function. -/
  | atanh
  /-- The real rSqrt function. -/
  | rSqrt
  /-- The real hypot function. -/
  | hypot
  /-- The real atan2 function. -/
  | atan2
  /-- The real atan2Pi function. -/
  | atan2Pi
  /-- The real powr function. -/
  | powr
  /-- The real pow function. -/
  | pow
  /-- The real pown function. -/
  | pown
  /-- The real compound function. -/
  | compound
  /-- The real rootn function. -/
  | rootn

/-- Reference result on the finite real domain of each function. -/
noncomputable def ElementaryOp.fn : ElementaryOp → BlockFn ℝ
  | .exp => (exponential 1).fn .exp
  | .expm1 => .un fun x => some (Real.exp x - 1)
  | .log => (logarithm 1).fn .log
  | .logp1 => .un fun x =>
      if -1 < x then some (Real.log (1 + x)) else none
  | .exp2 => .un fun x => some ((2 : ℝ) ^ x)
  | .exp2m1 => .un fun x => some ((2 : ℝ) ^ x - 1)
  | .log2 => .un fun x =>
      if 0 < x then some (Real.logb 2 x) else none
  | .log2p1 => .un fun x =>
      if -1 < x then some (Real.logb 2 (1 + x)) else none
  | .exp10 => .un fun x => some ((10 : ℝ) ^ x)
  | .exp10m1 => .un fun x => some ((10 : ℝ) ^ x - 1)
  | .log10 => .un fun x =>
      if 0 < x then some (Real.logb 10 x) else none
  | .log10p1 => .un fun x =>
      if -1 < x then some (Real.logb 10 (1 + x)) else none
  | .sin => .un fun x => some (Real.sin x)
  | .sinPi => .un fun x => some (Real.sin (Real.pi * x))
  | .cos => .un fun x => some (Real.cos x)
  | .cosPi => .un fun x => some (Real.cos (Real.pi * x))
  | .tan => .un fun x =>
      if Real.cos x ≠ 0 then some (Real.tan x) else none
  | .tanPi => .un fun x =>
      if Real.cos (Real.pi * x) ≠ 0 then some (Real.tan (Real.pi * x)) else none
  | .asin => .un fun x =>
      if |x| ≤ 1 then some (Real.arcsin x) else none
  | .asinPi => .un fun x =>
      if |x| ≤ 1 then some (Real.arcsin x / Real.pi) else none
  | .acos => .un fun x =>
      if |x| ≤ 1 then some (Real.arccos x) else none
  | .acosPi => .un fun x =>
      if |x| ≤ 1 then some (Real.arccos x / Real.pi) else none
  | .atan => .un fun x => some (Real.arctan x)
  | .atanPi => .un fun x => some (Real.arctan x / Real.pi)
  | .sinh => .un fun x => some (Real.sinh x)
  | .cosh => .un fun x => some (Real.cosh x)
  | .tanh => .un fun x => some (Real.tanh x)
  | .asinh => .un fun x => some (Real.arsinh x)
  | .acosh => .un fun x =>
      if 1 ≤ x then some (Real.arcosh x) else none
  | .atanh => .un fun x =>
      if |x| < 1 then some (Real.artanh x) else none
  | .rSqrt => .un fun x =>
      if 0 < x then some (1 / Real.sqrt x) else none
  | .hypot => .bin fun x y =>
      some (Real.sqrt (x ^ 2 + y ^ 2))
  | .atan2 => .bin fun y x =>
      if x ≠ 0 ∨ y ≠ 0 then some (Complex.arg ⟨x, y⟩) else none
  | .atan2Pi => .bin fun y x =>
      if x ≠ 0 ∨ y ≠ 0 then some (Complex.arg ⟨x, y⟩ / Real.pi) else none
  | .powr => .bin fun x y =>
      if 0 < x ∨ (x = 0 ∧ 0 < y) then some (x ^ y) else none
  | .pow => .bin fun x y =>
      if (0 ≤ x ∨ (⌊y⌋ : ℝ) = y) ∧ (x ≠ 0 ∨ 0 ≤ y) then
        some (if x < 0 then x ^ ⌊y⌋ else x ^ y)
      else none
  | .pown => .bin fun x n =>
      if (⌊n⌋ : ℝ) = n ∧ (x ≠ 0 ∨ 0 ≤ n) then some (x ^ ⌊n⌋) else none
  | .compound => .bin fun x n =>
      if (⌊n⌋ : ℝ) = n ∧ -1 ≤ x ∧ (x ≠ -1 ∨ 0 ≤ n) then some ((1 + x) ^ ⌊n⌋) else none
  | .rootn => .bin fun x n =>
      if (⌊n⌋ : ℝ) = n ∧ n ≠ 0 ∧ (0 ≤ x ∨ ⌊n⌋ % 2 = 1) ∧ (x ≠ 0 ∨ 0 < n) then
        some (if x < 0 then -((-x) ^ (1 / n)) else x ^ (1 / n))
      else none

/-- Exact real arithmetic extended by scalar elementary functions with supplied call prices. -/
noncomputable def elementaryArithmetic (price : ElementaryOp → ℕ+) :=
  (scalar exactMachine).sum ({
    fn := ElementaryOp.fn
    signature := fun o => ⟨(o.fn.inLens []).map (fun _ => .cell), [.cell]⟩
    work := fun o _ => price o
    workspace := fun _ _ => 0 } : Family ElementaryOp)

/-- Rounding of elementary results at unit roundoff $u$ with unbounded exponents. -/
structure ElementaryRounding (u : ℝ) where
  /-- Stored result of rounding an exact function value. -/
  round : ℝ → ℝ
  /-- Nonnegative relative allowance. -/
  nonneg : 0 ≤ u
  /-- Relative error for every real target. -/
  relative : ∀ t, |round t - t| ≤ u * |t|

/-- Relative accuracy at an exact zero forces the stored result to be zero. -/
theorem ElementaryRounding.round_zero {u : ℝ} (R : ElementaryRounding u) : R.round 0 = 0 := by
  simpa using R.relative 0

/-- Evaluate the reference function at its stored operands and round its single real result. -/
noncomputable def ElementaryOp.roundedFn (o : ElementaryOp) {u : ℝ}
    (R : ElementaryRounding u) : BlockFn ℝ :=
  { o.fn with fn := fun d tape xs => do
      let [[t]] ← o.fn.fn d tape xs | none
      return [[R.round t]] }

/-- A defined reference result yields a successful rounded call at the same stored inputs. -/
theorem ElementaryOp.exists_roundedFn (o : ElementaryOp) {u : ℝ}
    (R : ElementaryRounding u) {d : List ℕ} {tape : List ℝ} {xs : List (List ℝ)} {t : ℝ}
    (h : o.fn.fn d tape xs = some [[t]]) :
    ∃ z, (o.roundedFn R).fn d tape xs = some [[z]] ∧ |z - t| ≤ u * |t| := by
  exact ⟨R.round t, by simp [ElementaryOp.roundedFn, h], R.relative t⟩

/-- A zero reference result remains zero. -/
theorem ElementaryOp.roundedFn_of_zero (o : ElementaryOp) {u : ℝ}
    (R : ElementaryRounding u) {d : List ℕ} {tape : List ℝ} {xs : List (List ℝ)}
    (h : o.fn.fn d tape xs = some [[0]]) :
    (o.roundedFn R).fn d tape xs = some [[0]] := by
  simp [ElementaryOp.roundedFn, h, R.round_zero]

/-- Relative scalar arithmetic with the same unit roundoff for all defined elementary results.
Each elementary operation retains its own call price. -/
noncomputable def relativeElementaryArithmetic {u : ℝ}
    (M : Machine ℝ) (_hM : StdModel u id M) (R : ElementaryRounding u)
    (price : ElementaryOp → ℕ+) :=
  (scalar M).sum ({
    fn := fun o => o.roundedFn R
    signature := fun o => ⟨(o.fn.inLens []).map (fun _ => .cell), [.cell]⟩
    work := fun o _ => price o
    workspace := fun _ _ => 0 } : Family ElementaryOp)

end NLAlib.Ops.RealKernels
