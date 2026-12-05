/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.BlasSubstitutionAccuracy
public import NLAlibTools.Fortran.LuRoundedExample
public import NLAlib.Ops.Tools.Machines
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Arithmetic range of a two-column rounded substitution

The three-row example has a pivot cycle. It exercises both call orders with the same
packed LU and RHS. The fixed eighth grid satisfies a relative error allowance of one third
on the encountered triangular-solve operands.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve.EighthExample

open Ops LuRuntime

/-- A fixed eighth grid applied separately at scalar multiplication, subtraction and division. -/
def machine : Machine ℚ :=
  { Tools.ratMachine with
    mul := fun x y => eighth (x * y)
    sub := fun x y => eighth (x - y)
    div := fun x y => eighth (x / y) }

/-- The original three-equation system. -/
def input : Rect 3 3 := !![1,1,1; 3,1,2; 2,0,0]

/-- The packed result of eighth-grid LU with safe minimum one. -/
def packed : Rect 3 3 := !![3,1,2; 3/4,-3/4,-3/2; 3/8,-7/8,-1]

/-- Two independent right-hand sides stored by column. -/
def right : Rect 3 2 := !![1,4; 2,-3; 3,1]

/-- Physical row order after the successive exchanges of rows 1 and 2, then rows 2 and 3. -/
def permutation : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

private instance (v a z : ℚ) : Decidable (RoundWithin v a z) :=
  inferInstanceAs (Decidable (|z - a| ≤ v * |a|))

private instance (v : ℚ) (unit : Bool) (A : Nat → Nat → ℚ) (W : Nat → ℚ) (i : Nat) :
    Decidable (Simple.RowRange machine v unit A W i) := by
  have h : Simple.RowRange machine v unit A W i ↔ _ :=
    ⟨fun t => And.intro t.step t.quotient, fun t => ⟨t.1, t.2⟩⟩
  exact decidable_of_iff _ h.symm

private instance (v : ℚ) (k : TriKind) (T : Rect 3 3) (B : Rect 3 2) :
    Decidable (Simple.InRange machine v k T B) := by unfold Simple.InRange; infer_instance

set_option maxRecDepth 20000 in
/-- All encountered products, subtractions and non-unit divisions, including the second
solve's intermediate input, satisfy the standard model in either call order. -/
theorem solve_range (normal : Bool) :
    SolveRange normal permutation (fun k => Simple.action machine k (k.factor packed))
      (fun k b => Simple.InRange machine (1/3) k (k.factor packed) b) right := by
  cases normal <;> simp only [SolveRange, OfNat.ofNat_ne_zero, or_self, Bool.false_eq_true,
    if_false, if_true] <;> decide +kernel

end NLAlib.Fortran.Lu.Solve.EighthExample
