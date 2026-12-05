/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.TrsmRoundedExample
public import NLAlibTools.Fortran.TrsmFactorSolve

/-!
# A rounded factor-and-solve run with a three-cycle of pivots

Two padded physical RHS columns undergo eighth-grid LU and scalar substitution. The direct
and transposed solves use different permutation orders. The factorization range is verified
at unit roundoff one eighth and the solve range at one third.

## Main results

* `rounded_solve` instantiates the end-to-end residual bound on the ordinary caller buffers.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve.EighthExample

open Ops LuRuntime RoundedRun

local notation "w" => fun (x : ℚ) => some (Value.real x)

/-- A three-by-three physical matrix at offset one and stride four, with pivot offset one. -/
def layout : RoundedRun.Call 3 3 where
  lda := 4
  offA := 1
  offP := 1
  aStore := [some (.int 91), w 1, w 3, w 2, none,
    w 1, w 1, w 0, some (.int 92), w 1, w 2, w 0, none]
  pStore := [some (.int 93), none, none, none, some (.int 94)]
  sf := 1
  pos := 7
  hld := by decide
  ha := by decide
  hp := by decide
  hint := by decide
  hsf := by decide

/-- Two columns at offset two and stride five, with arbitrary padding at both ends. -/
def rhs (flag : Char) : RightHandSides 3 2 where
  trans := flag
  ldb := 5
  offB := 2
  bStore := [some (.int 95), none, w 1, w 2, w 3, some (.int 96),
    none, w 4, w (-3), w 1, some (.int 97)]
  hldb := by decide
  hb := by decide

/-- The factorization record uses the physical pivot search and rounded memory operations. -/
def factor := referenceFactorization layout input (some (.int (-17))) eighthOps

open scoped Matrix

private instance (u x y : ℚ) : Decidable (RoundWithin u x y) := by
  unfold RoundWithin
  infer_instance

private instance (u sf p c : ℚ) : Decidable (eighthOps.MultiplierRange u sf p c) := by
  unfold RoundedOps.MultiplierRange
  split <;> infer_instance

private instance (u b l r : ℚ) : Decidable (eighthOps.UpdateRange u b l r) := by
  unfold RoundedOps.UpdateRange
  infer_instance

set_option maxRecDepth 30000 in
private theorem factor_range : InRange eighthOps (1/8) layout factor.pick factor.start := by
  intro k
  constructor
  · intro i hi _
    fin_cases k <;> fin_cases i <;> first | omega | decide +kernel
  · intro i j hi hj
    fin_cases k <;> fin_cases i <;> fin_cases j <;> first | omega | decide +kernel

set_option maxRecDepth 30000 in
private theorem factor_result :
    factor.finish.a = packed ∧ factor.order = permutation ∧ factor.finish.info = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · suffices h : ∀ i j, factor.finish.a i j = packed i j from Matrix.ext h
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · apply Equiv.ext
    exact of_decide_eq_true (p := ∀ i, factor.order i = permutation i) (by decide +kernel)
  · decide +kernel

/-- Every valid real transpose flag yields a successful physical solve satisfying the
componentwise residual bound. Both the factorization and triangular arithmetic ranges are
discharged for these stored data and the actual rounded intermediates. -/
theorem rounded_solve (flag : Char) (hf : flag.toUpper = 'N' ∨ flag.toUpper = 'T' ∨
    flag.toUpper = 'C') (τ : Tape Value) :
    ∃ μ ν, referenceFactorSolve layout (some (.int (-17))) eighthOps (rhs flag)
      (some (.int (-23))) τ machine = some (μ,ν) ∧
      SolveOutput factor (1/8) (rhs flag) right (Simple.passes machine factor.finish.a)
        (fun _ => substitutionAllowance 3 (1/3)) μ ν := by
  have ha : layout.Holds input := by unfold Call.Holds; decide +kernel
  have hB : (rhs flag).Holds right := by
    change (rhs 'N').Holds right
    unfold RightHandSides.Holds
    decide +kernel
  apply reference_solve_residual layout input _ eighthOps (rhs flag) right _ τ machine
    (1/8) (1/3) ha (by norm_num) (by norm_num) (by norm_num) hB factor_range factor_result.2.2 hf
  · intro _ _
    change max 34 (max 4 5) ≤ maxInteger
    decide
  · change SolveRange _ factor.order (Simple.passes machine factor.finish.a)
      (fun k b => Simple.InRange machine (1/3) k (k.factor factor.finish.a) b) right
    rw [factor_result.1, factor_result.2.1]
    exact solve_range _

end NLAlib.Fortran.Lu.Solve.EighthExample
