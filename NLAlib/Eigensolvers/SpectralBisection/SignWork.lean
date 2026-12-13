/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Sign.Alg
public import NLAlib.Ops.Profiles.DenseWeight
public import Mathlib.Tactic.Ring

/-!
# Weighted matrix work of the capped sign iteration

The scalar estimator weights each actual matrix call before combining alternative branches.
Scalar operations and queries retain their separate canonical counts.

## Main results

* `NLAlib.SpectralBisection.sign_kernelWork_le` bounds the square and multiplication separately.
* `NLAlib.SpectralBisection.sign_matrixWork_le` bounds them under a joint price.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

variable (price : MatrixOp → ℕ → ℕ)

local notation "mw" => Dense.matrixWeight (fun o ds => price o (List.foldr max 0 ds))
local notation "qz" => (fun (_ : CmpTst ⊕ IdxTst) (_ : List ℕ) => 0)

private theorem test_work (k : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.test (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      Sign.cachedSquare) ([k] ++ offs) ≤ price .hermitianSquare k := by
  calc
    _ ≤ price .hermitianSquare k + 0 := Nat.add_le_add ?_
      (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))
    _ = _ := Nat.add_zero _
  change price .hermitianSquare (max k 0) ≤ price .hermitianSquare k
  simp

private theorem step_work (k : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.step (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      (Has.inj MatrixOp.mul)) ([k] ++ offs) ≤ price .mul k := by
  calc
    _ ≤ 0 + (0 + (price .mul k + 0)) := Nat.add_le_add
      (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))
      (Nat.add_le_add (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))
        (Nat.add_le_add ?_ (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))))
    _ = _ := by omega
  change price .mul (max k (max k (max k 0))) ≤ price .mul k
  simp

private theorem round_work (k : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.round (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      Sign.cachedSquare (Has.inj MatrixOp.mul))
      ([k] ++ offs) ≤ (price .mul k + price .hermitianSquare k) := by
  calc
    _ ≤ price .mul k + price .hermitianSquare k := by
      apply Nat.add_le_add
      · apply stmtWeightedCost_frame_le (d := [k])
        · simp [IExp.evalList, IExp.eval]
        · exact fun os => step_work price k os
      · apply stmtWeightedCost_frame_le (d := [k])
        · simp [IExp.evalList, IExp.eval]
        · exact fun os => test_work price k os
    _ = _ := by omega

private theorem loop_work (k cap : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.loop (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      Sign.cachedSquare (Has.inj MatrixOp.mul))
      ([k, cap] ++ offs) ≤ cap * ((price .mul k + price .hermitianSquare k)) := by
  calc
    _ ≤ (∑ i ∈ Finset.range cap, (price .mul k + price .hermitianSquare k)) + 0 := by
      apply Nat.add_le_add
      · apply Finset.sum_le_sum
        intro i hi
        simp only [IExp.evalList_nil, Option.map_some, Option.getD_some, Nat.zero_add]
        apply stmtWeightedCost_frame_le (d := [k])
        · simp [IExp.evalList, IExp.eval]
        · exact fun os => round_work price k os
      · simp [stmtWeightedCost]
    _ = _ := by simp

private theorem start_work (k cap : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.start (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      Sign.cachedSquare (Has.inj MatrixOp.mul))
      ([k, cap] ++ offs) ≤ ((cap + 1) * price .hermitianSquare k + cap * price .mul k) := by
  calc
    _ ≤ price .hermitianSquare k + cap * ((price .mul k + price .hermitianSquare k)) := by
      apply Nat.add_le_add
      · apply stmtWeightedCost_frame_le (d := [k])
        · simp [IExp.evalList, IExp.eval]
        · exact fun os => test_work price k os
      · apply stmtWeightedCost_frame_le (d := [k, cap])
        · simp [IExp.evalList, IExp.eval]
        · exact fun os => loop_work price k cap os
    _ = _ := by ring

private theorem initialized_work (k cap : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.initialized (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      Sign.cachedSquare (Has.inj MatrixOp.mul))
      ([k, cap] ++ offs) ≤ ((cap + 1) * price .hermitianSquare k + cap * price .mul k) := by
  calc
    _ ≤ 0 + (0 + (0 + ((cap + 1) * price .hermitianSquare k + cap * price .mul k))) := by
      apply Nat.add_le_add (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))
      apply Nat.add_le_add (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))
      apply Nat.add_le_add (le_of_eq (stmtWeightedCost_matrix_zero_of_allOps _ _ (by rfl) _))
      apply stmtWeightedCost_frame_le (d := [k, cap])
      · simp [IExp.evalList, IExp.eval]
      · exact fun os => start_work price k cap os
    _ = _ := by omega

/-- At order $k$, each round uses one ordinary multiplication and one Hermitian square.
The initial stopping test adds one square. Each call is charged its own price at order $k$. -/
theorem sign_kernelWork_le (k cap : ℕ) (offs : List ℕ) :
    stmtWeightedCost mw qz (Sign.program (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst)
      Sign.cachedSquare (Has.inj MatrixOp.mul))
      ([k, cap] ++ offs) ≤ ((cap + 1) * price .hermitianSquare k + cap * price .mul k) := by
  apply stmtWeightedCost_frame_le (d := [k, cap])
  · simp [IExp.evalList, IExp.eval]
  · exact fun os => initialized_work price k cap os

/-- A joint envelope for multiplication and Hermitian square gives the combined sign-work bound. -/
theorem sign_matrixWork_le (T : ℕ → ℕ) (k cap : ℕ) (offs : List ℕ) :
    stmtWeightedCost (Dense.matrixWeight (MatrixOp.dimensionWeight T)) qz
      (Sign.program (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst) Sign.cachedSquare
        (Has.inj MatrixOp.mul)) ([k, cap] ++ offs) ≤ (2 * cap + 1) * T k :=
  (sign_kernelWork_le (fun _ => T) k cap offs).trans_eq (by ring)

end NLAlib.SpectralBisection
