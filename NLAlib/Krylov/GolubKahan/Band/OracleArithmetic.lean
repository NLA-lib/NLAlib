/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.GolubKahan.Band.OracleCGS2

/-!
# Local arithmetic for block Golub–Kahan

Each extension performs two classical sweeps against the retained columns.
The static bound includes normalization even when a column is deflated.

## Main results

* `NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2.arithmetic` prices the linked driver.
-/

@[expose] public section

namespace NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2

open Ops BlasBatches NLAlib.CGS2 Krylov.Lanczos.Reorth

local notation "work" => Count.lift (Price.vectorArithmetic Price.scalarFlops :
  Price Sampled CmpTst ℕ)

/-- Arithmetic of a two-pass block extension with `s` previous columns. -/
def extensionWork (n s b : ℕ) :=
  ∑ i ∈ Finset.range b, ((8 * n + 3) * (s + i) + 5 * n + 3)

private theorem guard_price (n : ℕ) :
    work (n • Count.one (Has.inj (ScalarOp.lit 0)) [] ⊔
      (Count.one (Has.inj Blas1Op.copy) [n] + Count.one (Has.inj Blas1Op.scal) [n] +
        Count.one (Has.inj ScalarOp.copy) [])) = n := by
  apply le_antisymm
  · refine (Count.lift_mono _ (sup_le le_self_add le_add_self)).trans ?_
    simp [Price.lift_one, Has.inj, Price.vectorArithmetic, Has.proj]
  · refine le_trans ?_ (Count.lift_mono _ le_sup_right)
    simp [Price.lift_one, Has.inj, Price.vectorArithmetic, Has.proj]

private theorem extension_price (n s b x y u v c : ℕ) :
    work (stmtCost (cgs2Extend (Op := Sampled) (Tst := CmpTst) 0) [n, s, b, x, y, u, v, c]) =
      extensionWork n s b := by
  rw [stmtCost_cgs2Extend, cgs2ExtendCount, map_sum, extensionWork]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cgs2ExtendColumnCount, cgsPassCount, map_add, map_nsmul, guard_price,
    Price.lift_one, Price.lift_test]
  simp [Has.inj, Price.vectorArithmetic, Has.proj]
  ring

/-- One initialization and one extension on each side per iteration. -/
theorem arithmetic (p : Prices) (draw stream m n b q : ℕ) :
    (algorithm p draw stream).BoundedBy ![m, n, b, q]
      ((work).comp Count.original)
      (extensionWork n 0 b + ∑ j ∈ Finset.range q,
        (extensionWork m (j * b) b + extensionWork n ((j + 1) * b) b)) := by
  apply Algorithm.boundedBy_original
  change work (stmtCost (routine stream).body [m, n, b, q, 0, 0, 0, 0, 0]) ≤ _
  have extend : table (Has.inj OrthOp.extend) = .inl (cgs2ExtendRoutine 0).impl := rfl
  have draws : table (Has.inj (SampleOp.draw stream)) = .inr (Has.inj (SampleOp.draw stream)) := rfl
  have calls (o : BatchedOperatorOp) : table (Has.inj o) = .inr (Has.inj o) := rfl
  simp [routine, solve, routineWith, solveWith, stepWith, batch, sampleRoutine, sampleVector,
    Routine.link, Stmt.link, extend, draws, calls, cgs2ExtendRoutine, extendRoutine, Routine.impl,
    routineNF, stmtCost, useCost, Impl.Fits, extension_price, map_sum, Price.lift_one]
  simp [Has.inj, Price.vectorArithmetic, Has.proj]

end NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2
