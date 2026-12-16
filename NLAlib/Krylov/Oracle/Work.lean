/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Solvers

/-!
# Local arithmetic in batched Krylov solvers

Scalar arithmetic, vector operations and small spectral kernels use the
same prices as the low-rank routines. Matrix access is counted separately.

## Main results

* `NLAlib.Krylov.OracleSolvers.fom_localWork` charges one projected solve.
* `NLAlib.Krylov.OracleSolvers.blockCG_localWork` charges two small solves per step.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Ops Ops.RealKernels SpectralKernels

variable (sv : ℕ → ℕ → ℕ)

/-- Static local arithmetic budget under the spectral kernel price schedule. -/
theorem fom_localWork (n k b x : ℕ) :
    localWork sv (stmtCost fom.body [n, k, b, x]) =
      Arnoldi.basisWork n k + inverseWork sv k k + 2 * k * n * k + 4 * k * n + 2 * k * k := by
  simp [fom, stmtCost, useCost, price_one,
    transpose, (Arnoldi.basis_resources sv n k b 0 0).1,
    (pseudoinverse_resources sv k k 0 0).1]
  simp [Has.inj, arithmeticPrice, gemmWork]
  ring

/-- Static local arithmetic budget under the spectral kernel price schedule. -/
theorem blockCG_localWork (n l k b x : ℕ) :
    localWork sv (stmtCost blockCG.body [n, l, k, b, x]) =
      1 + 2 * n * l ^ 2 + k * (2 * inverseWork sv l l + 10 * n * l ^ 2 +
        4 * l ^ 3 + 6 * n * l) := by
  simp [blockCG, stmtCost, useCost, price_one, map_sum, -Finset.sum_const,
    transpose, clear, blockUpdate, (pseudoinverse_resources sv l l 0 0).1]
  simp [Has.inj, arithmeticPrice, gemmWork]
  ring


local notation "unitCost" o:max =>
  Count.one (Has.inj (o : ScalarOp) : DenseSpectralOracleOp) [] (Tst := CmpTst)

private theorem div_price :
    localWork sv (unitCost ScalarOp.div ⊔ unitCost (ScalarOp.lit 0)) = 1 := by
  have he : unitCost ScalarOp.div ⊔ unitCost (ScalarOp.lit 0) =
      unitCost ScalarOp.div + unitCost (ScalarOp.lit 0) := by
    classical
    ext i
    simp only [Finsupp.sup_apply, Finsupp.add_apply, Count.one, Finsupp.single_apply]
    split_ifs with h h'
    · exact False.elim (by cases h.trans h'.symm)
    all_goals simp
  rw [he, map_add]
  simp [price_one, Has.inj, arithmeticPrice]

private theorem pair_price :
    localWork sv ((unitCost ScalarOp.div + unitCost ScalarOp.div) ⊔
      (unitCost (ScalarOp.lit 1) + unitCost (ScalarOp.lit 0))) = 2 := by
  have he : (unitCost ScalarOp.div + unitCost ScalarOp.div) ⊔
      (unitCost (ScalarOp.lit 1) + unitCost (ScalarOp.lit 0)) =
      (unitCost ScalarOp.div + unitCost ScalarOp.div) +
      (unitCost (ScalarOp.lit 1) + unitCost (ScalarOp.lit 0)) := by
    classical
    ext i
    simp only [Finsupp.sup_apply, Finsupp.add_apply, Count.one, Finsupp.single_apply]
    split_ifs with h h' h''
    all_goals simp <;> subst i <;> simp [Has.inj] at *
  rw [he]
  simp [price_one, Has.inj, arithmeticPrice]

private theorem price_lit (q : ℚ) :
    arithmeticPrice sv (.inl (Has.inj (ScalarOp.lit q))) [] = 0 := rfl

private theorem price_copy :
    arithmeticPrice sv (.inl (Has.inj ScalarOp.copy)) [] = 0 := rfl

private theorem price_add :
    arithmeticPrice sv (.inl (Has.inj ScalarOp.add)) [] = 1 := rfl

private theorem price_neg :
    arithmeticPrice sv (.inl (Has.inj ScalarOp.neg)) [] = 1 := rfl

private theorem price_mul :
    arithmeticPrice sv (.inl (Has.inj ScalarOp.mul)) [] = 1 := rfl

private theorem price_sqrt :
    arithmeticPrice sv (.inl (Has.inj ScalarOp.sqrt)) [] = 1 := rfl

private theorem price_scalV (n : ℕ) :
    arithmeticPrice sv (.inl (Has.inj Blas1Op.scal)) [n] = n := rfl

private theorem price_dotV (n : ℕ) :
    arithmeticPrice sv (.inl (Has.inj Blas1Op.dot)) [n] = 2 * n := rfl

private theorem price_axpyV (n : ℕ) :
    arithmeticPrice sv (.inl (Has.inj Blas1Op.axpy)) [n] = 2 * n := rfl

private theorem price_copyV (n : ℕ) :
    arithmeticPrice sv (.inl (Has.inj Blas1Op.copy)) [n] = 0 := rfl

private theorem price_forward (n : ℕ) :
    arithmeticPrice sv (.inl (Has.inj BatchedOperatorOp.forward)) [n] = 0 := rfl

private theorem price_adjoint (n : ℕ) :
    arithmeticPrice sv (.inl (Has.inj BatchedOperatorOp.adjoint)) [n] = 0 := rfl

private theorem zeroTest (idx : List ℕ) :
    localWork sv (testCost (Has.inj CmpTst.isPos) [] idx) = 0 := by
  simp [testCost, price_test]

/-- Static local arithmetic budget under the spectral kernel price schedule. -/
theorem lsqr_localWork (m n k b x : ℕ) :
    localWork sv (stmtCost lsqr.body [m, n, k, b, x]) =
      3 * (m + n) + 2 + k * (5 * m + 9 * n + 18) := by
  simp [lsqr, stmtCost, useCost, price_one, map_sum, -Finset.sum_const,
    div_price, pair_price,
    clear, normalizeVector, rotate, quotient, bidiagonal, qrUpdate,
    zeroTest, price_lit, price_copy, price_add, price_neg, price_mul,
    price_sqrt, price_scalV, price_dotV, price_axpyV, price_copyV, price_forward, price_adjoint]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

-- Simplify the two nested rotations and three guarded divisions inside the loop.
set_option maxHeartbeats 550000 in
/-- Static local arithmetic budget under the spectral kernel price schedule. -/
theorem lsmr_localWork (m n k b x : ℕ) :
    localWork sv (stmtCost lsmr.body [m, n, k, b, x]) =
      3 * (m + n) + 3 + k * (5 * m + 11 * n + 31) := by
  simp [lsmr, stmtCost, useCost, price_one, map_sum, -Finset.sum_const,
    div_price, pair_price,
    clear, normalizeVector, rotate, quotient, bidiagonal, mrUpdate,
    zeroTest, price_lit, price_copy, price_add, price_neg, price_mul,
    price_sqrt, price_scalV, price_dotV, price_axpyV, price_copyV, price_forward, price_adjoint]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

-- Expand the guarded Lanczos normalization and the two previous rotations.
set_option maxHeartbeats 550000 in
/-- Static local arithmetic budget under the spectral kernel price schedule. -/
theorem minres_localWork (n k b x : ℕ) :
    localWork sv (stmtCost minres.body [n, k, b, x]) =
      3 * n + 1 + k * (17 * n + 24) := by
  simp [minres, stmtCost, useCost, price_one, map_sum, -Finset.sum_const,
    div_price, pair_price,
    clear, normalizeVector, rotate, quotient, symUpdate,
    zeroTest, price_lit, price_copy, price_add, price_neg, price_mul,
    price_sqrt, price_scalV, price_dotV, price_axpyV, price_copyV, price_forward]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

end NLAlib.Krylov.OracleSolvers
