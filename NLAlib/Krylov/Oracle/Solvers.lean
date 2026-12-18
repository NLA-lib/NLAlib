/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Arnoldi.GMRES
public import NLAlib.Krylov.Arnoldi.Resources

/-!
# Fixed-step Krylov solvers with batched oracle access

All starts are zero. The rectangular solvers use the same Golub–Kahan
bidiagonalization and different rotations. MINRES uses the symmetric Lanczos
recurrence. The short recurrences use only scalar and vector arithmetic.
The full orthogonalization and block methods solve small systems by pseudoinverse.

## Main results

* `NLAlib.Krylov.OracleSolvers.fom` and `NLAlib.Krylov.OracleSolvers.blockCG`.
* `NLAlib.Krylov.OracleSolvers.minres` retains two preceding directions.
* `NLAlib.Krylov.OracleSolvers.lsqr` and `NLAlib.Krylov.OracleSolvers.lsmr`.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Ops Ops.RealKernels SpectralKernels

local notation "Op" => DenseSpectralOracleOp
local notation "Step" => Stmt Op CmpTst
local notation "Solver" => Routine Op CmpTst

/-- Full orthogonalization with a minimum-norm projected solve at singularity. -/
def fom : Solver :=
  routine% [n, k] (B : n) → (X : n) {
    let V ← alloc (k + 1) * n;
    let Y ← alloc k * n;
    let T ← alloc k * n;
    let G ← alloc k * k;
    let Z ← alloc k * k;
    let D ← alloc k;
    let C ← alloc k;
    run Arnoldi.basis [n, k] (B, V, Y);
    run transpose [n, k] (V, T);
    call (Has.inj ProductOp.mul) [k, n, k] (T, Y) → (G);
    run pseudoinverse [k, k] (G, Z);
    call (Has.inj ProductOp.mul) [k, n, 1] (T, B) → (D);
    call (Has.inj ProductOp.mul) [k, k, 1] (Z, D) → (C);
    call (Has.inj ProductOp.mul) [n, k, 1] (V, C) → (X)
  }

/-- Fill a vector with zeros. -/
def clear : Step := ops% [n] (X) → () {
  for i < n {
    call (Has.inj (ScalarOp.lit 0)) [] () → (X[i])
  }
}

/-- Normalize a nonzero vector and return its original norm. -/
def normalizeVector : Step := ops% [n] (V, a) → () {
  call (Has.inj Blas1Op.dot) [n] (V, V) → (a);
  call (Has.inj ScalarOp.sqrt) [] (a) → (a);
  if (Has.inj CmpTst.isPos) [] (a) {
    call (Has.inj Blas1Op.scal) [n] (a, V) → (V)
  } else { skip }
}

-- The denominators below are norms or products of norms.
/-- Divide by a positive norm, returning zero at breakdown. -/
def quotient : Step := ops% [] (a, b, x) → () {
  if (Has.inj CmpTst.isPos) [] (b) {
    call (Has.inj ScalarOp.div) [] (a, b) → (x)
  } else {
    call (Has.inj (ScalarOp.lit 0)) [] () → (x)
  }
}

/-- Compute a real plane rotation and its nonnegative pivot. -/
def rotate : Step := ops% [] (a, b, c, s, r, t) → () {
  call (Has.inj ScalarOp.mul) [] (a, a) → (r);
  call (Has.inj ScalarOp.mul) [] (b, b) → (t);
  call (Has.inj ScalarOp.add) [] (r, t) → (r);
  call (Has.inj ScalarOp.sqrt) [] (r) → (r);
  if (Has.inj CmpTst.isPos) [] (r) {
    call (Has.inj ScalarOp.div) [] (a, r) → (c);
    call (Has.inj ScalarOp.div) [] (b, r) → (s)
  } else {
    call (Has.inj (ScalarOp.lit 1)) [] () → (c);
    call (Has.inj (ScalarOp.lit 0)) [] () → (s)
  }
}

/-- Update the block iterate, residual, search block and residual Gram matrix. -/
def blockUpdate : Step :=
  ops% [n, l] (X, R, P, Q, G, T, S, Z, D, W, a, b) → () {
    run transpose [n, l] (P, T);
    call (Has.inj ProductOp.mul) [l, n, l] (T, Q) → (S);
    run pseudoinverse [l, l] (S, Z);
    call (Has.inj ProductOp.mul) [l, l, l] (Z, G) → (D);
    call (Has.inj ProductOp.mul) [n, l, l] (P, D) → (W);
    call (Has.inj Blas1Op.axpy) [n * l] (a, W, X) → (X);
    call (Has.inj ProductOp.mul) [n, l, l] (Q, D) → (W);
    call (Has.inj Blas1Op.axpy) [n * l] (b, W, R) → (R);
    run transpose [n, l] (R, T);
    call (Has.inj ProductOp.mul) [l, n, l] (T, R) → (S);
    run pseudoinverse [l, l] (G, Z);
    call (Has.inj ProductOp.mul) [l, l, l] (Z, S) → (D);
    call (Has.inj Blas1Op.copy) [l * l] (S) → (G);
    call (Has.inj ProductOp.mul) [n, l, l] (P, D) → (W);
    call (Has.inj Blas1Op.copy) [n * l] (R) → (P);
    call (Has.inj Blas1Op.axpy) [n * l] (a, W, P) → (P)
  }

/-- Block CG for an SPD operator, using pseudoinverses of the small Gram matrices. -/
def blockCG : Solver :=
  routine% [n, l, k] (B : n * l) → (X : n * l) {
    let P ← alloc n * l;
    let R ← alloc n * l;
    let Q ← alloc n * l;
    let T ← alloc n * l;
    let W ← alloc n * l;
    let G ← alloc l * l;
    let S ← alloc l * l;
    let Z ← alloc l * l;
    let D ← alloc l * l;
    let a ← alloc 1;
    let b ← alloc 1;
    call (Has.inj (ScalarOp.lit 1)) [] () → (a);
    call (Has.inj ScalarOp.neg) [] (a) → (b);
    run clear [n * l] (X);
    call (Has.inj Blas1Op.copy) [n * l] (B) → (R);
    call (Has.inj Blas1Op.copy) [n * l] (B) → (P);
    run transpose [n, l] (R, T);
    call (Has.inj ProductOp.mul) [l, n, l] (T, R) → (G);
    for j < k {
      call (Has.inj BatchedOperatorOp.forward) [l] (P) → (Q);
      run blockUpdate [n, l] (X, R, P, Q, G, T, S, Z, D, W, a, b)
    }
  }

/-- Advance the left and right Golub–Kahan vectors by one pair of products. -/
def bidiagonal : Step :=
  ops% [m, n] (U, V, W, Z, a, b, t) → () {
    call (Has.inj BatchedOperatorOp.forward) [1] (V) → (W);
    call (Has.inj ScalarOp.neg) [] (a) → (t);
    call (Has.inj Blas1Op.axpy) [m] (t, U, W) → (W);
    call (Has.inj Blas1Op.copy) [m] (W) → (U);
    run normalizeVector [m] (U, b);
    call (Has.inj BatchedOperatorOp.adjoint) [1] (U) → (Z);
    call (Has.inj ScalarOp.neg) [] (b) → (t);
    call (Has.inj Blas1Op.axpy) [n] (t, V, Z) → (Z);
    call (Has.inj Blas1Op.copy) [n] (Z) → (V);
    run normalizeVector [n] (V, a)
  }

/-- Apply the LSQR rotation and update the solution and search direction. -/
def qrUpdate : Step :=
  ops% [n] (V, H, Z, X, a, b, t, u, f, c, s, r, y) → () {
    run rotate [] (u, b, c, s, r, t);
    call (Has.inj ScalarOp.mul) [] (c, f) → (y);
    call (Has.inj ScalarOp.mul) [] (s, f) → (f);
    call (Has.inj ScalarOp.neg) [] (f) → (f);
    run quotient [] (y, r, t);
    call (Has.inj Blas1Op.axpy) [n] (t, H, X) → (X);
    call (Has.inj ScalarOp.mul) [] (s, a) → (y);
    call (Has.inj ScalarOp.mul) [] (c, a) → (u);
    run quotient [] (y, r, t);
    call (Has.inj ScalarOp.neg) [] (t) → (t);
    call (Has.inj Blas1Op.copy) [n] (V) → (Z);
    call (Has.inj Blas1Op.axpy) [n] (t, H, Z) → (Z);
    call (Has.inj Blas1Op.copy) [n] (Z) → (H)
  }

/-- Undamped LSQR with a guarded rotation and a zero initial iterate. -/
def lsqr : Solver :=
  routine% [m, n, k] (B : m) → (X : n) {
    let U ← alloc m;
    let W ← alloc m;
    let V ← alloc n;
    let Z ← alloc n;
    let H ← alloc n;
    let a ← alloc 1;
    let b ← alloc 1;
    let t ← alloc 1;
    let u ← alloc 1;
    let f ← alloc 1;
    let c ← alloc 1;
    let s ← alloc 1;
    let r ← alloc 1;
    let y ← alloc 1;
    run clear [n] (X);
    call (Has.inj Blas1Op.copy) [m] (B) → (U);
    run normalizeVector [m] (U, b);
    call (Has.inj BatchedOperatorOp.adjoint) [1] (U) → (V);
    run normalizeVector [n] (V, a);
    call (Has.inj Blas1Op.copy) [n] (V) → (H);
    call (Has.inj ScalarOp.copy) [] (a) → (u);
    call (Has.inj ScalarOp.copy) [] (b) → (f);
    for j < k {
      run bidiagonal [m, n] (U, V, W, Z, a, b, t);
      run qrUpdate [n] (V, H, Z, X, a, b, t, u, f, c, s, r, y)
    }
  }

/-- Apply the LSMR rotations and update the two directions. -/
def mrUpdate : Step :=
  ops% [n] (V, H, D, Z, X, a, b, t, u, f, c, s, r, C, S, R, y, g, w) → () {
    call (Has.inj ScalarOp.mul) [] (r, R) → (w);
    run rotate [] (u, b, c, s, r, t);
    call (Has.inj ScalarOp.mul) [] (s, a) → (y);
    call (Has.inj ScalarOp.mul) [] (c, a) → (u);
    call (Has.inj ScalarOp.mul) [] (S, r) → (g);
    call (Has.inj ScalarOp.mul) [] (g, r) → (g);
    run quotient [] (g, w, t);
    call (Has.inj ScalarOp.neg) [] (t) → (t);
    call (Has.inj Blas1Op.copy) [n] (H) → (Z);
    call (Has.inj Blas1Op.axpy) [n] (t, D, Z) → (Z);
    call (Has.inj Blas1Op.copy) [n] (Z) → (D);
    call (Has.inj ScalarOp.mul) [] (C, r) → (g);
    run rotate [] (g, y, C, S, R, t);
    call (Has.inj ScalarOp.mul) [] (C, f) → (g);
    call (Has.inj ScalarOp.mul) [] (S, f) → (f);
    call (Has.inj ScalarOp.neg) [] (f) → (f);
    call (Has.inj ScalarOp.mul) [] (r, R) → (w);
    run quotient [] (g, w, t);
    call (Has.inj Blas1Op.axpy) [n] (t, D, X) → (X);
    run quotient [] (y, r, t);
    call (Has.inj ScalarOp.neg) [] (t) → (t);
    call (Has.inj Blas1Op.copy) [n] (V) → (Z);
    call (Has.inj Blas1Op.axpy) [n] (t, H, Z) → (Z);
    call (Has.inj Blas1Op.copy) [n] (Z) → (H)
  }

/-- Undamped LSMR with two successive rotations of the bidiagonal coefficients. -/
def lsmr : Solver :=
  routine% [m, n, k] (B : m) → (X : n) {
    let U ← alloc m;
    let W ← alloc m;
    let V ← alloc n;
    let Z ← alloc n;
    let H ← alloc n;
    let a ← alloc 1;
    let b ← alloc 1;
    let t ← alloc 1;
    let D ← alloc n;
    let u ← alloc 1;
    let f ← alloc 1;
    let c ← alloc 1;
    let s ← alloc 1;
    let r ← alloc 1;
    let C ← alloc 1;
    let S ← alloc 1;
    let R ← alloc 1;
    let y ← alloc 1;
    let g ← alloc 1;
    let w ← alloc 1;
    run clear [n] (X);
    call (Has.inj Blas1Op.copy) [m] (B) → (U);
    run normalizeVector [m] (U, b);
    call (Has.inj BatchedOperatorOp.adjoint) [1] (U) → (V);
    run normalizeVector [n] (V, a);
    call (Has.inj Blas1Op.copy) [n] (V) → (H);
    call (Has.inj ScalarOp.copy) [] (a) → (u);
    call (Has.inj ScalarOp.mul) [] (a, b) → (f);
    call (Has.inj (ScalarOp.lit 1)) [] () → (C);
    call (Has.inj (ScalarOp.lit 0)) [] () → (S);
    call (Has.inj (ScalarOp.lit 1)) [] () → (r);
    call (Has.inj (ScalarOp.lit 1)) [] () → (R);
    run clear [n] (D);
    for j < k {
      run bidiagonal [m, n] (U, V, W, Z, a, b, t);
      run mrUpdate [n] (V, H, D, Z, X, a, b, t, u, f, c, s, r, C, S, R, y, g, w)
    }
  }

/-- Advance the three-term Lanczos and MINRES recurrences after a product. -/
def symUpdate : Step :=
  ops% [n] (P, V, W, D, E, X, a, b, c, s, C, S, f, g, r, t, u, y) → () {
    call (Has.inj ScalarOp.neg) [] (b) → (t);
    call (Has.inj Blas1Op.axpy) [n] (t, P, W) → (W);
    call (Has.inj Blas1Op.dot) [n] (V, W) → (a);
    call (Has.inj ScalarOp.neg) [] (a) → (t);
    call (Has.inj Blas1Op.axpy) [n] (t, V, W) → (W);
    call (Has.inj Blas1Op.copy) [n] (V) → (P);
    call (Has.inj Blas1Op.copy) [n] (W) → (V);
    call (Has.inj ScalarOp.mul) [] (S, b) → (u);
    call (Has.inj ScalarOp.mul) [] (C, b) → (y);
    run normalizeVector [n] (V, b);
    call (Has.inj ScalarOp.mul) [] (c, y) → (t);
    call (Has.inj ScalarOp.mul) [] (s, a) → (g);
    call (Has.inj ScalarOp.add) [] (t, g) → (t);
    call (Has.inj ScalarOp.mul) [] (s, y) → (g);
    call (Has.inj ScalarOp.mul) [] (c, a) → (r);
    call (Has.inj ScalarOp.neg) [] (g) → (g);
    call (Has.inj ScalarOp.add) [] (r, g) → (g);
    call (Has.inj ScalarOp.copy) [] (c) → (C);
    call (Has.inj ScalarOp.copy) [] (s) → (S);
    run rotate [] (g, b, c, s, r, y);
    call (Has.inj Blas1Op.copy) [n] (P) → (W);
    call (Has.inj ScalarOp.neg) [] (u) → (u);
    call (Has.inj Blas1Op.axpy) [n] (u, E, W) → (W);
    call (Has.inj ScalarOp.neg) [] (t) → (t);
    call (Has.inj Blas1Op.axpy) [n] (t, D, W) → (W);
    call (Has.inj Blas1Op.copy) [n] (D) → (E);
    call (Has.inj (ScalarOp.lit 1)) [] () → (g);
    run quotient [] (g, r, t);
    run clear [n] (D);
    call (Has.inj Blas1Op.axpy) [n] (t, W, D) → (D);
    call (Has.inj ScalarOp.mul) [] (c, f) → (t);
    call (Has.inj Blas1Op.axpy) [n] (t, D, X) → (X);
    call (Has.inj ScalarOp.mul) [] (s, f) → (f);
    call (Has.inj ScalarOp.neg) [] (f) → (f)
  }

/-- Short-recurrence symmetric MINRES with the preceding two rotations and directions. -/
def minres : Solver :=
  routine% [n, k] (B : n) → (X : n) {
    let P ← alloc n;
    let V ← alloc n;
    let W ← alloc n;
    let D ← alloc n;
    let E ← alloc n;
    let a ← alloc 1;
    let b ← alloc 1;
    let c ← alloc 1;
    let s ← alloc 1;
    let C ← alloc 1;
    let S ← alloc 1;
    let f ← alloc 1;
    let g ← alloc 1;
    let r ← alloc 1;
    let t ← alloc 1;
    let u ← alloc 1;
    let y ← alloc 1;
    run clear [n] (X);
    run clear [n] (P);
    run clear [n] (D);
    run clear [n] (E);
    call (Has.inj Blas1Op.copy) [n] (B) → (V);
    run normalizeVector [n] (V, f);
    call (Has.inj (ScalarOp.lit 0)) [] () → (b);
    call (Has.inj (ScalarOp.lit 1)) [] () → (c);
    call (Has.inj (ScalarOp.lit 1)) [] () → (C);
    call (Has.inj (ScalarOp.lit 0)) [] () → (s);
    call (Has.inj (ScalarOp.lit 0)) [] () → (S);
    for j < k {
      call (Has.inj BatchedOperatorOp.forward) [1] (V) → (W);
      run symUpdate [n] (P, V, W, D, E, X, a, b, c, s, C, S, f, g, r, t, u, y)
    }
  }


private theorem mul_zero (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj ProductOp.mul : Op) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem copy_zero (o : Blas1Op) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : Op) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem scalar_zero (o : ScalarOp) (d : List ℕ) :
    Count.oracleCost (Count.one (Has.inj o : Op) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem clear_zero (d : List ℕ) :
    Count.oracleCost (stmtCost clear d) = 0 :=
  local_zero _ (by rfl) d

private theorem normalizeVector_zero (d : List ℕ) :
    Count.oracleCost (stmtCost normalizeVector d) = 0 :=
  local_zero _ (by rfl) d

private theorem blockUpdate_zero (d : List ℕ) :
    Count.oracleCost (stmtCost blockUpdate d) = 0 :=
  local_zero _ (by rfl) d

private theorem qrUpdate_zero (d : List ℕ) :
    Count.oracleCost (stmtCost qrUpdate d) = 0 :=
  local_zero _ (by rfl) d

private theorem mrUpdate_zero (d : List ℕ) :
    Count.oracleCost (stmtCost mrUpdate d) = 0 :=
  local_zero _ (by rfl) d

private theorem symUpdate_zero (d : List ℕ) :
    Count.oracleCost (stmtCost symUpdate d) = 0 :=
  local_zero _ (by rfl) d

private theorem transpose_zero (d : List ℕ) :
    Count.oracleCost (stmtCost transpose.body d) = 0 :=
  local_zero _ (by rfl) d

private theorem pseudoinverse_zero (d : List ℕ) :
    Count.oracleCost (stmtCost pseudoinverse.body d) = 0 :=
  local_zero _ (by rfl) d

/-- Static passes, forward columns and adjoint columns for the fixed loop. -/
theorem fom_oracleCost (n k b x : ℕ) :
    Count.oracleCost (stmtCost fom.body [n, k, b, x]) = (k, k, 0) := by
  let _ : Apart BatchedOperatorOp Blas1Op Op := ⟨fun _ => rfl⟩
  let _ : Apart BatchedOperatorOp ScalarOp Op := ⟨fun _ => rfl⟩
  simp [fom, stmtCost, useCost,
    Arnoldi.basis_oracleCost, transpose_zero, pseudoinverse_zero, mul_zero]

/-- Static passes, forward columns and adjoint columns for the fixed loop. -/
theorem blockCG_oracleCost (n l k b x : ℕ) :
    Count.oracleCost (stmtCost blockCG.body [n, l, k, b, x]) = (k, k * l, 0) := by
  simp [blockCG, stmtCost, useCost,
    clear_zero, transpose_zero, mul_zero, blockUpdate_zero, scalar_zero, copy_zero,
    BatchedOperatorOp.cost]

/-- Static passes, forward columns and adjoint columns for the fixed loop. -/
theorem lsqr_oracleCost (m n k b x : ℕ) :
    Count.oracleCost (stmtCost lsqr.body [m, n, k, b, x]) = (2 * k + 1, k, k + 1) := by
  simp [lsqr, stmtCost, useCost,
    bidiagonal, clear_zero, normalizeVector_zero, copy_zero, scalar_zero, qrUpdate_zero,
    BatchedOperatorOp.cost, Prod.mk_add_mk, two_mul, Nat.add_comm]

/-- Static passes, forward columns and adjoint columns for the fixed loop. -/
theorem lsmr_oracleCost (m n k b x : ℕ) :
    Count.oracleCost (stmtCost lsmr.body [m, n, k, b, x]) = (2 * k + 1, k, k + 1) := by
  simp [lsmr, stmtCost, useCost,
    bidiagonal, clear_zero, normalizeVector_zero, copy_zero, scalar_zero, mrUpdate_zero,
    BatchedOperatorOp.cost, Prod.mk_add_mk, two_mul, Nat.add_comm]

/-- Static passes, forward columns and adjoint columns for the fixed loop. -/
theorem minres_oracleCost (n k b x : ℕ) :
    Count.oracleCost (stmtCost minres.body [n, k, b, x]) = (k, k, 0) := by
  simp [minres, stmtCost, useCost,
    clear_zero, normalizeVector_zero, copy_zero, scalar_zero, symUpdate_zero,
    BatchedOperatorOp.cost]

/-- Explicit scratch entries, independent of the iteration cap. -/
theorem lsqr_stmtPeak (m n k b x : ℕ) :
    stmtPeak (fun _ _ => 0) lsqr.body [m, n, k, b, x] = 2 * m + 3 * n + 9 := by
  have hz : (Finset.range n).sup (fun _ => (0 : ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  simp [hz, lsqr, stmtPeak, clear, normalizeVector, rotate, quotient, bidiagonal, qrUpdate]
  omega

set_option maxHeartbeats 400000 in
-- Evaluate the offsets of all twenty scratch buffers in the two rotation frames.
/-- Explicit scratch entries, independent of the iteration cap. -/
theorem lsmr_stmtPeak (m n k b x : ℕ) :
    stmtPeak (fun _ _ => 0) lsmr.body [m, n, k, b, x] = 2 * m + 4 * n + 14 := by
  have hz : (Finset.range n).sup (fun _ => (0 : ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  simp [hz, lsmr, stmtPeak, clear, normalizeVector, rotate, quotient, bidiagonal, mrUpdate]
  omega

/-- Explicit scratch entries, independent of the iteration cap. -/
theorem minres_stmtPeak (n k b x : ℕ) :
    stmtPeak (fun _ _ => 0) minres.body [n, k, b, x] = 5 * n + 12 := by
  have hz : (Finset.range n).sup (fun _ => (0 : ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
  simp [hz, minres, stmtPeak, clear, normalizeVector, rotate, quotient, symUpdate]
  omega

/-- Storage for Arnoldi, the projected problem and two coefficient vectors. -/
theorem fom_stmtPeak (n k b x : ℕ) :
    stmtPeak (fun _ _ => 0) fom.body [n, k, b, x] =
      (k + 1) * n + 2 * (k * n) + 2 * (k * k) + 2 * k + max 2 (inverseSpace k k) := by
  simp [fom, stmtPeak, transpose, (Arnoldi.basis_resources (fun _ _ => 0) n k b 0 0).2,
    (pseudoinverse_resources (fun _ _ => 0) k k 0 0).2]
  omega

/-- The small inverse scratch is reused by the two Gram solves in every round. -/
theorem blockCG_stmtPeak_le (n l k b x : ℕ) :
    stmtPeak (fun _ _ => 0) blockCG.body [n, l, k, b, x] ≤
      5 * (n * l) + 4 * (l * l) + 2 + inverseSpace l l := by
  simp [blockCG, blockUpdate, stmtPeak, clear, transpose,
    (pseudoinverse_resources (fun _ _ => 0) l l 0 0).2]
  have h : (Finset.range k).sup (fun _ => inverseSpace l l) ≤ inverseSpace l l :=
    Finset.sup_le fun _ _ => le_rfl
  omega

end NLAlib.Krylov.OracleSolvers
