/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.GivensPrograms
public import NLAlib.Matrix.FinitePrecision.GivensCoefficients
public import NLAlib.Ops.Blas.Matrix

/-!
# Full QR factorization by adjacent Givens rotations

The input is a packed rectangular complex matrix. The program accumulates the full square
basis while eliminating the entries below the diagonal, then returns both packed factors.

## Main results

* `NLAlib.GivensQR.program` performs full QR on a packed rectangular matrix.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops

variable {O Q : Type} [Has ScalarOp O]

/-- Eliminate the lower of two adjacent entries and accumulate the adjoint in the full basis. -/
def eliminatePair [Has CmpTst Q] : Stmt O Q := ops% [m, n, j, k] (T, U, C, S, W) → () {
  run coefficientsWithScratch []
    (T[2 * (j * m + k)], T[2 * (j * m + k + 1)], W, C, S);
  run rotateRowsOn [m, k, j, n - j] (T, C, S, W, T);
  call (Has.inj (ScalarOp.lit 0)) [] () → (T[2 * (j * m + k + 1)]);
  call (Has.inj (ScalarOp.lit 0)) [] () → (T[2 * (j * m + k + 1) + 1]);
  run rotateColumnsOn [m, k, 0, m] (U, C, S, W, U)
}

/-- Full QR of a packed rectangular matrix using adjacent complex Givens rotations.
The full square basis is accumulated even at zero pivots; a zero coefficient pair gives
the identity rotation. [GolubVanLoan2013, §5.2]. -/
def program [Has CmpTst Q] : Stmt O Q := ops% [m, n] (A) → (U, R) {
  let T ← alloc (2 * m * n);
  let C ← alloc 2;
  let S ← alloc 2;
  let W ← alloc 10;
  run PairMatrix.copyRoutine [m, n] (A, T);
  run PairMatrix.identityRoutine [m] (U);
  for j < n {
    for t < m - (j + 1) {
      run eliminatePair [m, n, j, m - (t + 2)] (T, U, C, S, W)
    }
  };
  run PairMatrix.copyRoutine [m, n] (T, R)
}

end NLAlib.GivensQR
