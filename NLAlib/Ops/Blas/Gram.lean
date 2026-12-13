/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.MatMul
public import NLAlib.Ops.Blas.Hermitian
public import NLAlib.Ops.Blas.Matrix

/-!
# Scalar Hermitian Gram product

For a packed complex input with $n$ rows and $p$ columns, the result is an $n$ by $n$
approximation to $X X^{\mathsf H}$. Column $j$ requires only its first $j+1$ inner products.
The full output is staged before the final copy, so output writes cannot overwrite source
entries during accumulation.

## Main results

* `NLAlib.Ops.PairMatrix.rowGram` forms the row Gram of a rectangular matrix.
* `NLAlib.Ops.PairMatrix.hermitianSquare` specializes the computation to a Hermitian input.
-/

@[expose] public section

namespace NLAlib.Ops.PairMatrix

variable {Op Tst : Type} [Has ScalarOp Op]

/-- Fill the upper columns of the Gram matrix from separate input and adjoint buffers. -/
def rowGramUpper : Stmt Op Tst :=
  ops% [n, p] (X, Y) → (Z) {
    for j < n {
      run matMulOn [j + 1, p, 1, n, p, j + 1, 0] (X, Y[2 * (j * p)], Z[2 * (j * n)]);
      call (Has.inj (ScalarOp.lit 0)) [] () → (Z[2 * (j * n + j) + 1])
    }
  }

/-- Form the full Hermitian row Gram matrix in column-major interleaved storage. The upper
triangle uses the same complex accumulation as ordinary matrix multiplication. Each diagonal
imaginary part is set to literal zero before conjugate completion. -/
def rowGram : Routine Op Tst :=
  routine% [n, p] (X : 2 * (n * p)) → (G : 2 * (n * n)) {
    let Y ← alloc (2 * (n * p));
    let Z ← alloc (2 * (n * n));
    run conjTranspose [n, p] (X, Y);
    run rowGramUpper [n, p] (X, Y, Z);
    run Hermitian.mirror [n] (Z, Z);
    run copyRoutine [n, n] (Z, G)
  }

/-- Form a Hermitian completion of the upper triangle of the computed square. On a
Hermitian input the right operand is already its adjoint, so this specialization reuses
the input and requires only the square output workspace. -/
def hermitianSquare : Routine Op Tst :=
  routine% [n] (X : 2 * (n * n)) → (G : 2 * (n * n)) {
    let Z ← alloc (2 * (n * n));
    run rowGramUpper [n, n] (X, X, Z);
    run Hermitian.mirror [n] (Z, Z);
    run copyRoutine [n, n] (Z, G)
  }

end NLAlib.Ops.PairMatrix
