/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Deflation.Alg
public import NLAlib.Eigensolvers.ShiftedQR.RowSolveForward
public import NLAlib.Ops.Catalog.Dense

/-!
# Matrix-sign cuts for complex spectral subdivision

The diagonal block is general complex. Inverse Newton uses full QR and row solves with
the triangular factor. A real trace test selects a rank and a rectangular Gaussian sketch
produces a full basis for the similarity update. [Colbrook2026, Algorithm 1].

## Main results

* `NLAlib.SpectralSubdivision.splitBlock` writes the basis, rank and failure flag of one cut.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

local notation "Tree" => Stmt DenseOp (CmpTst ⊕ IdxTst)

/-- Invert the current Newton iterate by QR. Row solves form the inverse of the triangular
factor, retaining a nonzero flag on a zero pivot. The final multiplication uses the adjoint
of the full QR basis. -/
def inverseStep : Tree := ops% [m] (Y, bad) → (X) {
  let Q ← alloc (2 * m * m);
  let R ← alloc (2 * m * m);
  let U ← alloc (2 * m * m);
  let H ← alloc (2 * m * m);
  let v ← alloc (2 * m);
  let acc ← alloc 2;
  let scratch ← alloc 4;
  call (Has.inj MatrixOp.qr) [m, m] (Y) → (Q, R);
  run PairMatrix.identityRoutine [m] (U);
  for i < m {
    for j < m { run PairMatrix.copyRoutine [1, 1] (U[2 * (j * m + i)], v[2 * j]) };
    run ShiftedQR.substitutionLoop [m] (R, v, acc, scratch, bad, v, bad);
    for j < m { run PairMatrix.copyRoutine [1, 1] (v[2 * j], U[2 * (j * m + i)]) }
  };
  if (Has.inj CmpTst.isZero) [] (bad) {
    run PairMatrix.conjTranspose [m, m] (Q, H);
    call (Has.inj MatrixOp.mul) [m, m, m] (U, H) → (X)
  } else { skip }
}

/-- Form the shifted vertical or horizontal cut from the diagonal block at offset `lo`.
The horizontal cut first multiplies by negative i. -/
def shiftedBlock : Tree := ops% [n, lo, m, axis] (S, center) → (Y) {
  for j < m {
    for i < m {
      ifZero axis {
        run PairMatrix.copyRoutine [1, 1] (S[2 * ((lo + j) * n + lo + i)], Y[2 * (j * m + i)])
      };
      ifPos axis {
        call (Has.inj ScalarOp.copy) [] (S[2 * ((lo + j) * n + lo + i) + 1]) → (Y[2 * (j * m + i)]);
        call (Has.inj ScalarOp.neg) [] (S[2 * ((lo + j) * n + lo + i)]) → (Y[2 * (j * m + i) + 1])
      }
    };
    call (Has.inj ScalarOp.sub) [] (Y[2 * (j * m + j)], center) → (Y[2 * (j * m + j)])
  }
}

/-- Capped inverse Newton followed by the negative-half-plane projector. A failed solve
prevents subsequent reads of its output. -/
def signProjector : Tree := ops% [m, steps] (Y, bad) → (P) {
  let X ← alloc (2 * m * m);
  let half ← alloc 1;
  call (Has.inj (ScalarOp.lit (1 / 2))) [] () → (half);
  for j < steps {
    if (Has.inj CmpTst.isZero) [] (bad) {
      run inverseStep [m] (Y, bad, X);
      if (Has.inj CmpTst.isZero) [] (bad) {
        for i < 2 * m * m {
          call (Has.inj ScalarOp.add) [] (Y[i], X[i]) → (Y[i]);
          call (Has.inj ScalarOp.mul) [] (Y[i], half) → (Y[i])
        }
      } else { skip }
    } else { skip }
  };
  run PairMatrix.identityRoutine [m] (P);
  for i < 2 * m * m {
    call (Has.inj ScalarOp.sub) [] (P[i], Y[i]) → (P[i]);
    call (Has.inj ScalarOp.mul) [] (P[i], half) → (P[i])
  }
}

/-- Accept an integer rank only within one third of the rounded real trace. Scanning
the admissible integers avoids a partial conversion of an out-of-range trace. -/
def projectorRank : Tree := ops% [m] (P) → (rank, bad) {
  let t ← alloc 5;
  run PairMatrix.traceReRoutine [m] (P, t);
  call (Has.inj (ScalarOp.lit (1 / 3))) [] () → (t[1]);
  call (Has.inj ScalarOp.neg) [] (t[1]) → (t[2]);
  call (Has.inj (ScalarOp.lit 0)) [] () → (rank);
  call (Has.inj (ScalarOp.lit 1)) [] () → (bad);
  for r < m + 1 {
    call (Has.inj IndexOp.lit) [r] () → (t[3]);
    call (Has.inj ScalarOp.sub) [] (t, t[3]) → (t[4]);
    if (Has.inj CmpTst.le) [] (t[2], t[4]) {
      if (Has.inj CmpTst.le) [] (t[4], t[1]) {
        call (Has.inj ScalarOp.copy) [] (t[3]) → (rank);
        call (Has.inj (ScalarOp.lit 0)) [] () → (bad)
      } else { skip }
    } else { skip }
  }
}

/-- One alternating cut. A rank of zero or full rank keeps the identity basis. Interior
ranks use the full QR basis of a fresh Gaussian sketch of the projector. -/
def splitBlock : Tree := ops% [n, lo, m, axis, steps] (S, center, bad) → (Z, rank) {
  let Y ← alloc (2 * m * m);
  let P ← alloc (2 * m * m);
  run PairMatrix.identityRoutine [m] (Z);
  call (Has.inj (ScalarOp.lit 0)) [] () → (rank);
  run shiftedBlock [n, lo, m, axis] (S, center, Y);
  run signProjector [m, steps] (Y, bad, P);
  if (Has.inj CmpTst.isZero) [] (bad) {
    run projectorRank [m] (P, rank, bad);
    let r ← index (Has.inj IdxTst.toNat) (rank) ≤ m;
    ifPos (r * (m - r)) {
      let G ← alloc (2 * m * r);
      let B ← alloc (2 * m * r);
      let R ← alloc (2 * m * r);
      run (sampleRoutine Stream.gauss) [2 * m * r] (G);
      call (Has.inj MatrixOp.mul) [m, m, r] (P, G) → (B);
      call (Has.inj MatrixOp.qr) [m, r] (B) → (Z, R)
    }
  } else { skip }
}

end NLAlib.SpectralSubdivision
