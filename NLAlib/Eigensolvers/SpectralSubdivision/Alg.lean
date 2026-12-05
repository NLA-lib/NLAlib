/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SmallEig.Perturb
public import NLAlib.Eigensolvers.SpectralSubdivision.Split

/-!
# Randomized spectral subdivision for complex Schur form

Colbrook's levelwise Schur algorithm [Colbrook2026, Algorithm 1] on the dense Ops signature.
Leading slots store the lengths and cell centers of disjoint diagonal blocks. All local bases
at one depth are assembled before either full matrix is updated. Sizes and iteration caps
are runtime dimensions. The arithmetic and the Gaussian and uniform streams come from Ops.

## Main results

* `NLAlib.SpectralSubdivision.schurProgram` is the fixed dense Ops program.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

local notation "Tree" => Stmt DenseOp (CmpTst ⊕ IdxTst)

/-- Install the children of one cut. An empty half leaves a single active slot. Both
children inherit the uncut coordinate and move by half the old radius on the cut axis. -/
def recordCut : Tree := ops% [lo, m, r, axis] (size, cell, shift) → () {
  let c ← alloc 2;
  run PairMatrix.copyRoutine [1, 1] (cell[2 * lo], c);
  ifPos (m - r) {
    call (Has.inj IndexOp.lit) [m - r] () → (size[lo + r]);
    run PairMatrix.copyRoutine [1, 1] (c, cell[2 * (lo + r)]);
    call (Has.inj ScalarOp.add) [] (c[axis], shift) → (cell[2 * (lo + r) + axis])
  };
  ifPos r {
    call (Has.inj IndexOp.lit) [r] () → (size[lo]);
    call (Has.inj ScalarOp.sub) [] (c[axis], shift) → (cell[2 * lo + axis])
  }
}

/-- Read a parent and copy its full local QR basis into the corresponding diagonal block. -/
def visitBlock : Tree := ops% [n, lo, m, axis, steps] (S, size, cell, shift, bad, basis) → () {
  let Z ← alloc (2 * m * m);
  let rank ← alloc 1;
  run splitBlock [n, lo, m, axis, steps] (S, cell[2 * lo + axis], bad, Z, rank);
  if (Has.inj CmpTst.isZero) [] (bad) {
    let r ← index (Has.inj IdxTst.toNat) (rank) ≤ m;
    run recordCut [lo, m, r, axis] (size, cell, shift);
    for j < m {
      run PairMatrix.copyRoutine [m, 1] (Z[2 * j * m], basis[2 * ((lo + j) * n + lo)])
    }
  } else { skip }
}

/-- Clear entries strictly below each block and detect whether the partition is scalar.
The off-diagonal blocks above it carry the Schur couplings. -/
def truncateBlocks : Tree := ops% [n] (size, S) → (doneFlag) {
  call (Has.inj (ScalarOp.lit 1)) [] () → (doneFlag);
  for lo < n {
    let m ← index (Has.inj IdxTst.toNat) (size[lo]) ≤ n - lo;
    ifPos (m - 1) { call (Has.inj (ScalarOp.lit 0)) [] () → (doneFlag) };
    for j < m {
      for i < n - (lo + m) {
        for w < 2 {
          call (Has.inj (ScalarOp.lit 0)) [] () → (S[2 * ((lo + j) * n + lo + m + i) + w])
        }
      }
    }
  }
}

/-- Select and visit one largest remaining diagonal block, with its size bounded by
the rank limit. A scan resolves equal sizes in favor of the larger starting offset. -/
def visitRank : Tree :=
    ops% [n, axis, steps, cap] (S, size, cell, shift, bad, B, pending) → () {
  let best ← alloc 1;
  let start ← alloc 1;
  call (Has.inj IndexOp.lit) [0] () → (best);
  call (Has.inj IndexOp.lit) [0] () → (start);
  for i < n {
    let candidate ← index (Has.inj IdxTst.toNat) (pending[i]) ≤ n;
    let incumbent ← index (Has.inj IdxTst.toNat) (best) ≤ n;
    ifZero (incumbent - candidate) {
      call (Has.inj IndexOp.lit) [candidate] () → (best);
      call (Has.inj IndexOp.lit) [i] () → (start)
    }
  };
  let m ← index (Has.inj IdxTst.toNat) (best) ≤ cap;
  ifPos m {
    let lo ← index (Has.inj IdxTst.toNat) (start) ≤ n - m;
    call (Has.inj IndexOp.lit) [0] () → (pending[lo]);
    ifPos (m - 1) {
      if (Has.inj CmpTst.isZero) [] (bad) {
        run visitBlock [n, lo, m, axis, steps] (S, size, cell, shift, bad, B)
      } else { skip }
    }
  }
}

/-- Scan a snapshot of the level in decreasing order of block size. The block of rank
$j+1$ has order at most $n/(j+1)$ since the first $j+1$ blocks have that order or larger
and fit in $n$ rows. Children belong to the next level. -/
def visitLevelWith (visit : Tree) : Tree :=
    ops% [n, axis, steps] (S, size, cell, shift, bad, B) → () {
  let pending ← alloc n;
  for j < n { call (Has.inj IndexOp.copy) [] (size[j]) → (pending[j]) };
  for j < n {
    run visit [n, axis, steps, n / (j + 1)] (S, size, cell, shift, bad, B, pending)
  }
}

/-- Visit every nonscalar block of the current partition once. -/
def visitLevel : Tree := visitLevelWith visitRank

/-- A level builds the basis and performs the full similarity using the supplied block visit. -/
def levelWith (visits : Tree) : Tree :=
    ops% [n, axis, steps] (S, Q, size, cell, radius, bad, doneFlag) → () {
  let B ← alloc (2 * n * n);
  let H ← alloc (2 * n * n);
  let W ← alloc (2 * n * n);
  let half ← alloc 1;
  call (Has.inj (ScalarOp.lit (1 / 2))) [] () → (half);
  call (Has.inj ScalarOp.mul) [] (radius[axis], half) → (radius[axis]);
  run PairMatrix.identityRoutine [n] (B);
  run visits [n, axis, steps] (S, size, cell, radius[axis], bad, B);
  if (Has.inj CmpTst.isZero) [] (bad) {
    run PairMatrix.conjTranspose [n, n] (B, H);
    call (Has.inj MatrixOp.mul) [n, n, n] (H, S) → (W);
    call (Has.inj MatrixOp.mul) [n, n, n] (W, B) → (S);
    call (Has.inj MatrixOp.mul) [n, n, n] (Q, B) → (W);
    run PairMatrix.copyRoutine [n, n] (W, Q);
    run truncateBlocks [n] (size, S, doneFlag)
  } else { skip }
}

/-- One breadth-first level. The blocks in the snapshot share a single level basis.
Apply the complete block-diagonal similarity to the full matrix. -/
def subdivideLevel : Tree := levelWith visitLevel

/-- Perturbation and bounded traversal with the supplied one-level routine. -/
def subdivideWith (level : Tree) : Tree := ops% [n, depth, steps] (par, S, Q, bad) → () {
  let size ← alloc n;
  let cell ← alloc (2 * n);
  let radius ← alloc 2;
  let doneFlag ← alloc 1;
  run (SmallEig.ginibrePerturb Stream.gauss) [n, 2] (S, par, S);
  run (sampleRoutine Stream.unif) [2] (cell);
  for a < 2 {
    call (Has.inj ScalarOp.mul) [] (cell[a], par[1]) → (cell[a]);
    call (Has.inj (ScalarOp.lit 4)) [] () → (radius[a])
  };
  for j < n { call (Has.inj IndexOp.lit) [0] () → (size[j]) };
  call (Has.inj IndexOp.lit) [n] () → (size);
  call (Has.inj (ScalarOp.lit 0)) [] () → (doneFlag);
  for d < depth {
    if (Has.inj CmpTst.isZero) [] (bad) {
      if (Has.inj CmpTst.isZero) [] (doneFlag) {
        run level [n, d - 2 * (d / 2), steps] (S, Q, size, cell, radius, bad, doneFlag)
      } else { skip }
    } else { skip }
  };
  if (Has.inj CmpTst.isZero) [] (doneFlag) {
    call (Has.inj (ScalarOp.lit 1)) [] () → (bad);
    run PairMatrix.identityRoutine [n] (Q);
    for w < 2 * n * n { call (Has.inj (ScalarOp.lit 0)) [] () → (S[w]) }
  } else { skip }
}

/-- Perturb the input, draw the two offsets and traverse alternating cuts. A rejected split
or exhaustion of the level budget returns identity and zero, with a nonzero status. -/
def subdivide : Tree := subdivideWith subdivideLevel

/-- Entry, initialization and scalar fast path around a supplied subdivision routine. -/
def programWith (body : Tree) : Program DenseOp (CmpTst ⊕ IdxTst) 3 5 := ⟨ops% [n, depth, steps]
    (A, par) → (Q, S, bad) {
  run PairMatrix.copyRoutine [n, n] (A, S);
  run PairMatrix.identityRoutine [n] (Q);
  call (Has.inj (ScalarOp.lit 0)) [] () → (bad);
  ifPos (n - 1) { run body [n, depth, steps] (par, S, Q, bad) }
}⟩

/-- The fixed Schur program for a general complex matrix. Dimensions are order, depth cap
and Newton steps. Inputs are the matrix and the two scale words (perturbation and grid).
Outputs are the basis, triangular matrix and status, in distinct buffers. Orders zero and
one return the input with identity basis and zero status without sampling.
[Colbrook2026, Algorithm 1].
Algorithm: spectral-subdivision -/
def schurProgram : Program DenseOp (CmpTst ⊕ IdxTst) 3 5 := programWith subdivide

end NLAlib.SpectralSubdivision
