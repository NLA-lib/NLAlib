/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Alg
public import NLAlib.Ops.Profiles.DenseInteger

/-!
# Spectral subdivision with unsigned size and rank storage

The dense Schur tree stores block sizes and accepted projector ranks in unsigned scratch.
Candidate ranks and the Ginibre scaling dimension are explicitly converted for numerical work.

## Main results

* `NLAlib.SpectralSubdivision.runTyped` executes the entire Schur tree on the chosen backend.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Run the Schur algorithm on scalar buffers for the matrix, scales, basis, triangular output,
and numerical status. Internal allocations use the format required by their primitive uses. -/
def runTyped {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w)
    (B : DenseInteger.Kernels (V P.scalar)) (L : KernelLimits) (tape : Tape (TypedMemory.Word V))
    (n depth steps : ℕ) (m : Mem (TypedMemory.Word V)) :=
  DenseInteger.run P B schurProgram (fun _ => P.scalar) L tape ![n, depth, steps] m

end NLAlib.SpectralSubdivision
