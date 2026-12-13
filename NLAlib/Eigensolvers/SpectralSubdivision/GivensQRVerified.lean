/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.GivensQRLink
public import NLAlib.Matrix.Factorizations.GivensQR.Execution
public import NLAlib.Matrix.Factorizations.GivensQR.EliminationExecution

/-!
# Full QR in the scalar implementation table

## Main results

* `NLAlib.SpectralSubdivision.FullQR.linked_isMatrixQR`
  verifies the rectangular QR primitive used in scalar execution.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision.FullQR
open Ops GivensQR

/-- Embed scalar arithmetic in the sampled scalar and index instruction set. -/
local instance fullQRScalarOps : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- The full rectangular QR call in the scalar table computes the proved Givens factors. -/
theorem linked_isMatrixQR {M : Machine ℝ} {I : Interp ScalarOperation ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hc : IsCmp id I) (zero : M.lit 0 = 0) (one : M.lit 1 = 1) :
    IsMatrixQR (EntryCodec.pair ℝ) (wordMap M) (I.link scalarTable) := by
  apply native_isMatrixQR
  intro m n a q r τ μ A live input room
  exact eval_of_eliminates hS zero one (eliminates hS hc zero) A live input room

end NLAlib.SpectralSubdivision.FullQR
