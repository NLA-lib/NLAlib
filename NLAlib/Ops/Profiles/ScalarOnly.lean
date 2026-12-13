/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Catalog.RCLikeStar
public import NLAlib.Ops.Catalog.Functional
public import NLAlib.Ops.Catalog.Sampling
public import NLAlib.Ops.Catalog.Index

/-!
# Scalar instruction signature for linked kernels

Stored matrix and vector routines lower their calls to this sum of primitive instruction types.

## Main results

* `NLAlib.Ops.ScalarOnly.Operation` is the target signature of the scalar implementation tables.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarOnly

/-- Scalar field operations and conjugation, sampling, dimension literals and index copies. -/
abbrev Operation := RCLikeStar.Operation ⊕ (SampleOp ⊕ IndexOp)

instance : Has ScalarOp Operation := Has.sumLeft _ RCLikeStar.Operation _ inferInstance
instance : Has StarOp Operation := Has.sumLeft _ RCLikeStar.Operation _ inferInstance
instance : Has SampleOp Operation := Has.sumRight _ RCLikeStar.Operation _ inferInstance
instance : Has IndexOp Operation := Has.sumRight _ RCLikeStar.Operation _ inferInstance

end NLAlib.Ops.ScalarOnly
