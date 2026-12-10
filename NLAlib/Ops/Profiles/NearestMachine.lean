/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.ScalarArithmetic
public import NLAlib.Ops.Catalog.Scalar

/-!
# Nearest-word reference for checked binary arithmetic

The total reference evaluates round-to-nearest with the tie rule of the stored format.
Each checked arithmetic operation also tests its domain and the format's magnitude range.

## Main definitions

* `NLAlib.Ops.ScalarArithmetic.WordFormat.machine` uses that format's nearest-word rule.
* `NLAlib.Ops.ScalarArithmetic.WordFormat.inRange` tests the exact result's magnitude.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarArithmetic.WordFormat

variable {K : Type}

/-- Total mathematical reference for the format's checked nearest rounding. The checked
program still fails on overflow, a zero divisor or a negative square-root argument. -/
noncomputable def machine (F : WordFormat K) : Machine K where
  lit q := F.nearest q
  add x y := F.nearest (F.decode x + F.decode y)
  sub x y := F.nearest (F.decode x - F.decode y)
  mul x y := F.nearest (F.decode x * F.decode y)
  div x y := F.nearest (F.decode x / F.decode y)
  neg := F.neg
  sqrt x := F.nearest (Real.sqrt (F.decode x))

/-- Exact magnitude is within the finite word range, including subnormal magnitudes. -/
def inRange (F : WordFormat K) (x : ℝ) : Prop := ∃ w, |x| ≤ |F.decode w|

end NLAlib.Ops.ScalarArithmetic.WordFormat
