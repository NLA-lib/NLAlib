/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Catalog.Compare
public import NLAlib.Ops.Catalog.Scalar
public import NLAlib.Ops.Reference.Semantics

/-!
# Charges for determining a dyadic request capacity

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.requestSearchCount` lists the primitive and
  structural charges for one completed search.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops Ops.Reference
variable {Op Tst : Type} [Has ScalarOp Op] [Has CmpTst Tst]

/-- Instrumented operation counts for a request search. -/
abbrev SearchCharges (Op Tst : Type) := Count (Op ⊕ Bookkeeping) Tst

/-- Count for a constant-offset operand address. -/
noncomputable def requestAddressCharge : SearchCharges Op Tst :=
  core .indexConst + core .operand

/-- Count for one comparison of the two scratch cells. -/
noncomputable def requestTestCharge : SearchCharges Op Tst := Count.test (Has.inj CmpTst.lt) []

/-- Count for one rounded addition. -/
noncomputable def requestAddCharge : SearchCharges Op Tst :=
  Count.one (.inl (Has.inj ScalarOp.add)) []

/-- Charges for one true query and its doubling body. -/
noncomputable def requestRoundCharge : SearchCharges Op Tst :=
  requestTestCharge + (2 : ℕ) • requestAddressCharge + core .round +
    (3 : ℕ) • requestAddressCharge + requestAddCharge

/-- Enter the scratch scope, copy the request, set the threshold to one. -/
noncomputable def requestSetupCharge : SearchCharges Op Tst :=
  core .indexConst + core .allocate [1, 2] + core .sequence + core .sequence +
    (2 : ℕ) • requestAddressCharge + Count.one (.inl (Has.inj ScalarOp.copy)) [] +
    requestAddressCharge + Count.one (.inl (Has.inj (ScalarOp.lit 1))) []

/-- Counts through entry of the request loop. -/
noncomputable def requestInitCharge : SearchCharges Op Tst :=
  requestSetupCharge + core .loop

/-- Counts of the entire search, including the stopping comparison and scratch release. -/
noncomputable def requestSearchCount (j : ℕ) : SearchCharges Op Tst :=
  requestInitCharge + j • requestRoundCharge + requestTestCharge +
    (2 : ℕ) • requestAddressCharge + core .exit + core .release [1, 2]

end NLAlib.SpectralBisection.RelativeAutomatic
