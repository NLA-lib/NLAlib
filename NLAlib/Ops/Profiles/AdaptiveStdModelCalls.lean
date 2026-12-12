/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Adaptive
public import NLAlib.Ops.Profiles.StdModelCalls

/-!
# Standard model call checking for adaptive Ops programs

## Main results

* `NLAlib.Ops.StdModel.checkAdaptiveCalls` checks every operation, including nested loops
  and the initialization and body of scoped searches.
-/

@[expose] public section
namespace NLAlib.Ops

/-- Test every original operation in a fixed adaptive tree, independently of branch decisions. -/
def AdaptiveStmt.allOps {Op Tst : Type} (allows : Op → Bool) : AdaptiveStmt Op Tst → Bool
  | .block s => s.allOps allows
  | .seq s t | .branch _ _ _ s t | .whileLoop _ _ _ s t => s.allOps allows && t.allOps allows
  | .allocAs _ _ s => s.allOps allows
  | .search _ _ init _ _ _ body next =>
    init.allOps allows && body.allOps allows && next.allOps allows

/-- Test membership of all primitive calls using the catalog of a standard arithmetic profile. -/
def StdModel.checkAdaptiveCalls {Op Tst : Type} {r b : ℕ} (p : AdaptiveProgram Op Tst r b)
    (groups : StdModel.CallGroups Op) : Bool :=
  p.body.allOps groups.allows

end NLAlib.Ops
