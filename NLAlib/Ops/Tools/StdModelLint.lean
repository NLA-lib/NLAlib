/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.StdModelCalls
public meta import Lean.Elab.Tactic.Basic

/-!
# Linter for standard scalar calls

The command checks the fixed linked program with the same kernel-reducible predicate a Lean
theorem can use. An abstract or unsupported primitive prevents the command from succeeding.
The call check is independent of the numerical rounding and query contracts.

## Main results

* `#lint_std_calls` requires a proof of the program's standard scalar call check.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Check a fixed program using its embeddings of the existing standard scalar and auxiliary
catalog groups. A passing check elaborates an anonymous theorem verified by Lean. -/
syntax (name := lintStdCalls) "#lint_std_calls " term " using " term : command

macro_rules
  | `(#lint_std_calls $p using $groups) =>
      `(example : StdModel.checkCalls $p $groups = true := by
          first | rfl | fail "Could not verify standard scalar calls for this program")

end NLAlib.Ops
