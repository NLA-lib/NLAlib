/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Ops.SingleCall
public import NLAlib.Ops.OperationCount

/-!
# The single bisection call inside the automatic driver

The source program determines the path to the optional solver call. Reassembling that
path recovers the original syntax by definitional equality, including for the scalar link.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.Composition.denseContext_plug` reconstructs the
  supplied-kernel program from its context and inner solve.
* `NLAlib.SpectralBisection.RelativeAutomatic.Composition.scalarContext_plug` reconstructs the
  scalar program after expanding all matrix calls.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

namespace Composition

/-- The path passes through a unary statement, the left side of a sequence, or its right
side. A conditional enters its false branch, where bisection runs. -/
inductive Direction where
  /-- Descend into the body of an allocation, index binding or frame. -/
  | down
  /-- Select the first statement of a sequence. -/
  | left
  /-- Select the second statement of a sequence or the false branch of a conditional. -/
  | right

/-- Read one call path from a program. Reassembly lemmas validate the chosen path. -/
def focus {O Q : Type} (p : List Direction) (s : Stmt O Q) : SingleCall O Q :=
  match p, s with
  | [], _ => .hole
  | d :: ds, .note n t => .note n (focus (d :: ds) t)
  | .down :: ds, .allocAs f n t => .alloc f n (focus ds t)
  | .down :: ds, .bindIdx q xs b t => .bindIdx q xs b (focus ds t)
  | .down :: ds, .frame ns xs t => .frame ns xs (focus ds t)
  | .left :: ds, .seq t u => .after (focus ds t) u
  | .right :: ds, .seq t u => .before t (focus ds u)
  | .right :: ds, .ite q ns xs t u => .otherwise q ns xs t (focus ds u)
  | _, _ => .hole
termination_by structural s

/-- The outer allocation and norm, nonzero arm, four allocations and setup statements,
followed by the tail frame, two index bindings and the inner bisection frame. -/
def path : List Direction :=
  [.down, .right, .right, .down, .down, .down, .down, .right, .right, .right, .right,
    .down, .down, .down, .left, .down]

/-- Source context for the implementation with supplied matrix kernels. -/
def denseContext := focus path dense.body

/-- Source context after lowering all matrix kernels to real arithmetic. -/
def scalarContext := focus path scalar.body

/-- Single supplied-kernel bisection invoked on the stored normalized matrix. -/
abbrev denseInner := (bisectionProgram (Op := DenseOp) (Tst := ScalarIndex.Queries)).body

/-- The linked word-level solver inside the scalar implementation. -/
abbrev scalarInner := denseInner.link SpectralSubdivision.scalarTable

/-- Reassembly preserves every supplied-model instruction. -/
theorem denseContext_plug : denseContext.plug denseInner = dense.body := by rfl

/-- Reassembly preserves every expanded scalar instruction. -/
theorem scalarContext_plug : scalarContext.plug scalarInner = scalar.body := by rfl

end Composition
end NLAlib.SpectralBisection.RelativeAutomatic
