/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.ShiftedQR.BlockCopy
public import NLAlib.Ops.BoundedScalar

/-!
# Finite-resource transfers of an active shifted-QR block

The checked entrypoint runs the existing outer frame in each direction. Its index and
instruction checks include the computation of the diagonal-block base, even for an empty copy.

## Main results

* `NLAlib.ShiftedQR.BlockTransfer.run` executes either original transfer tree on checked views.
-/

@[expose] public section

namespace NLAlib.ShiftedQR

open Ops

/-- Direction of a shifted-QR diagonal-block transfer. -/
inductive BlockTransfer where
  /-- Gather the diagonal block into the dense workspace. -/
  | toWork
  /-- Scatter the dense workspace back into the diagonal block. -/
  | toGlobal
  deriving DecidableEq

/-- Run the selected original scalar tree, with `parent` the parent matrix's base address
and `work` the workspace base address in both directions. Only the touched cells need storage. -/
def BlockTransfer.run {K : Type} (dir : BlockTransfer) (M : Machine K) (τ : Tape K)
    (fmt : StorageFormat) (L : KernelLimits) (n lo d : ℕ) (parent work : ℕ × ℕ)
    (m : Mem K) : Except KernelFault (Mem K) := do
  unless lo + d ≤ n do throw .layout
  let x : MatLayout := ⟨parent.1, parent.2 + 2 * (lo * n + lo), d, d, n⟩
  let y : MatLayout := ⟨work.1, work.2, d, d, d⟩
  unless x.apart y 2 do throw .overlap
  let dims := [n, lo, d]
  match dir with
  | .toWork => copyToWork.runScalarBounded M τ fmt L (Env.frame dims [parent, work]) m
  | .toGlobal => copyToGlobal.runScalarBounded M τ fmt L (Env.frame dims [work, parent]) m

end NLAlib.ShiftedQR
