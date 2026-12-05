/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.Dense
public import NLAlib.Ops.Profiles.ScalarInteger

/-!
# Dense operations with scalar and unsigned buffers

The scalar and integer profile supplies numerical literals, dimension conversion, exact unsigned
storage and comparisons. Dense kernels additionally consume scalar blocks and typed tape draws.

## Main results

* `NLAlib.Ops.DenseInteger.run` executes the dense operation tree with the caller's matrix
  kernels, their work and workspace, and the integer width selected for registers and buffers.
-/

@[expose] public section

namespace NLAlib.Ops.DenseInteger

open TypedMemory

variable {V : StorageFormat → Type} {w : ℕ}

/-- Matrix kernels and the optional numerical floor used by data-dependent dense programs. -/
structure Kernels (K : Type) where
  /-- Multiplication and QR, including the backend's own admission and rounding. -/
  operation : MatrixOp → BlockFn K
  /-- Sequential work and span. -/
  work : MatrixOp → List ℕ → ℕ
  /-- Additional peak payload, in bytes. -/
  workspace : MatrixOp → List ℕ → ℕ
  /-- Checked scalar floor and its price. Programs using only unsigned reads can omit it. -/
  floor : IntegerMemory.ScalarFloor K := {}

/-- Buffers, queries and prices for dense source programs on two resident types. -/
def resources (P : ScalarInteger.Profile V w) (B : Kernels (V P.scalar)) :
    ResourceModel DenseOp ScalarIndex.Queries :=
  let scalar :=
    IntegerMemory.resources w (ScalarInteger.scalarResources P.scalar) P.dimensionCast B.floor.cost
  let dense := Dense.resources B.work B.workspace
  { dense with
    formats := scalar.formats
    testInputs := scalar.testInputs
    indexInputs := scalar.indexInputs
    queryWork := scalar.queryWork
    querySpan := scalar.querySpan
    query_span_le := scalar.query_span_le
    operation o := match o with
      | .index i => i.signature (IntegerMemory.indexFormat w) P.scalar
      | _ => let s := Dense.signature o
             ⟨s.inputs.map (fun _ => P.scalar), s.outputs.map (fun _ => P.scalar)⟩
    operationWork o d := match o with
      | .index i => P.dimensionCast.work i d
      | _ => dense.operationWork o d
    operationSpan o d := match o with
      | .index i => P.dimensionCast.work i d
      | _ => dense.operationSpan o d
    operation_span_le := fun o _ => by cases o <;> exact le_rfl }

/-- The implementation shares the scalar backend's query rules, index storage and conversion. -/
def model (P : ScalarInteger.Profile V w) (B : Kernels (V P.scalar)) :
    Model V (resources P B) where
  operation
    | .index i => P.kernel.operation (.inr i)
    | .scalar s => Block.uniform P.scalar (Dense.signature (.scalar s)) (P.scalars.operation s)
    | .sample (.draw stream) =>
      Block.uniform P.scalar (Dense.signature (.sample (.draw stream))) (BlockFn.draw stream)
    | .matrix k => Block.uniform P.scalar (Dense.signature (.matrix k)) (B.operation k)
  testLens := P.kernel.testLens
  test := P.kernel.test
  index := (IntegerMemory.model (P.scalars.model P.scalar) P.unsigned P.dimensionCast B.floor).index
  wordFits := P.kernel.wordFits
  subtraction := P.kernel.subtraction

/-- Execute a dense program with the declared typed buffers, dimensions and finite budgets. -/
def run (P : ScalarInteger.Profile V w) (B : Kernels (V P.scalar)) {r b : ℕ}
    (p : Program DenseOp ScalarIndex.Queries r b) (formats : Fin b → StorageFormat)
    (limits : KernelLimits) (tape : Tape (Word V)) (d : Fin r → ℕ) (m : Mem (Word V)) :=
  if limits.indexValues != 2 ^ w then .error KernelFault.index
  else if P.scalar == IntegerMemory.indexFormat w then .error .layout
  else TypedMemory.run p (model P B) formats limits tape d m

/-- A returned dense execution evaluates the original program tree on the same words
and tape. The checked run has already validated both integer width and buffer formats. -/
theorem eval_of_run (P : ScalarInteger.Profile V w) (B : Kernels (V P.scalar)) {r b : ℕ}
    {p : Program DenseOp ScalarIndex.Queries r b} {formats : Fin b → StorageFormat}
    {limits : KernelLimits} {tape : Tape (Word V)} {d : Fin r → ℕ} {m : Mem (Word V)} {out}
    (h : run P B p formats limits tape d m = .ok out) :
    eval (model P B).machine.abstractInterp tape p.body (Program.environment (b := b) d) m =
      some out.mem := by
  unfold run at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact TypedMemory.eval_of_run h

end NLAlib.Ops.DenseInteger
