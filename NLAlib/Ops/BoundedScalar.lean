/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedProgram
public import NLAlib.Ops.Catalog.Scalar

/-!
# Finite-resource execution of scalar kernels on views

Scalar source fragments can enter with existing buffer handles and word offsets.

## Main results

* `NLAlib.Ops.Stmt.runScalarBounded` validates scalar source fragments before execution.
-/

@[expose] public section

namespace NLAlib.Ops

/-- A scalar kernel's cost model with a uniform storage format and no primitive scratch. -/
def scalarKernelResources {K : Type} (M : Machine K) (fmt : StorageFormat) :
    ResourceModel ScalarOp Empty where
  formats := [fmt]
  operation o :=
    ⟨((M.fn o).inLens []).map (fun _ => fmt), ((M.fn o).outLens []).map (fun _ => fmt)⟩
  testInputs q := nomatch q
  indexInputs q := nomatch q
  workspace _ _ := 0
  queryWorkspace q := nomatch q
  operationWork _ _ := 1
  operationSpan _ _ := 1
  queryWork q := nomatch q
  querySpan q := nomatch q
  coreWork _ _ := 1
  coreSpan _ _ := 1
  operation_span_le _ _ := le_rfl
  core_span_le _ _ := le_rfl
  query_span_le q := nomatch q

/-- Admit a uniform-format scalar fragment at a supplied environment. -/
def Stmt.checkScalar {K : Type} (t : Stmt ScalarOp Empty) (M : Machine K)
    (fmt : StorageFormat) (L : KernelLimits) (env : Env) (m : Mem K)
    (subtraction : IndexSubtraction := .checked) : Except KernelFault Unit := do
  unless env.idx.all (· < L.indexValues) && env.buf.all (· < L.indexValues) do throw .index
  unless env.buf.all (· < m.store.length) do throw .buffer
  unless t.wellTyped (scalarKernelResources M fmt) (env.buf.map fun _ => fmt) do throw .layout
  let bytes := m.store.shape.sum * fmt.bytes
  unless bytes ≤ L.payloadBytes do throw .memory
  discard <| t.checkAccess (scalarKernelResources M fmt) (.ofFns M.fn (fun q => nomatch q))
    L subtraction env m.store.shape bytes L.instructions

/-- Run a scalar source fragment at its actual operand offsets and live handles. Its primitive
operations act on the words of `K`. Source work and the whole resident store are bounded. -/
def Stmt.runScalarBounded {K : Type} (t : Stmt ScalarOp Empty) (M : Machine K)
    (τ : Tape K) (fmt : StorageFormat) (L : KernelLimits) (env : Env) (m : Mem K)
    (subtraction : IndexSubtraction := .checked) : Except KernelFault (Mem K) := do
  t.checkScalar M fmt L env m subtraction
  match eval (Interp.ofFns M.fn : Interp ScalarOp Empty K) τ t env m with
  | some out => return out
  | none => throw .execution

/-- A checked scalar fragment has the same outcome as the original evaluation exactly when
the environment, extents and resource checks admit it. -/
theorem Stmt.runScalarBounded_eq_ok_iff {K : Type} (t : Stmt ScalarOp Empty) (M : Machine K)
    (τ : Tape K) (fmt : StorageFormat) (L : KernelLimits) (env : Env) (m out : Mem K)
    (subtraction : IndexSubtraction := .checked) :
    t.runScalarBounded M τ fmt L env m subtraction = .ok out ↔
      t.checkScalar M fmt L env m subtraction = .ok () ∧
      eval (Interp.ofFns M.fn : Interp ScalarOp Empty K) τ t env m = some out := by
  cases h : t.checkScalar M fmt L env m subtraction <;>
    cases he : eval (Interp.ofFns M.fn : Interp ScalarOp Empty K) τ t env m <;>
    simp [runScalarBounded, h, he, bind, Except.bind, pure, Except.pure, throw]

/-- A total scalar-kernel proof and admission imply success with its full postcondition. -/
theorem Stmt.exists_runScalarBounded_of_wp {K : Type} {t : Stmt ScalarOp Empty} {M : Machine K}
    {τ : Tape K} {fmt : StorageFormat} {L : KernelLimits} {env : Env} {m : Mem K}
    {Q : Mem K → Prop} {subtraction : IndexSubtraction}
    (hadm : t.checkScalar M fmt L env m subtraction = .ok ())
    (hw : Wp .total (Interp.ofFns M.fn : Interp ScalarOp Empty K) τ t env Q m) :
    ∃ out, t.runScalarBounded M τ fmt L env m subtraction = .ok out ∧ Q out := by
  obtain ⟨out, he, hQ⟩ := hw
  exact ⟨out, (t.runScalarBounded_eq_ok_iff M τ fmt L env m out subtraction).mpr
    ⟨hadm, he⟩, hQ⟩

end NLAlib.Ops
