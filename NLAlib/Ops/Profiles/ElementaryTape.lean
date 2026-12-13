/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.Elementary
public import NLAlib.Ops.Profiles.ScalarIndex
public import NLAlib.Ops.Catalog.Sampling

/-!
# Relative elementary arithmetic with indices and tape reads

The elementary family supplies its declared prices. Index operations, queries and structural
steps inherit the scalar/index resource model. Reading one stored tape word costs one op.

## Main definitions

* `NLAlib.Ops.ElementaryTape.model` composes the operation contracts and their resource model.
-/

@[expose] public section

namespace NLAlib.Ops.ElementaryTape

open RealKernels

/-- Elementary scalar arithmetic together with indices and tape access. -/
abbrev Operation := (ScalarOp ⊕ ElementaryOp) ⊕ (IndexOp ⊕ SampleOp)

/-- Stored index operations inherit their functions, signatures and charges from ScalarIndex. -/
def indices (M : Machine ℝ) : Family IndexOp where
  fn o := ScalarIndex.functions M (.inr o)
  signature o := ScalarIndex.resources.operation (.inr o)
  work o := ScalarIndex.resources.operationWork (.inr o)
  workspace o := ScalarIndex.resources.workspace (.inr o)

/-- Reading one stored word advances its stream, costs one op and needs no scratch. -/
def tapeReads : Family SampleOp where
  fn o := BlockFn.draw (sampleStream o)
  signature _ := ⟨[], [.cell]⟩
  work _ _ := 1
  workspace _ _ := 0

/-- Import the elementary, index and tape families with their respective prices. -/
noncomputable def family {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) : Family Operation :=
  (relativeElementaryArithmetic M hM E price).sum ((indices M).sum tapeReads)

/-- Resource model for the combined signature, including scalar/index control and bookkeeping. -/
noncomputable def resources {u : ℝ} (M : Machine ℝ) (hM : StdModel u id M)
    (E : ElementaryRounding u) (price : ElementaryOp → ℕ+) :
    ResourceModel Operation ScalarIndex.Queries where
  formats := ScalarIndex.resources.formats
  operation := (family M hM E price).signature
  testInputs := ScalarIndex.resources.testInputs
  indexInputs := ScalarIndex.resources.indexInputs
  workspace := (family M hM E price).workspace
  queryWorkspace := ScalarIndex.resources.queryWorkspace
  operationWork := (family M hM E price).work
  operationSpan := (family M hM E price).work
  queryWork := ScalarIndex.resources.queryWork
  querySpan := ScalarIndex.resources.querySpan
  coreWork := ScalarIndex.resources.coreWork
  coreSpan := ScalarIndex.resources.coreSpan
  operation_span_le _ _ := le_rfl
  query_span_le := ScalarIndex.resources.query_span_le
  core_span_le := ScalarIndex.resources.core_span_le

/-- Joint realization of rounded scalar, elementary, index and tape calls on stored real words. -/
noncomputable def model {r b : ℕ} (P : Problem ℝ r b) {u : ℝ} (M : Machine ℝ)
    (hM : StdModel u id M) (R : ElementaryRounding u) (price : ElementaryOp → ℕ+) :
    AccessModel Operation ScalarIndex.Queries P :=
  let F := family M hM R price
  { word := 0
    operation := fun _ _ o => (F.fn o).rel.spec (F.admissible o)
    query := fun _ _ => Dense.queryContract id
    resources := resources M hM R price
    realize := fun _ _ _ => by
      let J := ScalarIndex.interp M id
      let I : Interp Operation ScalarIndex.Queries ℝ :=
        ⟨(Interp.ofFns (Tst := ScalarIndex.Queries) F.fn).call, J.test, J.index⟩
      refine ⟨I, fun o => ?_, ?_⟩
      · exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) F.fn .total o (F.admissible o)
      · rintro (c | q)
        · exact ⟨(ScalarIndex.interp_contracts M id).2.2.1 c, fun _ _ => rfl⟩
        · cases q <;> exact ⟨fun _ _ _ => rfl, (ScalarIndex.interp_contracts M id).2.2.2⟩ }

end NLAlib.Ops.ElementaryTape
