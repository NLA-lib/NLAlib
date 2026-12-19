/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Catalog.Sampling
public import NLAlib.Ops.RoutineProblem
public import NLAlib.Ops.Cert

/-!
# Tape access for a fixed operation model

The extended interpreter retains the original operations and queries. A draw writes
one word into a cell and advances the shared cursor. The distribution of the tape
is a hypothesis of the randomized result.

## Main results

* `NLAlib.Ops.AccessModel.withSamples` extends the model with priced draws.
* `NLAlib.Ops.Inputs.Oracles.withSamples` preserves the hidden-input boundary.
-/

@[expose] public section

namespace NLAlib.Ops

variable {K Op Tst : Type} {r b : ℕ} {P : Problem K r b}

/-- Keep the base format discipline and prices. One draw uses a cell destination,
costs the supplied work and span and reserves no extra scratch. -/
def ResourceModel.withSamples (R : ResourceModel Op Tst) (price : ℕ) :
    ResourceModel (Op ⊕ SampleOp) Tst where
  formats := R.formats
  operation := Sum.elim R.operation (fun _ => ⟨[], [.cell]⟩)
  testInputs := R.testInputs
  indexInputs := R.indexInputs
  workspace := Sum.elim R.workspace (fun _ _ => 0)
  queryWorkspace := R.queryWorkspace
  operationWork := Sum.elim R.operationWork (fun _ _ => price)
  operationSpan := Sum.elim R.operationSpan (fun _ _ => price)
  queryWork := R.queryWork
  querySpan := R.querySpan
  coreWork := R.coreWork
  coreSpan := R.coreSpan
  operation_span_le o d := by
    cases o with
    | inl op => exact R.operation_span_le op d
    | inr => exact le_rfl
  query_span_le := R.query_span_le
  core_span_le := R.core_span_le

/-- Retain each instruction of the base program in the enlarged signature. -/
def sampleInclusion : Table Op (Op ⊕ SampleOp) Tst := fun o => .inr (.inl o)

/-- Add reads of the named streams to any model. The old and new operations act
on the same memory and tape, including the same cursor. -/
def AccessModel.withSamples (M : AccessModel Op Tst P) (price : ℕ) :
    AccessModel (Op ⊕ SampleOp) Tst P where
  word := M.word
  operation d x := Sum.elim (M.operation d x)
    (fun o => (BlockFn.draw (K := K) (sampleStream o)).rel.spec AnyOperands)
  query := M.query
  resources := M.resources.withSamples price
  realize d hd x := by
    obtain ⟨I, hI, hq⟩ := M.realize d hd x
    let S : Interp SampleOp Tst K := Interp.ofFns (fun o => .draw (sampleStream o))
    refine ⟨⟨Sum.elim I.call S.call, I.test, I.index⟩, ?_, hq⟩
    rintro (o | s)
    · exact hI o
    · cases s with
      | draw stream => exact isSample_ofFns (Tst := Tst) (K := K) stream

instance AccessModel.confined_withSamples (M : AccessModel Op Tst P) [h : M.Confined]
    (price : ℕ) : (M.withSamples price).Confined where
  operation d x o := by
    cases o with
    | inl a => exact h.operation d x a
    | inr s => exact BlockRel.confined_spec (BlockFn.draw (sampleStream s)).rel AnyOperands
  query := h.query

variable {M : AccessModel Op Tst P} {price : ℕ} {d : Fin r → ℕ} {x : P.Input d}
  {I : Interp (Op ⊕ SampleOp) Tst K}

/-- Restricting an extended interpretation gives all the original contracts. -/
theorem AccessModel.contracts_of_withSamples (h : (M.withSamples price).contracts d x I) :
    M.contracts d x (I.link sampleInclusion) :=
  ⟨fun o => Interp.link_satisfies_kept rfl (h.1 (.inl o)), h.2⟩

/-- The new instructions read the specified streams. -/
theorem AccessModel.isSample_of_withSamples (h : (M.withSamples price).contracts d x I) :
    IsSample I :=
  fun stream => h.1 (.inr (.draw stream))

/-- Sampling gives no additional access to the unstored part of the input. -/
def Inputs.Oracles.withSamples {D : Inputs K r b} {L : AccessModel Op Tst D.problem}
    (O : D.Oracles L) (price : ℕ) : D.Oracles (L.withSamples price) where
  ops := O.ops.map Sum.inl
  operation o ho d x d' x' := by
    cases o with
    | inl a => exact O.operation a (fun ha => ho (List.mem_map_of_mem ha)) d x d' x'
    | inr => rfl
  query := O.query
  through o ho d X Y h := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    exact O.through a ha d X Y h

end NLAlib.Ops
