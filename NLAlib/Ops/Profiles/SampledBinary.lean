/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.ScalarArithmetic
public import NLAlib.Ops.Profiles.ScalarIndex
public import NLAlib.Ops.Catalog.Sampling

/-!
# Binary arithmetic with sample streams and bounded index queries

A scalar format fixes every scalar operation. Index literals and scalar casts are
explicit. The former requires exact representation in this homogeneous word model.
A sample reads one word from its named tape stream.

## Main definitions

* `NLAlib.Ops.SampledBinary.model` jointly realizes the word, sampling and index contracts.
* `NLAlib.Ops.SampledBinary.resources` charges one op for every executed instruction.
-/

@[expose] public section

namespace NLAlib.Ops.SampledBinary

open ScalarArithmetic

/-- The binary scalar families, explicit tape draws and index operations. -/
abbrev Operation := (BasicOp ⊕ BinaryOp) ⊕ (SampleOp ⊕ IndexOp)

/-- One output word and the declared input words of each primitive. -/
def signature : Operation → OperandSignature
  | .inl (.inl (.lit _)) | .inr (.inl _) => ⟨[], [.cell]⟩
  | .inl (.inl .neg) | .inl (.inl .copy) => ⟨[.cell], [.cell]⟩
  | .inl (.inl _) | .inl (.inr .scaleB) => ⟨[.cell, .cell], [.cell]⟩
  | .inl (.inr _) => ⟨[.cell], [.cell]⟩
  | .inr (.inr o) => o.signature .cell

/-- Unit work and sequential span per instruction, zero primitive workspace. -/
def resources : ResourceModel Operation ScalarIndex.Queries where
  formats := [.cell]
  operation := signature
  testInputs := ScalarIndex.resources.testInputs
  indexInputs := ScalarIndex.resources.indexInputs
  workspace _ _ := 0
  queryWorkspace _ _ := 0
  operationWork _ _ := 1
  operationSpan _ _ := 1
  queryWork _ _ := 1
  querySpan _ _ := 1
  coreWork _ _ := 1
  coreSpan _ _ := 1
  operation_span_le _ _ := le_rfl
  query_span_le _ _ := le_rfl
  core_span_le _ _ := le_rfl

/-- Format constant bounding the negative binary exponent of every positive stored
request. It depends only on the word format and can be fixed before any program runs. -/
noncomputable def requestExponent {K : Type} (F : WordFormat K) : ℕ := by
  classical
  letI := F.finite
  letI := Fintype.ofFinite K
  exact Finset.univ.sup (fun x : K => (-(Int.log 2 |F.decode x|)).toNat)

/-- Every positive request represented by this format is at least two to the power
minus its request exponent. -/
theorem requestExponent_le_word {K : Type} (F : WordFormat K) (x : K) (hx : 0 < F.decode x) :
    (2 : ℝ) ^ (-(requestExponent F : ℤ)) ≤ F.decode x := by
  classical
  let := F.finite
  let := Fintype.ofFinite K
  have h : (-(Int.log 2 |F.decode x|)).toNat ≤ requestExponent F :=
    Finset.le_sup (f := fun y : K => (-(Int.log 2 |F.decode y|)).toNat) (Finset.mem_univ x)
  rw [abs_of_pos hx] at h
  calc
    _ ≤ (2 : ℝ) ^ Int.log 2 (F.decode x) := zpow_le_zpow_right₀ one_le_two (by omega)
    _ ≤ F.decode x := Int.zpow_log_le_self (by norm_num : 1 < 2) hx

/-- Exhaustive interpretation of each call on words already in storage. -/
noncomputable def functions {K : Type} (F : WordFormat K) : Operation → BlockFn K
  | .inl o => ((basic F).sum (binary F)).fn o
  | .inr (.inl (.draw stream)) => .draw stream
  | .inr (.inr .copy) => .un some
  | .inr (.inr i) => {
      nd := 1, inLens := fun _ => [], outLens := fun _ => [1]
      fn := fun d _ _ => (match i with
        | .lit => F.integer ↑(d.headD 0)
        | .toScalar => F.round ↑(d.headD 0)
        | .copy => none).map fun w => [[w]] }

/-- Execute the named binary primitives with comparisons on decoded words and
bounded conversions to natural indices. -/
noncomputable def interp {K : Type} (F : WordFormat K) :
    Interp Operation ScalarIndex.Queries K where
  call := (Interp.ofFns (Tst := ScalarIndex.Queries) (functions F)).call
  test q _ a m := match q with
    | .inl c => (m.readBlocks a c.lens).map (c.fn F.decode)
    | .inr _ => none
  index q a m := match q with
    | .inl _ => none
    | .inr _ => (m.readBlocks a (a.map fun _ => 1)).bind fun xs => toNatFn F.decode xs.flatten

/-- All primitive meanings are fixed by the format, including the reference interpretation
and the per-call price. The random law of the tape is a separate theorem hypothesis. -/
noncomputable def model {K : Type} [Inhabited K] {r b : ℕ} (P : Problem K r b) (F : WordFormat K) :
    AccessModel Operation ScalarIndex.Queries P where
  word := default
  operation _ _ o := (functions F o).rel.spec AnyOperands
  query _ _ := Dense.queryContract F.decode
  resources := resources
  realize _ _ _ := by
    refine ⟨interp F, ?_, ?_⟩
    · intro o
      exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (functions F) .total o AnyOperands
    · intro q
      rcases q with c | i
      · refine ⟨?_, fun _ _ => rfl⟩
        intro d a m xs h
        change (m.readBlocks a c.lens).map _ = _
        rw [h]; rfl
      · cases i <;> refine ⟨fun _ _ _ => rfl, ?_⟩ <;> intro a m xs h <;>
          change (m.readBlocks a (a.map fun _ => 1)).bind _ = _ <;> rw [h] <;> rfl

end NLAlib.Ops.SampledBinary
