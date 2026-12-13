/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Data.Int.Log
public import NLAlib.Ops.Profiles.ScalarIndex

/-!
# Scalar arithmetic with signed integer operations

This real-cell extension of the scalar/index profile returns signed integers in scalar cells.
Conversions inspect the stored operand exactly, including on a relative-error scalar machine.

## Main results

* `NLAlib.Ops.SignedIndex.model` extends the scalar/index model on real cells.
* `NLAlib.Ops.SignedIndex.binaryExponent_bounds` gives the dyadic interval for the exponent.
-/

@[expose] public section

namespace NLAlib.Ops.SignedIndex

/-- Exact integer-valued operations on stored reals. -/
inductive IntegerOp where
  /-- Greatest integer at most the operand. -/
  | floor
  /-- Least integer at least the operand. -/
  | ceil
  /-- Signed base-two exponent of a positive operand. -/
  | binaryExponent
  deriving DecidableEq

/-- Scalar/index operations extended by exact signed integer operations. -/
abbrev Operation := ScalarIndex.Operation ⊕ IntegerOp

/-- The signed result occupies one real cell. Exponent extraction requires a positive input. -/
noncomputable def IntegerOp.fn : IntegerOp → BlockFn ℝ
  | .floor => .un fun x => some (⌊x⌋ : ℤ)
  | .ceil => .un fun x => some (⌈x⌉ : ℤ)
  | .binaryExponent => .un fun x => if 0 < x then some (Int.log 2 x : ℝ) else none

/-- The exponent selects the half-open dyadic interval containing the stored operand. -/
theorem binaryExponent_bounds {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ Int.log 2 x ≤ x ∧ x < (2 : ℝ) ^ (Int.log 2 x + 1) := by
  exact ⟨Int.zpow_log_le_self (b := 2) (by decide) hx,
    Int.lt_zpow_succ_log_self (b := 2) (by decide) x⟩

/-- Retain the parent machine for inherited operations. -/
noncomputable def functions (M : Machine ℝ) : Operation → BlockFn ℝ :=
  Sum.elim (ScalarIndex.functions M) IntegerOp.fn

/-- Retain the parent comparison and natural-index queries. -/
noncomputable def interp (M : Machine ℝ) : Interp Operation ScalarIndex.Queries ℝ where
  call := (Interp.ofFns (Tst := ScalarIndex.Queries) (functions M)).call
  test := (ScalarIndex.interp M id).test
  index := (ScalarIndex.interp M id).index

/-- Each conversion costs one op and uses no primitive scratch cells. -/
def resources : ResourceModel Operation ScalarIndex.Queries where
  operation := Sum.elim ScalarIndex.signature (fun _ => ⟨[.cell], [.cell]⟩)
  formats := [.cell]
  testInputs q := match q with
    | .inl c => c.lens.map (fun _ => .cell)
    | .inr _ => []
  indexInputs q := match q with
    | .inl _ => []
    | .inr _ => [.cell]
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

/-- Scalar/index arithmetic and exact signed integer operations on the same real cells. -/
noncomputable def model {r b : ℕ} (P : Problem ℝ r b) (M : Machine ℝ) :
    AccessModel Operation ScalarIndex.Queries P where
  word := 0
  operation _ _ o := (functions M o).rel.spec AnyOperands
  query _ _ := Dense.queryContract id
  resources := resources
  realize _ _ _ := by
    refine ⟨interp M, ?_, ?_⟩
    · intro o
      exact Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (functions M) .total o AnyOperands
    · intro q
      rcases q with c | q
      · exact ⟨(ScalarIndex.interp_contracts M id).2.2.1 c, fun _ _ => rfl⟩
      · cases q <;> exact ⟨fun _ _ _ => rfl, (ScalarIndex.interp_contracts M id).2.2.2⟩

instance confined_model {r b : ℕ} (P : Problem ℝ r b)
    (M : Machine ℝ) : (model P M).Confined :=
  ⟨fun _ _ _ => BlockRel.confined_spec _ _, fun _ _ q => Dense.confined_queryContract id q⟩

instance uniform_model {r b : ℕ} (P : Problem ℝ r b)
    (M : Machine ℝ) : (model P M).Uniform :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

instance charged_model {r b : ℕ} (P : Problem ℝ r b)
    (M : Machine ℝ) : (model P M).Charged :=
  ⟨fun _ _ => Nat.one_pos, fun _ _ => Nat.one_pos, fun _ _ => Nat.one_pos⟩

end NLAlib.Ops.SignedIndex
