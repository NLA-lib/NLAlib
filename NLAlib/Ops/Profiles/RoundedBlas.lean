/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.ExactBlas

/-!
# Rounded scalar and sequential level-one operation model

The collection declares scalar machine functions and the standard sequential BLAS error
contracts. It contains no matrix-vector primitive or hidden matrix storage. A joint reference
is obtained by executing the proved scalar implementations of every vector operation.

## Main results

* `NLAlib.Ops.RoundedBlas.model`: the jointly realized rounded scalar/vector model.
* `NLAlib.Ops.RoundedBlas.laws`: all declared local numerical and comparison laws.
-/

@[expose] public section

namespace NLAlib.Ops.RoundedBlas

/-- Exhaustive scalar machine functions and reference vector functions. The vector functions
are replaced by the sequential scalar implementation when constructing the joint witness. -/
noncomputable def functions (M : Machine ℝ) : RCLikeBlas.Operation → BlockFn ℝ
  | .inl o => M.fn o
  | .inr o => RCLikeBlas.functions o

/-- Scalar functions and sequential rounded vector contracts, with their ordinary spatial
admission. The signature has no operation that can read an undeclared matrix operand. -/
def operation (M : Machine ℝ) (u : ℝ) : RCLikeBlas.Operation → Contract ℝ
  | .inl o => (M.fn o).rel.spec AnyOperands
  | .inr o => Standard.blasContract id (Blas.seq.err u) (fun _ => True) o

/-- A depth selects pairwise vector reductions. The default uses sequential reductions. -/
def reductionContract (M : Machine ℝ) (u : ℝ) (depth : Option ℕ) :
    RCLikeBlas.Operation → Contract ℝ :=
  match depth with
  | none => operation M u
  | some k => fun o => match o with
    | .inl a => (M.fn a).rel.spec AnyOperands
    | .inr a => Standard.blasContract id (Blas.pairwise.err u) (fun n => Nat.clog 2 n < k) a

/-- A standard scalar law supplies a joint interpretation of every rounded local contract.
All resource units are abstract cells and declared work weights, independent of an encoding. -/
noncomputable def reductionModel {r b : ℕ} (P : Problem ℝ r b)
    (M : Machine ℝ) (u : ℝ) (hM : StdModel u id M) (hu : 0 ≤ u)
    (cost : Standard.Costing) (depth : Option ℕ) : AccessModel RCLikeBlas.Operation CmpTst P where
  word := 0
  operation _ _ := reductionContract M u depth
  query _ _ := Functional.query id
  resources := ExactBlas.resources cost
  realize _ _ _ := by
    let base := Functional.interp id (functions M)
    have hs : IsScalar M base := fun o =>
      Interp.ofFns_isFn (Tst := CmpTst) (functions M) .total (.inl o) AnyOperands
    have realizeWith (profile : Profile RCLikeBlas.Operation RCLikeBlas.Operation CmpTst)
        (e : Blas1Err) (adm : ℕ → Prop)
        (contracts : ∀ o, reductionContract M u depth (.inr o) =
          Standard.blasContract id e adm o)
        (scalarContracts : ∀ o, reductionContract M u depth (.inl o) =
          (M.fn o).rel.spec AnyOperands)
        (hS : IsScalar M (base.link profile.table))
        (hB : IsBlas1 id e adm (base.link profile.table)) :
        ∀ o, (base.link profile.table).Satisfies .total o (reductionContract M u depth o) := by
      intro o
      cases o with
      | inl a => rw [scalarContracts]; exact hS a
      | inr a =>
        rw [contracts]
        cases a with
        | sum => exact hB.sum
        | dot => exact hB.dot
        | axpy => exact hB.axpy
        | nrm2 => exact hB.nrm2
        | scal => exact hB.scal
        | copy => exact hB.copy
    cases depth with
    | none =>
      obtain ⟨hS, hB⟩ := (Blas.seq_certifies hM hu (fun _ => True)).satisfies base hs
      exact ⟨_, realizeWith _ _ _ (fun _ => rfl) (fun _ => rfl) hS hB,
        fun q => ⟨(Functional.interp_contracts id (functions M)).2 q, fun _ _ => rfl⟩⟩
    | some k =>
      obtain ⟨hS, hB⟩ := (Blas.pairwise_certifies hM hu k).satisfies base hs
      exact ⟨_, realizeWith _ _ _ (fun _ => rfl) (fun _ => rfl) hS hB,
        fun q => ⟨(Functional.interp_contracts id (functions M)).2 q, fun _ _ => rfl⟩⟩

/-- The sequential rounded scalar and vector model. -/
noncomputable def model {r b : ℕ} (P : Problem ℝ r b)
    (M : Machine ℝ) (u : ℝ) (hM : StdModel u id M) (hu : 0 ≤ u)
    (cost : Standard.Costing) : AccessModel RCLikeBlas.Operation CmpTst P :=
  reductionModel P M u hM hu cost none

/-- Satisfying the declared rounded model supplies precisely the local scalar, sequential
vector and exact comparison contracts used by stored algorithms. -/
theorem laws {r b : ℕ} {P : Problem ℝ r b} {M : Machine ℝ} {u : ℝ}
    {hM : StdModel u id M} {hu : 0 ≤ u} {cost : Standard.Costing}
    {d : Fin r → ℕ} {x : P.Input d} {I : Interp RCLikeBlas.Operation CmpTst ℝ}
    (h : (model P M u hM hu cost).contracts d x I) :
    IsScalar M I ∧ IsBlas1 id (Blas.seq.err u) (fun _ => True) I ∧ IsCmp id I := by
  refine ⟨fun o => h.1 (.inl o), ?_, ?_⟩
  · exact ⟨h.1 (.inr .sum), h.1 (.inr .dot), h.1 (.inr .axpy), h.1 (.inr .nrm2),
      h.1 (.inr .scal), h.1 (.inr .copy)⟩
  · intro q d a mem xs hr
    exact (h.2 q).1 d a mem xs hr

end NLAlib.Ops.RoundedBlas
