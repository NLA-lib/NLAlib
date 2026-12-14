/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Examples.NoisyLinked
public import NLAlib.Ops.Examples.Hutch
public import NLAlib.Ops.Examples.Bilinear
public import NLAlib.Ops.Profiles.SingletonOracle

/-!
# Batched access for the randomized vector examples

A streaming estimator keeps one probe at a time. Its queries are independent
of past responses even though it sends them in separate passes.

## Main results

* `NLAlib.Ops.Examples.Batched.traceSum_meets` and
  `NLAlib.Ops.Examples.Batched.traceSum_oracleCost` certify the result and query budget.
* `NLAlib.Ops.Examples.Batched.noisyProduct_meets` and
  `NLAlib.Ops.Examples.Batched.noisyProduct_oracleCost` certify the result and query budget.
* `NLAlib.Ops.Examples.Batched.form_meets` and
  `NLAlib.Ops.Examples.Batched.form_oracleCost` certify the result and query budget.
-/

@[expose] public section

namespace NLAlib.Ops.Examples.Batched

open SingletonOracle

/-- The local alphabet excludes the old matrix call. -/
abbrev LocalOp := {o : ROp // o ≠ .operator .matvec}

/-- The only matrix operations are batch requests. -/
abbrev Operation := LocalOp ⊕ BatchedOperatorOp

/-- Route all matrix access through the common width-one adapter. -/
def route : Table ROp Operation CmpTst := fun o =>
  if h : o ≠ .operator .matvec then .inr (.inl ⟨o, h⟩)
  else .inl (column (.inr .forward)).impl

variable {I : Interp Operation CmpTst ℝ} {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- Exact local contracts for the original random and vector kernels. -/
structure Kernels (n : ℕ) (I : Interp Operation CmpTst ℝ) : Prop where
  /-- Single sample. -/
  draw : I.IsFn .total (.inl ⟨.draw, by decide⟩) (.draw Stream.gauss) AnyOperands
  /-- Probe vector. -/
  gauss : I.Satisfies .total (.inl ⟨.gauss, by decide⟩)
    ((drawRel Stream.gauss).spec (OutApart (· = n)))
  /-- Inner product. -/
  dot : I.Satisfies .total (.inl ⟨.dot, by decide⟩) ((dotExactRel id).spec (OutApart (· = n)))
  /-- Accumulation. -/
  add : I.Satisfies .total (.inl ⟨.add, by decide⟩) ((addExRel id).spec AnyOperands)
  /-- Euclidean norm. -/
  nrm2 : I.Satisfies .total (.inl ⟨.nrm2, by decide⟩)
    ((nrm2ExactRel id).spec (OutApart (· = n)))
  /-- Constant multiplication. -/
  mulc : ∀ q, I.Satisfies .total (.inl ⟨.mulc q, by simp⟩) ((mulcRel id q).spec AnyOperands)
  /-- Vector update. -/
  axpy : I.Satisfies .total (.inl ⟨.axpy, by decide⟩) ((axpyExactRel id).spec (InPlace (· = n)))

variable [h : IsBatchedOracle I A]

/-- The matrix contract follows solely from the batched oracle. -/
theorem randLin (hk : Kernels n I) : IsRandLin id A (I.link route) where
  draw := Interp.link_satisfies_kept rfl hk.draw
  gauss := Interp.link_satisfies_kept rfl hk.gauss
  dot := Interp.link_satisfies_kept rfl hk.dot
  add := Interp.link_satisfies_kept rfl hk.add
  nrm2 := Interp.link_satisfies_kept rfl hk.nrm2
  axpy := Interp.link_satisfies_kept rfl hk.axpy
  mulc q := Interp.link_satisfies_kept rfl (hk.mulc q)
  matvec := Interp.link_satisfies rfl (satisfies (h.exact_call .forward))

/-- Streaming trace accumulator. -/
def traceSum (n : ℕ) : Routine Operation CmpTst :=
  (hutchRoutine n).link route

/-- The accumulator uses the same tape windows and quadratic forms. -/
theorem traceSum_meets (hk : Kernels n I) :
    (traceSum n).Meets I (Routine.Spec.ofRel (hutchRel id A) fun d => d.getD 1 0 = n) :=
  (hutchRoutine_meets (randLin (A := A) hk)).of_link

/-- Noisy matvec from an exact forward batch and local randomness. -/
def noisyProduct (σ : ℚ) : Routine Operation CmpTst :=
  (nmvRoutine σ).link route

/-- The returned product includes the prescribed norm-scaled noise. -/
theorem noisyProduct_meets (hk : Kernels n I) (σ : ℚ) :
    (noisyProduct σ).Meets I
      (Routine.Spec.ofRel (nmvRel id (noiseFn id A σ)) fun d => d.headD 0 = n) :=
  (nmvRoutine_meets (randLin (A := A) hk) σ).of_link

private theorem localCost (o : LocalOp) (d : List ℕ) :
    Count.oracleCost (Count.one (.inl o : Operation) d (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

private theorem charged :
    Count.oracleCost (Count.one (.inr .forward : Operation) [1] (Tst := CmpTst)) =
      (1, 1, 0) := Count.oracleCost_one .forward [1]

/-- One forward pass per streamed probe. -/
theorem traceSum_oracleCost (n N x y : ℕ) :
    Count.oracleCost (stmtCost (traceSum n).body [N, n, x, y]) = (N, N, 0) := by
  simp [traceSum, Routine.link, hutchRoutine, hutch, Stmt.link, route, column, Routine.impl,
    routineNF, stmtCost, useCost, localCost, Impl.Fits, charged]

/-- The noise model adds no matrix accesses. -/
theorem noisyProduct_oracleCost (σ : ℚ) (n x y : ℕ) :
    Count.oracleCost (stmtCost (noisyProduct σ).body [n, x, y]) = (1, 1, 0) := by
  simp [noisyProduct, Routine.link, nmvRoutine, nmvTree, Stmt.link, route, column, Routine.impl,
    routineNF, stmtCost, useCost, localCost, Impl.Fits, charged]

/-- Local scalar and vector operations together with batch access. -/
abbrev FormOp := (ScalarOp ⊕ Blas1Op) ⊕ BatchedOperatorOp

instance : Has ScalarOp FormOp := Has.sumLeft _ _ _ inferInstance
instance : Has Blas1Op FormOp := Has.sumLeft _ _ _ inferInstance

/-- A rectangular bilinear form using the vector part of the oracle model. -/
def form (m n : ℕ) : Routine FormOp CmpTst :=
  (bilinearRoutine (Op := Standard.Operation) m n).link table

/-- A local dot product and one exact forward query realize the bilinear form. -/
theorem form_meets {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {J : Interp FormOp CmpTst ℝ} [IsBatchedOracle J B] (hk : Local J) :
    (form m n).Meets J
      (Routine.Spec.ofRel (bilinearRel id B 0) fun d => d = [m, n]) :=
  (bilinearRoutine_meets (matvec (A := B)) hk.blas_link.dot_zero trivial).of_link

/-- The dot product adds no matrix accesses. -/
theorem form_oracleCost (m n x y z : ℕ) :
    Count.oracleCost (stmtCost (form m n).body [m, n, x, y, z]) ≤ (1, 1, 0) := by
  refine (Count.oracleCost_mono (count_le (Op := FormOp)
    (bilinearRoutine (Op := Standard.Operation) (Tst := CmpTst) m n) [m, n, x, y, z])).trans ?_
  have hd : Count.oracleCost (price (Op := FormOp) (Tst := CmpTst)
      (Has.inj Blas1Op.dot) [m]) = 0 := Count.oracleCost_local _ _ rfl
  simp only [bilinearRoutine, stmtCost_bilinear, bilinearCount, map_add, Count.substitute_one,
    hd, add_zero]
  exact (Count.oracleCost_one .forward [1]).le

end NLAlib.Ops.Examples.Batched
