/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.LinkCount
public import NLAlib.Ops.Profiles.BatchedOracle
public import NLAlib.Ops.Profiles.StoredRoutine
public import NLAlib.Ops.Logic.EntryColumn
public import NLAlib.Ops.Logic.Functional
public import NLAlib.Ops.Logic.RCLikeBlasReal

/-!
# Vector products as singleton batches

A vector occupies exactly one packed column. The source contract checks the
matrix dimensions and requires separated operands. The target call submits
width one to the same hidden matrix, with no matrix buffer or new workspace.

## Main results

* `NLAlib.Ops.SingletonOracle.satisfies` implements the vector contract.
* `NLAlib.Ops.SingletonOracle.table` links scalar and BLAS programs to batched access.
-/

@[expose] public section

namespace NLAlib.Ops.SingletonOracle

open scoped Matrix

variable {Op Tst : Type} {m n : ℕ} {I : Interp Op Tst ℝ}

/-- Adapt the dimension arguments of a single vector call to a block of width one. -/
def column (o : Op) : Routine Op Tst :=
  routine% [m, n] (x : n) → (y : m) {
    call (o) [1] (x) → (y)
  }

private theorem implements_column (o : Op) (A : Matrix (Fin m) (Fin n) ℝ) :
    (column o (Tst := Tst)).Implements (matvecRel id A) (MatvecOperands m n)
      (fun ins outs => ins ++ outs) := by
  implements [a, b] (x) → (y) with hadm

local notation "codec" => EntryCodec.scalar ℝ

/-- A single packed column has the original vector representation, even at size zero. -/
theorem column_meets {o : Op} {A : Matrix (Fin m) (Fin n) ℝ}
    (ho : I.IsFn .total o (BatchedOperatorOp.kernel A .forward) AnyOperands) :
    (column o).Meets I (Routine.Spec.ofRel (matvecRel id A) (· = [m, n])) := by
  routine_intro [a, b] (x, y) reads (xs)
  rename' m => μ
  obtain ⟨rfl, rfl⟩ : a = m ∧ b = n := by simpa using hpre.1
  let X : Matrix (Fin b) (Fin 1) ℝ := Matrix.of fun i _ => decv id b xs i
  have hx := Store.readBlock_scalar_matrix_of_columns (s := μ.store)
    (b := x.1) (off := x.2) X (by
      intro j
      have hj : j.val = 0 := by omega
      change μ.store.readBlock x.1 (x.2 + j.val * b) b = some (List.ofFn (decv id b xs))
      simpa [hj, ofFn_decv (Store.length_of_readBlock hxs)] using hxs)
  refine (writes_call_fn1 ho (d := [1]) (a := [x]) (z := y) (l := a)
    (xs := [(codec).packFinMatrix X]) rfl rfl rfl rfl ?_ trivial hlive ?_
    (BatchedOperatorOp.kernel_forward A X) ?_ hroom).mono le_sup_left ?_
  · simp [BatchedOperatorOp.kernel]
  · simp only [one_mul] at hx
    simp [BatchedOperatorOp.kernel, Mem.readBlocks, hx]
  · simp [EntryCodec.scalar]
  intro t _ hp
  have ht := Store.readBlock_scalar_matrix_column (A := A * X) (by simpa using hp.2 :
    t.store.readBlock y.1 y.2 (1 * a) = _) 0
  refine ⟨hp.1, [List.ofFn ((A * X).col 0)], ?_, ?_⟩
  · exact Mem.readBlocks_cons_eq_some.mpr ⟨_, [], by simpa using ht, rfl, rfl⟩
  · change decv id a (List.ofFn _) = _
    rw [decv_ofFn]
    rfl

/-- The vector contract follows from one forward call, or one adjoint call for the
transposed matrix. The linked code never reads matrix entries directly. -/
theorem satisfies {o : Op} {A : Matrix (Fin m) (Fin n) ℝ}
    (ho : I.IsFn .total o (BatchedOperatorOp.kernel A .forward) AnyOperands) :
    (column o).impl.Satisfies I .total ((matvecRel id A).spec (MatvecOperands m n)) :=
  (column_meets ho).satisfies_ofRel (implements_column o A) fun _ _ _ h => h.2.1.1

variable [Has ScalarOp Op] [Has Blas1Op Op] [Has BatchedOperatorOp Op]

/-- Keep local arithmetic intact and implement every matvec by one forward batch. -/
def table : Table Standard.Operation Op Tst
  | .scalar o => .inr (Has.inj o)
  | .blas o => .inr (Has.inj o)
  | .matvec => .inl (column (Has.inj BatchedOperatorOp.forward)).impl

/-- The exact operator seen by a vector solver is the hidden matrix itself. -/
theorem matvec {A : Matrix (Fin m) (Fin n) ℝ} [h : IsBatchedOracle I A] :
    IsExactMatvec id A (I.link table) :=
  Interp.link_satisfies rfl (satisfies (h.exact_call .forward))

/-- Local real arithmetic and comparisons suffice for the vector-level solver contracts. -/
structure Local (I : Interp Op CmpTst ℝ) : Prop where
  /-- Scalar calls are exact. -/
  scalar : IsScalar exactMachine I
  /-- The real BLAS operations act on local buffers. -/
  blas : RCLikeBlas.IsExact I
  /-- Tests use the stored real values. -/
  cmp : IsCmp id I

variable {J : Interp Op CmpTst ℝ}

/-- Scalar gates retain their exact interpretation under linking. -/
theorem Local.scalar_link (h : Local J) : IsScalar exactMachine (J.link table) :=
  fun o => Interp.link_satisfies_kept rfl (h.scalar o)

/-- The unchanged vector gates supply the ordinary six BLAS contracts. -/
theorem Local.blas_link (h : Local J) :
    IsExactBlas1 id (fun _ => True) (J.link table) := by
  have hb : RCLikeBlas.IsExact (J.link table) :=
    fun o => Interp.link_satisfies_kept rfl (h.blas o)
  exact hb.toExactBlas1

/-- Tests neither query the oracle nor change meaning. -/
theorem Local.cmp_link (h : Local J) : IsCmp id (J.link table) := h.cmp

/-- Local calls keep their dimensions. A vector call becomes one width-one batch. -/
noncomputable def price : Standard.Operation → List ℕ → Count Op Tst
  | .scalar o, d => Count.one (Has.inj o) d
  | .blas o, d => Count.one (Has.inj o) d
  | .matvec, _ => Count.one (Has.inj BatchedOperatorOp.forward) [1]

/-- All operand offsets have the same charge. -/
theorem prices : (table (Op := Op) (Tst := Tst)).Prices price := by
  intro o d
  cases o with
  | scalar | blas => exact le_rfl
  | matvec => exact fun _ => le_rfl

/-- The linked routine keeps the full source arithmetic budget with repriced matvecs. -/
theorem count_le (R : Routine Standard.Operation Tst) (idx : List ℕ) :
    stmtCost (R.link (table (Op := Op))).body idx ≤
      Count.substitute price (stmtCost R.body idx) :=
  stmtCost_link_le prices _ _

/-- No new allocations are required to view one vector as a block. -/
theorem peak_le (R : Routine Standard.Operation Tst) (idx : List ℕ) :
    stmtPeak (fun _ _ => 0) (R.link (table (Op := Op))).body idx ≤
      stmtPeak (fun _ _ => 0) R.body idx := by
  apply stmtPeak_link_le_zero_add table 0
  intro o r he idx
  cases o <;> simp [table] at he
  subst r
  rfl

end NLAlib.Ops.SingletonOracle
