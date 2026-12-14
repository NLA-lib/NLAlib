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

* `NLAlib.Ops.BatchedOperatorOp.matvec` and `NLAlib.Ops.BatchedOperatorOp.rmatvec`
  take the ordinary matrix dimensions and vector buffers. The caller supplies no width.
* `NLAlib.Ops.SingletonOracle.satisfies` implements the vector contract.
* `NLAlib.Ops.SingletonOracle.table` links scalar and BLAS programs to batched access.
-/

@[expose] public section

namespace NLAlib.Ops

namespace SingletonOracle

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

/-- A single product writes only the destination vector and preserves the tape. -/
theorem column_writes {o : Op} {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℝ}
    {τ : Tape ℝ} {μ : Mem ℝ} {x y : ℕ × ℕ} {v : Fin b → ℝ}
    (ho : I.IsFn .total o (BatchedOperatorOp.kernel A .forward) AnyOperands)
    (hlive : μ.Live [x, y]) (hxs : μ.store.readBlock x.1 x.2 b = some (List.ofFn v))
    (hroom : y.2 + a ≤ μ.store.len y.1) :
    Writes .total I τ (column o).body (Env.frame [a, b] [x, y])
      (Store.inBlock y.1 y.2 a)
      (fun t => t.pos = μ.pos ∧ t.store.readBlock y.1 y.2 a = some (List.ofFn (A *ᵥ v))) μ := by
  let X : Matrix (Fin b) (Fin 1) ℝ := Matrix.of fun i _ => v i
  have hx := Store.readBlock_scalar_matrix_of_columns (s := μ.store)
    (b := x.1) (off := x.2) X (by
      intro j
      have hj : j.val = 0 := by omega
      change μ.store.readBlock x.1 (x.2 + j.val * b) b = some (List.ofFn (v))
      simpa [hj] using hxs)
  refine (writes_call_fn1 ho (d := [1]) (a := [x]) (z := y) (l := a)
    (xs := [(codec).packFinMatrix X]) rfl rfl rfl rfl ?_ trivial hlive ?_
    (BatchedOperatorOp.kernel_forward A X) ?_ hroom).mono le_rfl ?_
  · simp [BatchedOperatorOp.kernel]
  · simp only [one_mul] at hx
    simp [BatchedOperatorOp.kernel, Mem.readBlocks, hx]
  · simp [EntryCodec.scalar]
  intro t _ hp
  have ht := Store.readBlock_scalar_matrix_column (A := A * X) (by simpa using hp.2 :
    t.store.readBlock y.1 y.2 (1 * a) = _) 0
  simp only [Fin.val_zero, zero_mul, add_zero] at ht
  exact ⟨hp.1, ht⟩

/-- A single packed column has the original vector representation, even at size zero. -/
theorem column_meets {o : Op} {A : Matrix (Fin m) (Fin n) ℝ}
    (ho : I.IsFn .total o (BatchedOperatorOp.kernel A .forward) AnyOperands) :
    (column o).Meets I (Routine.Spec.ofRel (matvecRel id A) (· = [m, n])) := by
  routine_intro [a, b] (x, y) reads (xs)
  rename' m => μ
  obtain ⟨rfl, rfl⟩ : a = m ∧ b = n := by simpa using hpre.1
  have hx : μ.store.readBlock x.1 x.2 b = some (List.ofFn (decv id b xs)) := by
    rwa [ofFn_decv (Store.length_of_readBlock hxs)]
  refine (column_writes (τ := τ) ho hlive hx hroom).mono le_sup_left ?_
  intro t _ hp
  refine ⟨hp.1, [List.ofFn (A *ᵥ decv id b xs)], ?_, ?_⟩
  · exact Mem.readBlocks_cons_eq_some.mpr ⟨_, [], hp.2, rfl, rfl⟩
  · change decv id a (List.ofFn _) = _
    rw [decv_ofFn]

/-- The vector contract follows from one forward call, or one adjoint call for the
transposed matrix. The linked code never reads matrix entries directly. -/
theorem satisfies {o : Op} {A : Matrix (Fin m) (Fin n) ℝ}
    (ho : I.IsFn .total o (BatchedOperatorOp.kernel A .forward) AnyOperands) :
    (column o).impl.Satisfies I .total ((matvecRel id A).spec (MatvecOperands m n)) :=
  (column_meets ho).satisfies_ofRel (implements_column o A) fun _ _ _ h => h.2.1.1

end SingletonOracle

namespace BatchedOperatorOp

open scoped Matrix

variable {Op Tst : Type} [Has BatchedOperatorOp Op]

/-- Compute the forward product. Use `run matvec [m, n] (x, y)` for an
`m × n` matrix, an input of length `n` and an output of length `m`. -/
def matvec : Routine Op Tst :=
  SingletonOracle.column (Has.inj BatchedOperatorOp.forward)

/-- Compute the adjoint product. Use `run rmatvec [n, m] (x, y)` with
the dimensions of the adjoint, so the input has length `m`. -/
def rmatvec : Routine Op Tst :=
  SingletonOracle.column (Has.inj BatchedOperatorOp.adjoint)

variable {m n : ℕ} {I : Interp Op Tst ℝ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- Vector access requires only the batched oracle contract. -/
theorem matvec_meets [h : IsBatchedOracle I A] :
    matvec.Meets I (Routine.Spec.ofRel (matvecRel id A) (· = [m, n])) :=
  SingletonOracle.column_meets (h.exact_call .forward)

/-- The adjoint uses the same oracle as the forward product. -/
theorem rmatvec_meets [h : IsBatchedOracle I A] :
    rmatvec.Meets I (Routine.Spec.ofRel (matvecRel id Aᴴ) (· = [n, m])) :=
  SingletonOracle.column_meets (A := Aᴴ) (h.exact_call .adjoint)

/-- One forward column and one pass, independent of dimensions and offsets. -/
@[simp] theorem matvec_oracleCost (m n x y : ℕ) :
    Count.oracleCost (stmtCost (matvec (Op := Op) (Tst := Tst)).body [m, n, x, y]) =
      (1, 1, 0) :=
  Count.oracleCost_one .forward [1]

/-- One adjoint column and one pass, independent of dimensions and offsets. -/
@[simp] theorem rmatvec_oracleCost (m n x y : ℕ) :
    Count.oracleCost (stmtCost (rmatvec (Op := Op) (Tst := Tst)).body [n, m, x, y]) =
      (1, 0, 1) :=
  Count.oracleCost_one .adjoint [1]

end BatchedOperatorOp

namespace SingletonOracle

variable {Op Tst : Type} {m n : ℕ} {I : Interp Op Tst ℝ}
variable [Has ScalarOp Op] [Has Blas1Op Op] [Has BatchedOperatorOp Op]

/-- Keep local arithmetic intact and implement every matvec by one forward batch. -/
def table : Table Standard.Operation Op Tst
  | .scalar o => .inr (Has.inj o)
  | .blas o => .inr (Has.inj o)
  | .matvec => .inl BatchedOperatorOp.matvec.impl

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

end SingletonOracle

end NLAlib.Ops
