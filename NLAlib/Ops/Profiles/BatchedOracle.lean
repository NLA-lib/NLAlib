/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.RealKernels
public import NLAlib.Ops.RoutineProblem
public import NLAlib.Ops.Static

/-!
# Batched access to an unstored real matrix

Each call submits a complete block of forward probes, adjoint probes, or both.
The two inputs of a joint call are read before either answer is written. One
call counts as one pass even for an empty block. Column counts include zero
columns. Work and scratch pricing are independent of this accounting.

## Main results

* `NLAlib.Ops.IsBatchedOracle` specifies the observable products.
* `NLAlib.Ops.Count.oracleCost` counts passes, forward products and adjoint products.
* `NLAlib.Ops.RealKernels.Family.oracleModel` adds the three operations.
* `NLAlib.Ops.RealKernels.Family.oracles` isolates the unstored input.
-/

@[expose] public section

namespace NLAlib.Ops

open scoped Matrix

/-- Access to a fixed matrix. The dimensions of each call are the block widths. -/
inductive BatchedOperatorOp where
  /-- Read an input block of width `l` and write its forward products. -/
  | forward
  /-- Read an input block of width `p` and write its adjoint products. -/
  | adjoint
  /-- Read both blocks of widths `l,p` and write both products in one pass. -/
  | both
  deriving DecidableEq

namespace BatchedOperatorOp

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)

local notation "codec" => EntryCodec.scalar ℝ

/-- Exact call on packed columns. Both products of a joint call use the input
blocks supplied at entry. -/
noncomputable def kernel : BatchedOperatorOp → BlockFn ℝ
  | .forward => {
      nd := 1
      inLens := fun d => [n * d.headD 0]
      outLens := fun d => [m * d.headD 0]
      fn := fun d _ xs => match d, xs with
        | [l], [x] => some [(codec).packFinMatrix (A * (codec).matrix n l x)]
        | _, _ => none }
  | .adjoint => {
      nd := 1
      inLens := fun d => [m * d.headD 0]
      outLens := fun d => [n * d.headD 0]
      fn := fun d _ xs => match d, xs with
        | [p], [y] => some [(codec).packFinMatrix (Aᴴ * (codec).matrix m p y)]
        | _, _ => none }
  | .both => {
      nd := 2
      inLens := fun d => [n * d.headD 0, m * d.getD 1 0]
      outLens := fun d => [m * d.headD 0, n * d.getD 1 0]
      fn := fun d _ xs => match d, xs with
        | [l,p], [x,y] => some [(codec).packFinMatrix (A * (codec).matrix n l x),
            (codec).packFinMatrix (Aᴴ * (codec).matrix m p y)]
        | _, _ => none }

/-- Each input and output block is a buffer of real cells. -/
def signature : BatchedOperatorOp → OperandSignature
  | .both => ⟨[.cell, .cell], [.cell, .cell]⟩
  | _ => ⟨[.cell], [.cell]⟩

variable {l p : ℕ} (X : Matrix (Fin n) (Fin l) ℝ) (Y : Matrix (Fin m) (Fin p) ℝ)

/-- Forward calls return all products in column order. -/
theorem kernel_forward :
    (kernel A .forward).fn [l] [] [(codec).packFinMatrix X] =
      some [(codec).packFinMatrix (A * X)] := by
  simp [kernel, EntryCodec.matrix_packFinMatrix]

/-- Adjoint calls return all products in column order. -/
theorem kernel_adjoint :
    (kernel A .adjoint).fn [p] [] [(codec).packFinMatrix Y] =
      some [(codec).packFinMatrix (Aᴴ * Y)] := by
  simp [kernel, EntryCodec.matrix_packFinMatrix]

/-- The two blocks of a joint call equal the separate products. -/
theorem kernel_both :
    (kernel A .both).fn [l, p] [] [(codec).packFinMatrix X, (codec).packFinMatrix Y] =
      some [(codec).packFinMatrix (A * X), (codec).packFinMatrix (Aᴴ * Y)] := by
  simp [kernel, EntryCodec.matrix_packFinMatrix]

/-- Passes, forward columns and adjoint columns of one submitted batch. -/
def cost : BatchedOperatorOp → List ℕ → ℕ × ℕ × ℕ
  | .forward, d => (1, d.headD 0, 0)
  | .adjoint, d => (1, 0, d.headD 0)
  | .both, d => (1, d.headD 0, d.getD 1 0)

end BatchedOperatorOp

variable {Op Tst : Type}

/-- The three operations have exact block semantics for the same hidden matrix. -/
class IsBatchedOracle [Has BatchedOperatorOp Op] (I : Interp Op Tst ℝ)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop where
  /-- All three contracts hold for every well-formed input block. -/
  exact_call : ∀ o : BatchedOperatorOp,
    I.IsFn .total (Has.inj o) (o.kernel A) AnyOperands

namespace Count

variable [Has BatchedOperatorOp Op]

/-- Weight an operation count by passes, forward products and adjoint products.
Local kernels and tests contribute zero. -/
noncomputable def oracleCost : Count Op Tst →+ ℕ × ℕ × ℕ :=
  lift fun k d => match k with
    | .inl o => ((Has.proj (G := BatchedOperatorOp) o).map (·.cost d)).getD 0
    | .inr _ => 0

/-- A static operations budget bounds all three oracle costs componentwise. -/
theorem oracleCost_mono : Monotone (oracleCost (Op := Op) (Tst := Tst)) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := exists_add_of_le hab
  rw [map_add]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- A batched call charges its full submitted widths. -/
@[simp] theorem oracleCost_one (o : BatchedOperatorOp) (d : List ℕ) :
    oracleCost (Tst := Tst) (one (Has.inj o : Op) d) = o.cost d := by
  simp [oracleCost, one, lift_single]

/-- Local operations are free in the oracle counts. -/
@[simp] theorem oracleCost_local (o : Op) (d : List ℕ)
    (h : Has.proj (G := BatchedOperatorOp) o = none) :
    oracleCost (Tst := Tst) (one o d) = 0 := by
  simp [oracleCost, one, lift_single, h]

/-- Any successful counted execution respects the static oracle budget. -/
theorem oracleCost_le_of_evalCounted {K : Type} {I : Interp Op Tst K}
    {W : Op → List ℕ → ℕ} {τ : Tape K} {s : Stmt Op Tst} {ρ : Env}
    {st st' : St Op Tst K} (h : evalCounted I W τ s ρ st = some st') :
    oracleCost st'.cost ≤ oracleCost st.cost + oracleCost (stmtCost s ρ.idx) := by
  rw [← map_add]
  exact oracleCost_mono (exec_within h).2.1

end Count

namespace RealKernels.Family

variable {r b : ℕ} (F : Family Op) (D : Inputs ℝ r b)
  {m n : (Fin r → ℕ) → ℕ}
  (A : (d : Fin r → ℕ) → D.Unstored d → Matrix (Fin (m d)) (Fin (n d)) ℝ)
  (work scratch : BatchedOperatorOp → List ℕ → ℕ)

/-- Extend a fixed local family by batched access to the unstored matrix.
The work and scratch prices of the local kernels are preserved. -/
noncomputable def oracleModel : AccessModel (Op ⊕ BatchedOperatorOp) CmpTst D.problem :=
  Functional.modelWithAdm D.problem id
    (fun d x => Sum.elim F.fn (BatchedOperatorOp.kernel (A d (D.unstored d x.val.1))))
    (Sum.elim F.admissible (fun _ => AnyOperands))
    (Functional.cellResources (Sum.elim F.signature BatchedOperatorOp.signature)
      (Sum.elim F.work work) (Sum.elim F.workspace scratch))

/-- Only the three batched calls read the unstored input. Local contracts and
comparison tests are uniform over all sizes and inputs. -/
def oracles : D.Oracles (F.oracleModel D A work scratch) where
  ops := [.inr .forward, .inr .adjoint, .inr .both]
  operation o ho _ _ _ _ := by
    cases o with
    | inl => rfl
    | inr o => cases o <;> simp at ho
  query _ _ _ _ _ := rfl
  through o _ d x y h := by
    cases o with
    | inl => rfl
    | inr o =>
      change ((o.kernel (A d (D.unstored d x.val.1))).rel.spec AnyOperands) =
        ((o.kernel (A d (D.unstored d y.val.1))).rel.spec AnyOperands)
      rw [h]

/-- A model interpretation supplies the exact three-call interface. -/
theorem isBatchedOracle {d : Fin r → ℕ} {x : D.problem.Input d}
    {I : Interp (Op ⊕ BatchedOperatorOp) CmpTst ℝ}
    (h : (F.oracleModel D A work scratch).contracts d x I) :
    IsBatchedOracle I (A d (D.unstored d x.val.1)) :=
  ⟨fun o => h.1 (.inr o)⟩

/-- Local calls retain exactly their original behavior. -/
theorem isFn_local {d : Fin r → ℕ} {x : D.problem.Input d}
    {I : Interp (Op ⊕ BatchedOperatorOp) CmpTst ℝ}
    (h : (F.oracleModel D A work scratch).contracts d x I) (o : Op) :
    I.IsFn .total (.inl o) (F.fn o) (F.admissible o) :=
  h.1 (.inl o)

end RealKernels.Family
end NLAlib.Ops
