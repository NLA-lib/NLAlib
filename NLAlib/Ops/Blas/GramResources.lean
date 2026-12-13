/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import NLAlib.Ops.Blas.Gram
public import NLAlib.Ops.Logic.KernelRfl
public import NLAlib.Ops.Profiles.ScalarInteger
public import NLAlib.Ops.SelectedWork
public import NLAlib.Ops.WorkspacePolynomial

/-!
# Work and scratch of the scalar row Gram product

The scalar model charges one operation for each primitive or bookkeeping instruction.
Scratch is measured in the allocation units of the Ops program, in addition to its
two supplied matrix buffers.

## Main results

* `NLAlib.Ops.PairMatrix.rowGram_work_le` bounds all counted instructions.
* `NLAlib.Ops.PairMatrix.rowGram_scalarCalls_le` separates the underlying scalar operations.
* `NLAlib.Ops.PairMatrix.rowGram_peak_le` bounds temporary storage.
-/

@[expose] public section

namespace NLAlib.Ops.PairMatrix

/-- The row Gram routine as a counted scalar program on its two supplied matrix buffers. -/
def rowGramProgram : Program ScalarOp CmpTst 2 2 := ⟨rowGram.body⟩

/-- Every successful scalar Gram product on an $n$ by $p$ matrix obeys this work bound.
Structural instructions and the full output copy are included. -/
theorem rowGram_work_le {K : Type} (f : StorageFormat) {I : Interp ScalarOp CmpTst K}
    {τ : Tape K} {formats : Fin 2 → StorageFormat} {d : Fin 2 → ℕ} {m : Mem K} {st}
    (run : exec rowGramProgram I (ScalarInteger.scalarResources f) formats τ d m = some st) :
    (ScalarInteger.scalarResources f).work st.cost ≤
      259 * d 0 ^ 2 * d 1 + 296 * d 0 * d 1 + 98 * d 0 ^ 2 +
      117 * d 0 + 3 * d 1 + 64 := by
  have h := rowGramProgram.exec_work_le_countPoly (ScalarInteger.scalarResources f)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) run
  have tree : rowGramProgram.countPoly =
      [(64, []), (3, [1]), (296, [0, 1]), (259, [0, 0, 1]), (117, [0]), (98, [0, 0])] := by
    kernel_rfl
  rw [tree] at h
  exact h.trans_eq (by poly_eval [])

/-- Select one arithmetic instruction. All rational literal loads count together. -/
def gramSelect : ScalarOp → ScalarOp → Bool
  | .lit _, .lit _ => true
  | k, o => k == o

/-- Upper bounds by scalar operation for the rectangular Gram routine. The tape ledger
counts pure scalar calls separately from structural instructions. -/
theorem rowGram_scalarCalls_le {K : Type} {R : ResourceModel ScalarOp CmpTst}
    {I : Interp ScalarOp CmpTst K} {τ : Tape K} {formats : Fin 2 → StorageFormat}
    {d : Fin 2 → ℕ} {m : Mem K} {st} (run : exec rowGramProgram I R formats τ d m = some st)
    (k : ScalarOp) :
    Count.weight (fun o _ => if gramSelect k o then 1 else 0) (fun _ _ => 0)
      (Count.original st.cost) ≤
      let n := d 0
      let p := d 1
      let lower := n * (n - 1) / 2
      let upper := lower + n
      match k with
      | .lit _ => 2 * upper + 3 * n
      | .add => 4 * upper * p
      | .sub => 2 * upper * p
      | .mul => 8 * upper * p
      | .div | .sqrt => 0
      | .neg => n * p + lower
      | .copy => (4 * p + 2) * upper + n * p + lower + 2 * n ^ 2 := by
  obtain ⟨raw, hr, _, cost⟩ := exec_original_count (p := rowGramProgram) run
  let g : ScalarOp → List ℕ → ℕ := fun o _ => if gramSelect k o then 1 else 0
  have h := evalCounted_weight_le g (fun _ _ => 0) hr
  simp only [St.init, map_zero, Nat.zero_add] at h
  rw [← stmtWeightedCost_keepCalls (sel := gramSelect k) (fun o ds ho => by simp [g, ho])] at h
  rw [← cost]
  apply h.trans
  apply le_of_eq
  change stmtWeightedCost _ _ _ [d 0, d 1, 0, 0] = _
  cases k <;>
    simp [rowGramProgram, rowGram, rowGramUpper, Hermitian.mirror, conjTranspose,
      Hermitian.conjugatePair, matMulOn, copyRoutine, copy, Pair.linearCombination,
      Stmt.keepCalls, Stmt.hasCall, stmtWeightedCost, gramSelect, IExp.eval, IExp.evalList,
      Has.inj, Stmt.ifPos, unaryMap, Stmt.alloc, g, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_range_id] <;> ring

/-- Every scalar Gram execution uses at most $2np+2n^2+10$ scratch units.
The conjugate transpose and staged result remain live during accumulation. -/
theorem rowGram_peak_le {K : Type} (f : StorageFormat) {I : Interp ScalarOp CmpTst K}
    {τ : Tape K} {formats : Fin 2 → StorageFormat} {d : Fin 2 → ℕ} {m : Mem K} {st}
    (run : exec rowGramProgram I (ScalarInteger.scalarResources f) formats τ d m = some st) :
    st.peak ≤ 2 * d 0 * d 1 + 2 * d 0 ^ 2 + 10 := by
  apply (exec_static run).2.trans
  rw [staticPeak_eq, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl), Nat.add_zero]
  apply (stmtPeak_le_workspacePoly rowGramProgram.body (Program.boundedBy_sizeBounds d)).trans_eq
  have tree : rowGramProgram.body.workspacePoly (Program.sizeBounds 2 2) =
      [(2, [0, 0]), (10, []), (2, [0, 1])] := by kernel_rfl
  rw [tree]
  poly_eval []

end NLAlib.Ops.PairMatrix
