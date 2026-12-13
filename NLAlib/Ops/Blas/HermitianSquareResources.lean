/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Blas.GramResources

/-!
# Resource bounds of the dedicated Hermitian square

## Main results

* `NLAlib.Ops.PairMatrix.hermitianSquare_work_le` bounds the total scalar work.
* `NLAlib.Ops.PairMatrix.hermitianSquare_scalarCalls_le` gives per-primitive bounds.
* `NLAlib.Ops.PairMatrix.hermitianSquare_peak_le` bounds peak auxiliary storage.
-/

@[expose] public section

namespace NLAlib.Ops.PairMatrix

/-- Counted scalar program for the dedicated Hermitian square. -/
def hermitianSquareProgram : Program ScalarOp CmpTst 1 2 := ⟨hermitianSquare.body⟩

/-- Every successful Hermitian square on a matrix of order $n$ obeys this work bound.
Structural instructions and the full output copy are included. -/
theorem hermitianSquare_work_le {K : Type} (f : StorageFormat) {I : Interp ScalarOp CmpTst K}
    {τ : Tape K} {formats : Fin 2 → StorageFormat} {d : Fin 1 → ℕ} {m : Mem K} {st}
    (run : exec hermitianSquareProgram I (ScalarInteger.scalarResources f)
      formats τ d m = some st) :
    (ScalarInteger.scalarResources f).work st.cost ≤
      259 * d 0 ^ 3 + 357 * d 0 ^ 2 + 117 * d 0 + 47 := by
  have h := hermitianSquareProgram.exec_work_le_countPoly (ScalarInteger.scalarResources f)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl) run
  have tree : hermitianSquareProgram.countPoly =
      [(47, []), (357, [0, 0]), (117, [0]), (259, [0, 0, 0])] := by
    kernel_rfl
  rw [tree] at h
  exact h.trans_eq (by poly_eval [])

/-- Upper bounds by scalar operation for the Hermitian square. The execution count
counts pure scalar calls separately from structural instructions. -/
theorem hermitianSquare_scalarCalls_le {K : Type} {R : ResourceModel ScalarOp CmpTst}
    {I : Interp ScalarOp CmpTst K} {τ : Tape K} {formats : Fin 2 → StorageFormat}
    {d : Fin 1 → ℕ} {m : Mem K} {st} (run : exec hermitianSquareProgram I R formats τ d m = some st)
    (k : ScalarOp) :
    Count.weight (fun o _ => if gramSelect k o then 1 else 0) (fun _ _ => 0)
      (Count.original st.cost) ≤
      let n := d 0
      let lower := n * (n - 1) / 2
      let upper := lower + n
      match k with
      | .lit _ => 2 * upper + 3 * n
      | .add => 4 * upper * n
      | .sub => 2 * upper * n
      | .mul => 8 * upper * n
      | .div | .sqrt => 0
      | .neg => lower
      | .copy => (4 * n + 2) * upper + lower + 2 * n ^ 2 := by
  obtain ⟨raw, hr, _, cost⟩ := exec_original_count (p := hermitianSquareProgram) run
  let g : ScalarOp → List ℕ → ℕ := fun o _ => if gramSelect k o then 1 else 0
  have h := evalCounted_weight_le g (fun _ _ => 0) hr
  simp only [St.init, map_zero, Nat.zero_add] at h
  rw [← stmtWeightedCost_keepCalls (sel := gramSelect k) (fun o ds ho => by simp [g, ho])] at h
  rw [← cost]
  apply h.trans
  apply le_of_eq
  change stmtWeightedCost _ _ _ [d 0, 0, 0] = _
  cases k <;>
    simp [hermitianSquareProgram, hermitianSquare, rowGramUpper, Hermitian.mirror,
      Hermitian.conjugatePair, matMulOn, copyRoutine, copy, Pair.linearCombination,
      Stmt.keepCalls, Stmt.hasCall, stmtWeightedCost, gramSelect, IExp.eval, IExp.evalList,
      Has.inj, Stmt.ifPos, unaryMap, Stmt.alloc, g, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_range_id] <;> ring

/-- Every Hermitian square uses at most $2n^2+10$ scratch units, including
the full staged output and the complex multiply–add words. -/
theorem hermitianSquare_peak_le {K : Type} (f : StorageFormat) {I : Interp ScalarOp CmpTst K}
    {τ : Tape K} {formats : Fin 2 → StorageFormat} {d : Fin 1 → ℕ} {m : Mem K} {st}
    (run : exec hermitianSquareProgram I (ScalarInteger.scalarResources f)
      formats τ d m = some st) :
    st.peak ≤ 2 * d 0 ^ 2 + 10 := by
  apply (exec_static run).2.trans
  rw [staticPeak_eq, ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl), Nat.add_zero]
  apply (stmtPeak_le_workspacePoly hermitianSquareProgram.body
    (Program.boundedBy_sizeBounds d)).trans_eq
  have tree : hermitianSquareProgram.body.workspacePoly (Program.sizeBounds 1 2) =
      [(10, []), (2, [0, 0])] := by kernel_rfl
  rw [tree]
  poly_eval []

end NLAlib.Ops.PairMatrix
