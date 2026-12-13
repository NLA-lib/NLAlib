/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticLinkedWorkTransfer
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticKernelWork
public import NLAlib.Eigensolvers.SpectralBisection.SolverPricedWork

/-!
# Scalar work of the recursive spectral bisection solve

The Givens and multiplication costs are cubic in each call’s maximum dimension. Calls on
the disjoint blocks of a given level share a cubic budget for their original input order.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.solve_scalar_work_le` bounds the scalar
  execution of the recursive solve, including the fixed cost per matrix call.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops SpectralSubdivision Reference

local notation "Q" => ScalarIndex.Queries
private abbrev tree := solve (node (Op := DenseOp) (Tst := Q))

private def chooseMatrix : DenseOp → Bool
  | .matrix _ => true
  | _ => false

private theorem matrixCount_inner {I : Interp DenseOp Q ℝ} {τ : Tape ℝ} {m : Mem ℝ}
    {n L c : ℕ} {input par u dv : ℕ × ℕ} {b : Reference.State DenseOp Q ℝ}
    (run : instrumented I LinkedWork.model τ tree (Env.frame [n, L, c] [input, par, u, dv])
      (St.init m) = some b) :
    matrixCalls (Count.original b.cost) ≤ n * (L+1) * (3*c+17) := by
  obtain ⟨raw, hr, _, cost⟩ := evalCounted_original_instrument run
  let g := Dense.matrixWeight (fun _ _ => 1)
  have h := evalCounted_weight_le g (fun _ _ => 0) hr
  simp only [St.init, map_zero, Nat.zero_add] at h
  rw [← stmtWeightedCost_keepCalls (sel := chooseMatrix)
    (fun o ds ho => by cases o <;> first | rfl | cases ho)] at h
  let ρ := Env.frame [n, L, c] [input, par, u, dv]
  have hp := stmtWeightedCost_le_countPoly (op := g) (query := fun _ _ => 0)
    (fun o _ => by cases o <;> simp [g, Dense.matrixWeight])
    (fun _ _ => Nat.zero_le _) (tree.keepCalls chooseMatrix) (boundedBy_vars ρ.idx)
  have shape : (tree.keepCalls chooseMatrix).countPoly ((List.range 7).map CountPoly.var) =
      [(3, [0, 1, 2]), (3, [0, 2]), (17, [0, 1]), (17, [0])] := by kernel_rfl
  rw [show ρ.idx.length = 7 from rfl, shape] at hp
  rw [← cost]
  apply (h.trans hp).trans
  simp only [ρ, Env.frame, CountPoly.eval, CountPoly.monoEval, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  exact le_of_eq (by ring)

private def cubic (_ : MatrixOp) (d : List ℕ) := 1600 * d.foldr max 0 ^ 3

private theorem split_price (hist : Count (DenseOp ⊕ Bookkeeping) Q) :
    LinkedWork.model.work hist =
      (Dense.resources cubic (fun _ _ => 0)).work hist +
        73 * matrixCalls (Count.original hist) := by
  classical
  induction hist using Finsupp.induction with
  | zero => simp [matrixCalls]
  | single_add key m c _ _ ih =>
    rw [map_add, map_add, map_add]
    simp only [matrixCalls, map_add, Nat.mul_add] at ih ⊢
    rw [ih]
    rcases key with ⟨(o | q), ds⟩
    · rcases o with op | bk
      · cases op <;> simp [ResourceModel.work, Dense.resources, LinkedWork.model, LinkedWork.hiWork,
          Count.lift_single, Count.original, Count.push, Count.one, Dense.matrixWeight,
          Count.weight, scalarKernelPrice, cubic] <;> ring
      · simp [ResourceModel.work, Dense.resources, LinkedWork.model, Count.lift_single,
          Count.original, Count.push, Count.weight, Count.one, Nat.add_assoc]
    · simp [ResourceModel.work, Dense.resources, LinkedWork.model, Count.lift_single,
        Count.original, Count.push, Count.test, Count.weight, Nat.add_assoc]

/-- Total scalar instructions on an inner solve at its actual block partition, including
addressing, control, sampling and every instruction of each expanded dense matrix kernel. -/
theorem solve_scalar_work_le {I : Interp ScalarOperation ScalarIndex.Queries ℝ}
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (R0 eps beta : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℝ × ℝ))
    (hS : IsScalar M (I.link scalarTable)) (hL : DimensionLiterals M (I.link scalarTable))
    (hC : IsCmp id (I.link scalarTable))
    [Sign.HasCachedSquare mm (I.link scalarTable)]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm (I.link scalarTable))
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr (I.link scalarTable))
    (hQ : IndexQueries id (I.link scalarTable)) (hSample : IsSample (I.link scalarTable))
    {τ : Tape ℝ} {L fuel : ℕ} {input par u dv : ℕ × ℕ}
    {a b : Reference.State ScalarOperation ScalarIndex.Queries ℝ} (consistent : a.cur ≤ a.peak)
    (hLit : IsExactNatLit id M (max n 4)) (hl : a.mem.Live [input, par, u, dv])
    (hA : a.mem.store.readBlock input.1 input.2 (2 * (n * n)) =
      some ((EntryCodec.pair ℝ).packFinMatrix A))
    (hPar : a.mem.store.readBlock par.1 par.2 3 = some [R0, eps, beta])
    (hr : instrumented I resources τ
      ((solve (node (Op := DenseOp) (Tst := ScalarIndex.Queries))).link scalarTable)
      (Env.frame [n, L, fuel] [input, par, u, dv]) a = some b) :
    resources.work b.cost ≤ resources.work a.cost + 1020000 * (n+1)^3 * (L+1) * (fuel+1) := by
  obtain ⟨st, ran, transfer⟩ := LinkedWork.work_transfer consistent hr
  have h := solve_pricedWork_le_of_exec M id mm qr R0 eps beta A hS hL hC hMM hQR hQ hSample
    hLit hl hA hPar (fun k => 1600*k^3)
    (by intro i j hij; exact Nat.mul_le_mul_left 1600 (Nat.pow_le_pow_left hij 3))
    (by intro i j; ring_nf; omega) cubic (fun _ _ => 0) (fun _ _ => le_rfl)
    LinkedWork.model rfl (Nat.le_refl 0) ran
  have calls := matrixCount_inner ran
  simp only [St.init, map_zero, Nat.zero_add] at h
  rw [split_price] at transfer
  apply transfer.trans
  apply Nat.add_le_add_left
  apply (Nat.add_le_add h (Nat.mul_le_mul_left 73 calls)).trans
  ring_nf
  omega

end NLAlib.SpectralBisection.RelativeAutomatic
