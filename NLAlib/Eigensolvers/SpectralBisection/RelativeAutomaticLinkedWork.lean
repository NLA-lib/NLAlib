/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Ops.LoopOperationCount

/-!
# Dimension-aware scalar prices for spectral bisection

These bounds include every instruction executed inside the scalar bodies, including
addressing, control flow and workspace management.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.scalarKernel_work_le` bounds an actual call by
  its largest dimension.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops SpectralSubdivision

/-- Embed scalar arithmetic in the sampled scalar and index instruction set. -/
local instance : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

local notation "Tree" => Stmt ScalarOperation ScalarIndex.Queries

private theorem mul_poly : (packedMultiply : Tree).instrument.countPoly
    ((List.range 6).map CountPoly.var) =
    [(66, []), (61, [0, 2]), (259, [0, 1, 2]), (3, [2])] := by kernel_rfl

private theorem square_poly : (PairMatrix.hermitianSquare (Op := ScalarOperation)
    (Tst := ScalarIndex.Queries)).body.instrument.countPoly ((List.range 3).map CountPoly.var) =
    [(47, []), (357, [0, 0]), (117, [0]), (259, [0, 0, 0])] := by kernel_rfl

private theorem qr_poly : (fullGivensQR : Tree).instrument.countPoly
    ((List.range 5).map CountPoly.var) =
    [(72, []), (12, [0]), (12, [0, 0]), (7, [1]), (577, [0, 0, 1]),
      (551, [0, 1, 1]), (389, [0, 1])] := by kernel_rfl

private theorem trsm_poly : (packedRightSolve : Tree).instrument.countPoly
    ((List.range 6).map CountPoly.var) =
    [(44, []), (25, [0]), (115, [0, 1, 1]), (394, [0, 1])] := by kernel_rfl


/-- A full scalar multiplication, Givens QR or checked triangular solve at dimensions
bounded by `k` costs at most this many operations, including its entry frame. -/
def scalarKernelPrice (k : ℕ) : ℕ := 73 + 1600 * k ^ 3

/-- Scalar work charged to a single concrete matrix call. The cubic allowance is uniform
over all aspect ratios and applies even to zero dimensions. -/
theorem scalarKernel_work_le {I : Interp ScalarOperation ScalarIndex.Queries ℝ}
    {o : MatrixOp} {impl : Impl ScalarOperation ScalarIndex.Queries}
    (matrix : scalarTable (.matrix o) = .inl impl) {τ : Tape ℝ} {d : List ℕ}
    {xs : List (ℕ × ℕ)} (hd : d.length = impl.nd) (hx : xs.length = impl.nin + impl.nout)
    {a b : Reference.State ScalarOperation ScalarIndex.Queries ℝ}
    (run : Reference.instrumented I resources τ impl.body (Env.frame d xs) a = some b) :
    resources.work b.cost + 1 ≤ resources.work a.cost + scalarKernelPrice (d.foldr max 0) := by
  have h := evalCounted_weight_le_countPoly (Sum.elim resources.operationWork resources.coreWork)
    resources.queryWork
    (fun o _ => by cases o <;> exact le_rfl) (fun _ _ => le_rfl) run
  change resources.work b.cost ≤ resources.work a.cost + _ at h
  cases o <;> simp only [scalarTable, Sum.inl.injEq] at matrix <;> subst impl
  all_goals
    simp only at hd hx
    rcases d with _ | ⟨m, _ | ⟨n, d⟩⟩ <;> try (exfalso; simp at hd; done)
  case hermitianSquare.cons.nil =>
    rw [show (Env.frame [m] xs).idx.length = 3 by simp [Env.frame, hx], square_poly] at h
    simp only [Env.frame, List.cons_append, List.nil_append, CountPoly.eval, CountPoly.monoEval,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
      List.getD_cons_zero, Nat.mul_one, Nat.add_zero] at h
    simp only [List.foldr_cons, List.foldr_nil, Nat.max_zero, scalarKernelPrice]
    by_cases hm : m = 0
    · subst m; omega
    · have hsq : m ≤ m ^ 2 := by nlinarith [Nat.one_le_pow 2 m (by omega : 0 < m)]
      have hcu : m ^ 2 ≤ m ^ 3 := by nlinarith [Nat.mul_le_mul_left m hsq]
      nlinarith
  case mul.cons.cons =>
    rcases d with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> try (exfalso; simp at hd; done)
    have size : (Env.frame [m, n, p] xs).idx.length = 6 := by simp [Env.frame, hx]
    rw [size, mul_poly] at h
    simp only [Env.frame, List.cons_append, List.nil_append, CountPoly.eval, CountPoly.monoEval,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
      List.getD_cons_zero, List.getD_cons_succ] at h
    let k := [m, n, p].foldr max 0
    have hm : m ≤ k := le_max_left ..
    have hn : n ≤ k := (le_max_left ..).trans (le_max_right ..)
    have hp : p ≤ k := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
    change _ ≤ _ + scalarKernelPrice k
    unfold scalarKernelPrice
    by_cases hz : k = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      have hp0 : p = 0 := by omega
      simp [hm0, hn0, hp0] at h
      rw [hz]
      omega
    · have hk : k ≤ k^2 := by nlinarith [Nat.one_le_pow 2 k (by omega : 0 < k)]
      have hsq : k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_left k hk, hk]
      calc
        _ ≤ _ := Nat.add_le_add_right h 1
        _ ≤ resources.work a.cost + (66 + (61 * (k*k) + (259*(k*(k*k)) + 3*k))) + 1 := by
          simp only [Nat.mul_one, Nat.add_zero]
          gcongr
        _ ≤ _ := by nlinarith
  all_goals
    rcases d with _ | ⟨_, _⟩ <;> try (exfalso; simp at hd; done)
    let k := [m, n].foldr max 0
    have hm : m ≤ k := le_max_left ..
    have hn : n ≤ k := (le_max_left ..).trans (le_max_right ..)
    first
    | rw [show (Env.frame [m, n] xs).idx.length = 5 by simp [Env.frame, hx], qr_poly] at h
    | rw [show (Env.frame [m, n] xs).idx.length = 6 by simp [Env.frame, hx], trsm_poly] at h
    simp only [Env.frame, List.cons_append, List.nil_append, CountPoly.eval, CountPoly.monoEval,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
      List.getD_cons_zero, List.getD_cons_succ, Nat.mul_one, Nat.add_zero] at h
    change _ ≤ _ + scalarKernelPrice k
    unfold scalarKernelPrice
    by_cases hz : k = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      simp [hm0, hn0] at h
      rw [hz]
      omega
    · have hk : k ≤ k^2 := by nlinarith [Nat.one_le_pow 2 k (by omega : 0 < k)]
      have hsq : k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_left k hk, hk]
      apply (Nat.add_le_add_right h 1).trans
      first
      | apply le_trans (b := resources.work a.cost +
          (72 + (12*k + (12*(k*k) + (7*k + (577*(k*(k*k)) +
            (551*(k*(k*k)) + 389*(k*k))))))) + 1)
        · gcongr <;> omega
        · nlinarith
      | apply le_trans (b := resources.work a.cost +
          (44 + (25*k + (115*(k*(k*k)) + 394*(k*k)))) + 1)
        · gcongr
        · nlinarith

end NLAlib.SpectralBisection.RelativeAutomatic
