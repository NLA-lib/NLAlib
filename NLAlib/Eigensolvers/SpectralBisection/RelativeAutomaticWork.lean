/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomatic
public import NLAlib.Ops.OperationCount
public import NLAlib.Ops.Profiles.DenseWork

/-!
# Instruction bounds for automatic spectral bisection

These static bounds include parameter selection, scaling, the solver, and output decoding.
The supplied-kernel instruction bound charges one instruction per kernel call.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.runDense_work_le`
  bounds the whole driver with dimension-dependent kernel prices.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

open Ops

/-- Unit-price instruction polynomial for the complete dense program. -/
private theorem dense_countPoly :
    dense.countPoly =
      [(44677, []), (385075, [0, 0, 0, 1]), (229145, [0, 1]), (163064, [0, 0, 1]), (2385, [1]),
        (573875, [0, 0, 0, 0]), (6405399, [0, 0, 0]), (2836361, [0, 0]), (57552, [0, 2]),
        (3488, [0, 1, 1]), (5792, [0, 0, 0, 1, 1]), (2336, [0, 0, 1, 1]), (1744, [0, 1, 2]),
        (2896, [0, 0, 0, 1, 2]), (1168, [0, 0, 1, 2]), (17376, [0, 0, 0, 0, 1]),
        (11584, [0, 0, 0, 0, 0]), (40288, [0, 0, 2]), (2896, [0, 0, 0, 0, 2]),
        (96736, [0, 0, 0, 2]), (3765848, [0]), (2080, [2])] := by
  kernel_rfl

/-- Uniform instruction envelope for the dense program including its automatic setup. -/
theorem dense_countPoly_le (n a b : ℕ) :
    CountPoly.eval [n, a, b] dense.countPoly ≤
      6405527 * (n + 1) ^ 3 * (n + a + b + 1) ^ 2 := by
  rw [dense_countPoly]
  simp only [CountPoly.eval, CountPoly.monoEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring_nf
  omega

/-- Unit-price instruction polynomial for the complete scalar program. -/
private theorem scalar_countPoly :
    scalar.countPoly =
      [(44677, []), (580747, [0, 0, 0, 0, 1]), (827202, [0, 0, 0, 1]), (347384, [0, 1]),
        (293467, [0, 0, 1]), (2385, [1]), (841771, [0, 0, 0, 0, 0]), (10138285, [0, 0, 0, 0]),
        (13714233, [0, 0, 0]), (5047691, [0, 0]), (87384, [0, 2]), (5296, [0, 1, 1]),
        (12480, [0, 0, 0, 1, 1]), (4256, [0, 0, 1, 1]), (8288, [0, 0, 0, 0, 1, 1]),
        (2648, [0, 1, 2]), (6240, [0, 0, 0, 1, 2]), (2128, [0, 0, 1, 2]),
        (4144, [0, 0, 0, 0, 1, 2]), (24864, [0, 0, 0, 0, 0, 1]), (16576, [0, 0, 0, 0, 0, 0]),
        (72872, [0, 0, 2]), (142992, [0, 0, 0, 0, 2]), (208048, [0, 0, 0, 2]),
        (4144, [0, 0, 0, 0, 0, 2]), (5698823, [0]), (2080, [2])] := by
  kernel_rfl

/-- Uniform instruction envelope for the scalar program including its automatic setup. -/
theorem scalar_countPoly_le (n a b : ℕ) :
    CountPoly.eval [n, a, b] scalar.countPoly ≤
      9670213 * (n + 1) ^ 4 * (n + a + b + 1) ^ 2 := by
  rw [scalar_countPoly]
  simp only [CountPoly.eval, CountPoly.monoEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.prod_cons, List.prod_nil, List.getD_cons_zero, List.getD_cons_succ]
  ring_nf
  omega

/-- Total work of a successful scalar execution, in unit-priced operations. -/
theorem run_work_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {δ p : ℝ} {τ : Tape ℝ} {st}
    (hr : run F a b A δ p τ = some st) :
    resources.work st.cost ≤ 9670213 * (n + 1) ^ 4 * (n + a + b + 1) ^ 2 := by
  have h := scalar.exec_work_le_countPoly resources (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) hr
  exact h.trans (scalar_countPoly_le n a b)

/-- Total supplied-kernel work. Each matrix call contributes its declared price at its own
dimensions, weighted by its actual multiplicity in this execution. -/
theorem runDense_work_le {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v A δ p τ = some st) :
    (Dense.resources w v).work st.cost ≤ 6405527 * (n + 1)^3 * (n + a + b + 1)^2 +
      Count.weight (Dense.matrixWeight w) (fun _ _ => 0) (Count.original st.cost) := by
  rw [Dense.work_eq_nonmatrix_add_matrix]
  apply Nat.add_le_add_right
  have h := dense.exec_weight_le_countPoly (Dense.resources w v)
    (Dense.resources (fun _ _ => 0) v) (fun o _ => by cases o <;> simp [Dense.resources])
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) hr
  exact h.trans (dense_countPoly_le n a b)

end NLAlib.SpectralBisection.RelativeAutomatic
