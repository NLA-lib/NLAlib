/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.LowRank
public import NLAlib.Matrix.Factorizations.DenseSpectralOracle
public import NLAlib.Ops.CallSupport

/-!
# Dense local routines for spectral oracle algorithms

The local transpose, pseudoinverse and truncation programs operate on stored
blocks. They are shared by low-rank reconstruction and Krylov solvers.

## Main results

* `NLAlib.SpectralKernels.pseudoinverse` uses a thin SVD with guarded reciprocals.
* `NLAlib.SpectralKernels.local_zero` excludes any query by an all-local program.
-/

@[expose] public section

namespace NLAlib.SpectralKernels

open Ops Ops.RealKernels
open scoped Matrix

local notation "ProgramR" => Routine DenseSpectralOracleOp CmpTst

/-- Transpose a real matrix into a separate buffer. -/
def transpose : ProgramR :=
  routine% [m, n] (X : m * n) → (Y : n * m) {
    for j < n {
      for i < m {
        call (Has.inj ScalarOp.copy) [] (X[j * m + i]) → (Y[i * n + j])
      }
    }
  }

/-- Thin SVD pseudoinverse. The expression `m - (m - n)` gives the thin dimension.
Singular vectors with zero singular value contribute the zero column. -/
def pseudoinverse : ProgramR :=
  routine% [m, n] (X : m * n) → (Y : n * m) {
    let U ← alloc (m * (m - (m - n)));
    let S ← alloc (m - (m - n));
    let V ← alloc (n * (m - (m - n)));
    let T ← alloc (m * (m - (m - n)));
    let W ← alloc (n * (m - (m - n)));
    call (Has.inj SpectralOp.svd) [m, n] (X) → (U, S, V);
    for j < m - (m - n) {
      if CmpTst.isZero [] (S[j]) {
        for i < n { call (Has.inj (ScalarOp.lit 0)) [] () → (W[j * n + i]) }
      } else {
        for i < n { call (Has.inj ScalarOp.div) [] (V[j * n + i], S[j]) → (W[j * n + i]) }
      }
    };
    run transpose [m, m - (m - n)] (U, T);
    call (Has.inj ProductOp.mul) [n, m - (m - n), m] (W, T) → (Y)
  }

/-- Local rank truncation. Retain the first `min k (min m n)` terms of the thin SVD. -/
def truncate : ProgramR :=
  routine% [m, n, k] (X : m * n) → (Y : m * n) {
    let U ← alloc (m * (m - (m - n)));
    let S ← alloc (m - (m - n));
    let V ← alloc (n * (m - (m - n)));
    let T ← alloc (n * (k - (k - (m - (m - n)))));
    let W ← alloc (m * (k - (k - (m - (m - n)))));
    call (Has.inj SpectralOp.svd) [m, n] (X) → (U, S, V);
    for j < k - (k - (m - (m - n))) {
      for i < m { call (Has.inj ScalarOp.mul) [] (U[j * m + i], S[j]) → (W[j * m + i]) }
    };
    run transpose [n, k - (k - (m - (m - n)))] (V, T);
    call (Has.inj ProductOp.mul) [m, k - (k - (m - (m - n))), n] (W, T) → (Y)
  }

/-- A computation built from local kernels incurs no oracle costs. -/
theorem local_zero (s : Stmt DenseSpectralOracleOp CmpTst)
    (h : s.allOps Sum.isLeft = true) (idx : List ℕ) :
    Count.oracleCost (stmtCost s idx) = 0 := by
  have hs := Stmt.allOps_callsSatisfy Sum.isLeft (fun o _ => o.isLeft = true)
    (fun _ ho _ => ho) s h idx
  unfold Count.oracleCost Count.lift
  rw [Finsupp.liftAddHom_apply]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases k with ⟨(o | t), d⟩
  · cases o with
    | inl a => simp [Has.proj]
    | inr a => exact absurd (hs _ _ (Finsupp.mem_support_iff.mp hk)) (by simp)
  · simp

variable {M N L P : Type*} [Fintype M] [Fintype N] [Fintype L] [Fintype P]

/-- The guarded divisions in `pseudoinverse` scale the columns of the right frame.
The identity also holds for a singular or rectangular input. -/
theorem mul_conjTranspose_svdU_eq_pinv (G : Matrix P L ℝ) :
    (Matrix.of fun i (j : Fin (min (Fintype.card P) (Fintype.card L))) =>
      if singularValues G j = 0 then 0 else
      svdV G i j / singularValues G j) * (svdU G)ᴴ = pinv G := by
  rw [(isSVD_svdU_svdV G).pinv_eq]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs with h
  · simp [h]
  · simp [div_eq_mul_inv]

/-- The prefix product in `truncate` agrees with the library's rank truncation
for any requested rank, including zero and ranks above the thin dimension. -/
theorem mul_conjTranspose_svdV_eq_truncatedSVD (B : Matrix M N ℝ) (k : ℕ) :
    let t := min (Fintype.card M) (Fintype.card N)
    let f := Fin.castLE (min_le_right k t)
    (Matrix.of fun i j => svdU B i (f j) * singularValues B (f j)) *
      ((svdV B).submatrix id f)ᴴ = truncatedSVD B k := by
  intro t f
  ext i j
  rw [truncatedSVD_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective f (Fin.castLE_injective _) _ _ ?_ ?_
  · intro a ha
    have hk : ¬a.val < k := fun h => ha ⟨⟨a.val, lt_min h a.isLt⟩, rfl⟩
    simp [Matrix.mul_diagonal, hk]
  · intro a
    have hk : (f a).val < k := lt_of_lt_of_le a.isLt (min_le_left _ _)
    simp [Matrix.mul_diagonal, hk]

end NLAlib.SpectralKernels
