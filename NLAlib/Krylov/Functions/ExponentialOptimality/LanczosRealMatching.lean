/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingFamily
public import NLAlib.Krylov.Functions.ExponentialOptimality.LanczosConnection
public import NLAlib.Krylov.Functions.ExponentialOptimality.TridiagonalSupport

/-!
# Real matching systems for RCLike Lanczos tridiagonals

The Lanczos coefficients are real even when the ambient scalar field is `RCLike`.  This file
exposes the corresponding real tridiagonal matrix and proves invertibility of its leading
Krylov matching systems before breakdown.

## Main results

* `lanczosTridiagonalReal`
* `lanczosTridiagonalReal_map`
-/

@[expose] public section

open Polynomial
open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The real-valued model of the Lanczos tridiagonal, before casting its coefficients into
`𝕜`. -/
noncomputable def lanczosTridiagonalReal (A : Matrix n n 𝕜) (b : n → 𝕜) (q : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j =>
    if i = j then lanczosAlpha A (lanczosState A b i)
    else if (i : ℕ) = j + 1 then (lanczosState A b i).beta
    else if (j : ℕ) = i + 1 then (lanczosState A b j).beta
    else 0

omit [DecidableEq n] in
/-- Casting the real Lanczos tridiagonal into `𝕜` gives the computed Lanczos tridiagonal. -/
theorem lanczosTridiagonalReal_map (A : Matrix n n 𝕜) (b : n → 𝕜) (q : ℕ) :
    (lanczosTridiagonalReal A b q).map (fun x => (x : 𝕜)) = lanczosTridiagonal A b q := by
  ext i j
  simp only [lanczosTridiagonalReal, lanczosTridiagonal, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

omit [DecidableEq n] in
/-- The real Lanczos tridiagonal is tridiagonal. -/
theorem isTridiagonal_lanczosTridiagonalReal (A : Matrix n n 𝕜) (b : n → 𝕜) (q : ℕ) :
    IsTridiagonal (lanczosTridiagonalReal A b q) := by
  intro i j hij
  have hne : i ≠ j := by rintro rfl; omega
  have h₁ : ¬(i : ℕ) = (j : ℕ) + 1 := by omega
  have h₂ : ¬(j : ℕ) = (i : ℕ) + 1 := by omega
  simp [lanczosTridiagonalReal, Matrix.of_apply, hne, h₁, h₂]

/-- Before the Krylov grade, every leading real matching system is invertible. -/
theorem _root_.Matrix.IsHermitian.isUnit_det_krylovHeadMatrix_lanczosTridiagonalReal
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (b : n → 𝕜) {N m : ℕ} [NeZero N]
    (hmn : m ≤ N) (hN : N ≤ krylovGrade A b) :
    IsUnit (krylovHeadMatrix (lanczosTridiagonalReal A b N) (Pi.single 0 1)
      (Fin.castLE hmn)).det := by
  let T := lanczosTridiagonalReal A b N
  have hT : IsTridiagonal T := isTridiagonal_lanczosTridiagonalReal A b N
  apply isUnit_det_krylovHeadMatrix_castLE hmn hT
  · intro p i hp
    exact hT.pow_apply_eq_zero_of_add_lt p (j := 0) (by simpa using hp)
  · intro j hj
    have hb : 0 < (lanczosState A b (j + 1)).beta :=
      hA.lanczosState_beta_succ_pos b (lt_of_lt_of_le (by omega) hN)
    simpa [T, lanczosTridiagonalReal, Fin.ext_iff] using hb.ne'

end NLAlib
