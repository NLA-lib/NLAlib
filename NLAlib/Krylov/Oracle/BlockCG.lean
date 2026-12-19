/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Basic.BlockSpace
public import NLAlib.Krylov.LinearSystems.Galerkin

/-!
# Block conjugate gradients with singular Gram matrices

Each block step computes a Galerkin correction in the current search space.
The proof allows dependencies among right-hand sides at every iteration.

## Main results

* `NLAlib.Krylov.OracleSolvers.blockState_correction` identifies the local solve.
* `NLAlib.Krylov.OracleSolvers.blockState_mem` bounds the Krylov spaces.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open scoped Matrix

variable {n l : ℕ}

/-- The three persistent blocks. The cached Gram matrix is determined by the residual. -/
structure BlockState (n l : ℕ) where
  /-- Current solutions. -/
  x : Matrix (Fin n) (Fin l) ℝ
  /-- Residuals. -/
  r : Matrix (Fin n) (Fin l) ℝ
  /-- Search directions. -/
  p : Matrix (Fin n) (Fin l) ℝ

variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin l) ℝ)

/-- A block step needs only the image of the search directions. -/
noncomputable def blockStep (s : BlockState n l) : BlockState n l :=
  let q := A * s.p
  let g := s.rᴴ * s.r
  let d := pinv (s.pᴴ * q) * g
  let r := s.r - q * d
  ⟨s.x + s.p * d, r, r + s.p * (pinv g * (rᴴ * r))⟩

/-- Block CG starting at zero. -/
noncomputable def blockState : ℕ → BlockState n l
  | 0 => ⟨0, B, B⟩
  | k + 1 => blockStep A (blockState k)

/-- The recursively updated residual is the true residual at every horizon. -/
theorem blockState_residual (k : ℕ) :
    (blockState A B k).r = B - A * (blockState A B k).x := by
  induction k with
  | zero => simp [blockState]
  | succ k ih =>
    simp only [blockState, blockStep, Matrix.mul_add, ← sub_sub, Matrix.mul_assoc]
    rw [← ih]

/-- Even with dependent columns, the block search and solution stay in their Krylov spaces. -/
theorem blockState_mem (k : ℕ) (v : Fin l → ℝ) :
    (blockState A B k).x *ᵥ v ∈ blockKrylovSpace A B k ∧
    (blockState A B k).p *ᵥ v ∈ blockKrylovSpace A B (k + 1) := by
  induction k generalizing v with
  | zero =>
    simp only [blockState, Matrix.zero_mulVec, Nat.zero_add, blockKrylovSpace_one]
    exact ⟨Submodule.zero_mem _, v, rfl⟩
  | succ k ih =>
    have inc := blockKrylovSpace_mono A B (Nat.le_succ k)
    have inc' := blockKrylovSpace_mono A B (Nat.le_succ (k + 1))
    have hx (w : Fin l → ℝ) :
        (blockState A B (k + 1)).x *ᵥ w ∈ blockKrylovSpace A B (k + 1) := by
      rw [blockState, blockStep]
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      exact Submodule.add_mem _ (inc (ih w).1) (ih _).2
    have hr : (blockState A B (k + 1)).r *ᵥ v ∈ blockKrylovSpace A B (k + 2) := by
      rw [blockState_residual, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
      refine Submodule.sub_mem _ ?_ (mulVec_mem_blockKrylovSpace_succ (hx v))
      apply blockKrylovSpace_mono A B (by omega : 1 ≤ k + 2)
      rw [blockKrylovSpace_one]
      exact ⟨v, rfl⟩
    refine ⟨hx v, ?_⟩
    rw [blockState, blockStep]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.add_mem _ hr (inc' (ih _).2)

private theorem gram_solve (hA : A.PosDef) (P : Matrix (Fin n) (Fin l) ℝ) :
    (Pᴴ * (A * P)) * pinv (Pᴴ * (A * P)) * Pᴴ = Pᴴ := by
  apply mul_pinv_mul_eq_of_range_le
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := galerkinInverse_mulVec_mem A P v
  refine ⟨w, ?_⟩
  change P *ᵥ w = _ at hw
  change (Pᴴ * (A * P)) *ᵥ w = Pᴴ *ᵥ v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw]
  have he := hA.conjTranspose_mul_one_sub_mul_galerkinInverse P
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at he
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← he]

private theorem orthogonal (hA : A.PosDef) (s : BlockState n l)
    (h : s.pᴴ * s.r = s.rᴴ * s.r) : s.pᴴ * (blockStep A s).r = 0 := by
  simp only [blockStep, Matrix.mul_sub, ← h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gram_solve A hA, sub_self]

/-- Successive residuals are orthogonal to the preceding search block. -/
theorem blockState_orthogonal (hA : A.PosDef) (k : ℕ) :
    (blockState A B k).pᴴ * (blockState A B (k + 1)).r = 0 := by
  induction k with
  | zero => exact orthogonal A hA _ rfl
  | succ k ih =>
    rw [blockState.eq_2 A B (k + 1)]
    apply orthogonal A hA
    rw [blockState.eq_2 A B k] at ih ⊢
    simp only [blockStep, Matrix.mul_assoc] at ih ⊢
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ih, Matrix.mul_zero, add_zero]

/-- Each individual correction is the Galerkin solve on the current search block. -/
theorem blockState_correction (hA : A.PosDef) (k : ℕ) (v : Fin l → ℝ) :
    ((blockState A B (k + 1)).x - (blockState A B k).x) *ᵥ v =
      galerkinInverse A (blockState A B k).p *ᵥ ((blockState A B k).r *ᵥ v) := by
  apply hA.eq_galerkinInverse_mulVec_of_conjTranspose_mulVec_sub_eq_zero
  · rw [blockState, blockStep]
    simp only [add_sub_cancel_left, ← Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
  · have h := congrArg (· *ᵥ v) (blockState_orthogonal A B hA k)
    rw [blockState_residual, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec] at h
    simp only [blockState_residual, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_sub] at h ⊢
    rw [sub_sub_sub_cancel_right]
    exact h

end NLAlib.Krylov.OracleSolvers
