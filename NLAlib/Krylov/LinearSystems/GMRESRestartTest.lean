/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRESArnoldi
public import NLAlib.Krylov.LinearSystems.GMRESRestart

/-!
# Stopping a bounded run of restarted GMRES

Each cycle of length $k$ begins at the previous cycle's iterate. At its end the exact
grade test takes precedence over the comparison with the stored Givens residual.
A stopped run retains its outcome when the fuel increases. The output after $c$ cycles
is the existing `NLAlib.gmresCycleIterate` at $c$. This mathematical model makes no
assumption of eventual convergence and gives no rounding guarantee.

## Main results

* `NLAlib.GMRES.storedResidual_eq_norm_sub_mulVec_gmresIterate` relates the Givens
  statistic to the true residual.
* `NLAlib.GMRES.norm_sub_mulVec_gmresCycleIterate_le_of_converged` certifies acceptance.
* `NLAlib.GMRES.mulVec_gmresCycleIterate_eq_of_breakdown` certifies a solution.
* `NLAlib.GMRES.lt_norm_sub_mulVec_gmresCycleIterate_of_exhausted` certifies rejection
  after a positive number of cycles.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib.GMRES

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The norm of the initial residual times the modulus of the last entry of the
rotated first coordinate vector after $k$ Arnoldi steps. [Saad2003, §6.5.6]. -/
noncomputable def storedResidual (A : Matrix n n 𝕜) (b x : n → 𝕜) (k : ℕ) : ℝ :=
  ‖WithLp.toLp 2 (b - A *ᵥ x)‖ *
    ‖((givensHessenbergQ (mgsArnoldiHessenberg A (b - A *ᵥ x) k))ᴴ *ᵥ Pi.single 0 1)
      (Fin.last k)‖

/-- For invertible $\mathbf{A}$ the stored statistic equals the true residual norm of
$\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x},k)$. -/
theorem storedResidual_eq_norm_sub_mulVec_gmresIterate {A : Matrix n n 𝕜}
    (hA : IsUnit A) (b x : n → 𝕜) (k : ℕ) :
    storedResidual A b x k = ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x k)‖ :=
  (norm_sub_mulVec_gmresIterate_eq_norm_givensHessenbergQ hA b x k).symm

omit [DecidableEq n] in
/-- An exact initial solution has zero stored residual for every cycle length. -/
theorem storedResidual_eq_zero_of_mulVec_eq {A : Matrix n n 𝕜} {b x : n → 𝕜}
    (h : A *ᵥ x = b) (k : ℕ) : storedResidual A b x k = 0 := by
  rw [storedResidual, h, sub_self, WithLp.toLp_zero, norm_zero, zero_mul]

/-- The result of a bounded restart test, with successful counts including the last cycle. -/
inductive Outcome where
  /-- The tolerance test accepted the stored statistic. -/
  | converged (cycles : ℕ)
  /-- The cycle length was at least the grade of its initial residual. -/
  | breakdown (cycles : ℕ)
  /-- All available cycles ran without a successful test. -/
  | exhausted

/-- Number of cycles executed. An exhausted run uses its entire budget. -/
def Outcome.cycles (fuel : ℕ) : Outcome → ℕ
  | .converged c => c
  | .breakdown c => c
  | .exhausted => fuel

/-- Exact stopping test on a run with a budget of full cycles of length $k$.
A zero budget performs no test. The grade test has priority over the tolerance test.
[SaadSchultz1986, §3.2]. -/
noncomputable def restartRun (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (k : ℕ) (tol : ℝ) :
    ℕ → Outcome
  | 0 => .exhausted
  | c + 1 =>
    match restartRun A b x₀ k tol c with
    | .exhausted =>
      let x := gmresCycleIterate A b x₀ k c
      if krylovGrade A (b - A *ᵥ x) ≤ k then .breakdown (c + 1)
      else if storedResidual A b x k ≤ tol then .converged (c + 1)
      else .exhausted
    | result => result

variable {A : Matrix n n 𝕜} {b x₀ : n → 𝕜} {k c fuel : ℕ} {tol : ℝ}

/-- A bounded run uses at most its cycle budget. -/
theorem cycles_restartRun_le (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (k : ℕ) (tol : ℝ) (fuel : ℕ) :
    Outcome.cycles fuel (restartRun A b x₀ k tol fuel) ≤ fuel := by
  induction fuel with
  | zero => exact le_rfl
  | succ t ih =>
    rw [restartRun]
    cases h : restartRun A b x₀ k tol t <;> rw [h] at ih
    · exact Nat.le.step ih
    · exact Nat.le.step ih
    · dsimp only
      split_ifs <;> exact le_rfl

/-- For an invertible matrix, a successful comparison after $c$ cycles bounds the true
residual norm of $\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,k,c)$
by the tolerance. -/
theorem norm_sub_mulVec_gmresCycleIterate_le_of_converged (hA : IsUnit A)
    (h : restartRun A b x₀ k tol fuel = .converged c) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ k c)‖ ≤ tol := by
  induction fuel with
  | zero => contradiction
  | succ t ih =>
    rw [restartRun] at h
    cases hr : restartRun A b x₀ k tol t <;> rw [hr] at h
    · exact ih (hr.trans h)
    · contradiction
    · dsimp only at h
      split_ifs at h with _ ht
      cases h
      rw [gmresCycleIterate_succ, ← storedResidual_eq_norm_sub_mulVec_gmresIterate hA]
      exact ht

/-- For an invertible matrix, attaining the grade in cycle $c$ makes
$\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,k,c)$ an exact solution. -/
theorem mulVec_gmresCycleIterate_eq_of_breakdown (hA : IsUnit A)
    (h : restartRun A b x₀ k tol fuel = .breakdown c) :
    A *ᵥ gmresCycleIterate A b x₀ k c = b := by
  induction fuel with
  | zero => contradiction
  | succ t ih =>
    rw [restartRun] at h
    cases hr : restartRun A b x₀ k tol t <;> rw [hr] at h
    · contradiction
    · exact ih (hr.trans h)
    · dsimp only at h
      split_ifs at h with hg
      cases h
      have hx : A *ᵥ (A⁻¹ *ᵥ b) = b := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
          ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
      rw [gmresCycleIterate_succ, gmresIterate_eq_of_krylovGrade_le hA hx _ hg, hx]

/-- For an invertible matrix, exhausting $c+1$ cycles leaves
$\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,k,c+1)$
with a residual norm above tolerance.
With zero fuel the initial residual is untested. -/
theorem lt_norm_sub_mulVec_gmresCycleIterate_of_exhausted (hA : IsUnit A)
    (h : restartRun A b x₀ k tol (c + 1) = .exhausted) :
    tol < ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ k (c + 1))‖ := by
  rw [restartRun] at h
  cases hr : restartRun A b x₀ k tol c <;> rw [hr] at h <;> try contradiction
  dsimp only at h
  split_ifs at h with _ ht
  rw [gmresCycleIterate_succ, ← storedResidual_eq_norm_sub_mulVec_gmresIterate hA]
  exact lt_of_not_ge ht

/-- A cycle at least as long as the ambient dimension reaches the grade on the first
cycle for every positive budget. -/
theorem restartRun_eq_breakdown_of_card_le (A : Matrix n n 𝕜) (b x₀ : n → 𝕜)
    (tol : ℝ) (fuel : ℕ) (hk : Fintype.card n ≤ k) :
    restartRun A b x₀ k tol (fuel + 1) = .breakdown 1 := by
  induction fuel with
  | zero =>
    rw [restartRun, restartRun]
    dsimp only
    rw [if_pos ((krylovGrade_le_card _ _).trans hk)]
  | succ t ih => rw [restartRun, ih]

end NLAlib.GMRES
