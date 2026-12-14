/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRESRestartTest

/-!
# Setup and iteration counts for restarted GMRES

The fixed schedule computes each starting residual afresh. At step $j$ of a cycle,
numbered from zero, it performs a matrix-vector product and $j+1$ rounds of modified
Gram-Schmidt. Each round has one inner product and one scaled vector addition. The
schedule applies $j+1$ Givens rotations to the column and one to the right-hand side.
It uses one vector norm for the initial residual and one for each Arnoldi step.
The stored comparison introduces no further matrix-vector product.

These counts describe full cycles [Saad2003, §6.5.6]. A program that stops within a
cycle can save work. Only Arnoldi and Givens operations and the residual setup are
counted here. Back substitution, reconstruction and a separate residual audit lie
outside the schedule. The workspace counts reserved words for the basis, Hessenberg
entries, rotations, projected right-hand side and two scratch vectors. It excludes
the inputs and the output iterate.

## Main results

* `NLAlib.GMRES.runLedger_matvecs` separates the initial products from the inner ones.
* `NLAlib.GMRES.runLedger_sweeps` counts orthogonalization rounds.
* `NLAlib.GMRES.runLedger_workspace` gives the storage reservation for all cycles.
* `NLAlib.GMRES.runLedger_matvecs_le` bounds the charge at the actual stopping time.
-/

@[expose] public section

namespace NLAlib.GMRES

/-- Operation counts and reserved storage for the fixed Arnoldi and Givens schedule. -/
structure Ledger where
  /-- Products with the system matrix, including initial residuals. -/
  matvecs : ℕ
  /-- Pairs of one dot product and one scaled vector addition in the Arnoldi sweeps. -/
  sweeps : ℕ
  /-- Euclidean norms of starting residuals and Arnoldi remainders. -/
  norms : ℕ
  /-- Newly formed Givens rotations. -/
  rotations : ℕ
  /-- Applications of a rotation to a pair of entries. -/
  pairs : ℕ
  /-- Basis words reserved once for all cycles. -/
  basisWords : ℕ
  /-- Total reserved words including the basis. -/
  workspace : ℕ

/-- The schedule for $c$ cycles of length $k$ in dimension $d$. Each cycle can reuse
the same buffers. The reservation is independent of the number of cycles, even at zero. -/
def runLedger (k d c : ℕ) : Ledger :=
  let rounds := ∑ j ∈ Finset.range k, (j + 1)
  let basis := (k + 1) * d
  { matvecs := c + c * k
    sweeps := c * rounds
    norms := c + c * k
    rotations := c * k
    pairs := c * (rounds + k)
    basisWords := basis
    workspace := basis + (rounds + k) + (2 * k + (k + 1)) + 2 * d }

/-- Each of $c$ cycles adds one setup product to the $k$ Arnoldi products. -/
theorem runLedger_matvecs (k d c : ℕ) : (runLedger k d c).matvecs = c * (k + 1) := by
  simp only [runLedger, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem sum_range_succ_eq (k : ℕ) :
    ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) / 2 := by
  have h : 2 * ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring
  rw [← h, Nat.mul_div_cancel_left _ (Nat.zero_lt_succ 1)]

/-- The number of inner products, also the number of scaled vector additions in
the orthogonalization sweeps, is $ck(k+1)/2$. -/
theorem runLedger_sweeps (k d c : ℕ) :
    (runLedger k d c).sweeps = c * (k * (k + 1) / 2) := by
  simp only [runLedger, sum_range_succ_eq]

/-- The schedule applies $k(k+1)/2$ rotations to Hessenberg columns and $k$ to the
right-hand side in each cycle. -/
theorem runLedger_pairs (k d c : ℕ) :
    (runLedger k d c).pairs = c * (k * (k + 1) / 2 + k) := by
  simp only [runLedger, sum_range_succ_eq]

/-- One block of $k+1$ columns suffices for the basis throughout the schedule. -/
theorem runLedger_basisWords (k d c : ℕ) : (runLedger k d c).basisWords = (k + 1) * d := rfl

/-- The reserved workspace depends on cycle length and dimension alone. -/
theorem runLedger_workspace (k d c : ℕ) :
    (runLedger k d c).workspace =
      (k + 1) * d + (k * (k + 1) / 2 + k) + (3 * k + 1) + 2 * d := by
  simp only [runLedger, sum_range_succ_eq]
  ring

/-- Charging the fixed schedule for each executed cycle gives at most $f(k+1)$
matrix-vector products when the budget is $f$ cycles. -/
theorem runLedger_matvecs_le {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (k : ℕ) (tol : ℝ) (fuel : ℕ) :
    (runLedger k (Fintype.card n) (Outcome.cycles fuel (restartRun A b x₀ k tol fuel))).matvecs ≤
      fuel * (k + 1) := by
  rw [runLedger_matvecs]
  exact Nat.mul_le_mul_right _ (cycles_restartRun_le A b x₀ k tol fuel)

end NLAlib.GMRES
