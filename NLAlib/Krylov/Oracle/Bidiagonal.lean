/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Loop

/-!
# Execution of the Golub–Kahan product pair

Both rectangular solvers use the same first ten slots.

## Main results

* `NLAlib.Krylov.OracleSolvers.Registers.bidiagonal_run` verifies both products.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Registers

open Ops Ops.RealKernels SpectralKernels
open scoped Matrix

variable {L : Layout} {m n : ℕ} {I : Interp DenseSpectralOracleOp CmpTst ℝ}

/-- The persistent Golub–Kahan buffers. -/
noncomputable def pair (p : GK m n) (f : File) : File :=
  (2, .vec p.u) :: (4, .vec p.v) :: (7, .scalar p.alpha) :: (8, .scalar p.beta) :: f

/-- The first two slots belong to the caller. -/
def sizes (m n : ℕ) (ds : List ℕ) : List ℕ :=
  m :: n :: m :: m :: n :: n :: n :: 1 :: 1 :: 1 :: ds

/-- The common product pair preserves the search directions and solution. -/
theorem bidiagonal_run (A : Matrix (Fin m) (Fin n) ℝ) [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (p : GK m n) (ds : List ℕ)
    (f : File) (hf : ∀ q ∈ f, q.1 = 1 ∨ q.1 = 6 ∨ 10 ≤ q.1)
    (hd : (f.map Prod.fst).Nodup) :
    Runs I L (sizes m n ds) (Env.frame [m, n] ([2, 4, 3, 5, 7, 8, 9].map L.ptr))
      bidiagonal (pair p f) (pair (gkStep A p) f) := by
  unfold bidiagonal
  refine Runs.seq (forward A 4 3 rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (neg h 7 9 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (subtract hB 9 2 3 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 3 2 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [m] [2, 8]
    (normalize_run h hB 2 8 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (adjoint A 2 5 rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (neg h 8 9 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (subtract hB 9 4 5 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 5 4 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.forget (Runs.wrap [n] [4, 7]
    (normalize_run h hB 4 7 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  simp only [pair, List.forall_mem_cons]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro q hq
  have he := hf q hq
  have hl : lookup f q.1 = some q.2 := by
    clear hf he
    induction f with
    | nil => simp at hq
    | cons a f ih =>
      simp only [List.map_cons, List.nodup_cons] at hd
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [lookup]
      · have hne : q.1 ≠ a.1 := fun h => hd.1 (List.mem_map.mpr ⟨q, hq, h⟩)
        exact (if_neg hne : (if q.1 = a.1 then some a.2 else lookup f q.1) = _).trans
          (ih hd.2 hq)
  simp only [lookup, if_neg (show q.1 ≠ 2 by omega), if_neg (show q.1 ≠ 3 by omega),
    if_neg (show q.1 ≠ 4 by omega), if_neg (show q.1 ≠ 5 by omega),
    if_neg (show q.1 ≠ 7 by omega), if_neg (show q.1 ≠ 8 by omega),
    if_neg (show q.1 ≠ 9 by omega), hl]

end NLAlib.Krylov.OracleSolvers.Registers
