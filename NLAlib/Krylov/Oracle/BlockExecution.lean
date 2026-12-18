/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.BlockSteps

public import NLAlib.Krylov.Oracle.BlockCG

/-!
# Exact execution of block conjugate gradients

At loop boundaries the stored Gram matrix is the Gram matrix of the current residual.

## Main results

* `NLAlib.Krylov.OracleSolvers.blockCG_meets` identifies the returned solution.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Ops Ops.RealKernels SpectralKernels Registers
open scoped Matrix

variable {L : Layout} {n l : ℕ} {I : Interp DenseSpectralOracleOp CmpTst ℝ}

private noncomputable def blockFile (s : BlockState n l) : File :=
  [(1, .mat s.x), (2, .mat s.p), (3, .mat s.r), (7, .mat (s.rᴴ * s.r)),
    (11, .scalar 1), (12, .scalar (-1))]

private def blockSizes (n l : ℕ) : List ℕ :=
  [n * l, n * l, n * l, n * l, n * l, n * l, n * l, l * l, l * l, l * l, l * l, 1, 1]

private theorem blockRun (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (s : BlockState n l)
    (ho : (L.ptr 9).2 = 0) :
    Runs I L (blockSizes n l)
      (Env.frame [n, l] ([1, 3, 2, 4, 7, 5, 8, 9, 10, 6, 11, 12].map L.ptr)) blockUpdate
      ((4, .mat (A * s.p)) :: blockFile s) (blockFile (blockStep A s)) := by
  have ht : (blockSizes n l)[5]? = some (l * n) := by rw [Nat.mul_comm l n]; rfl
  unfold blockUpdate
  refine Runs.seq (Runs.wrap [n, l] [2, 5]
    (blockTranspose h 2 5 rfl rfl ht (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 5 4 8 rfl rfl ht rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [l, l] [8, 9]
    (blockInverse h 8 9 rfl rfl rfl (by decide) ho) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 9 7 10 rfl rfl rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 2 10 6 rfl rfl rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockAxpy hB 11 6 1 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 4 10 6 rfl rfl rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockAxpy hB 12 6 3 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n, l] [3, 5]
    (blockTranspose h 3 5 rfl rfl ht (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 5 3 8 rfl rfl ht rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [l, l] [7, 9]
    (blockInverse h 7 9 rfl rfl rfl (by decide) ho) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 9 8 10 rfl rfl rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockCopy hB 8 7 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 2 10 6 rfl rfl rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockCopy hB 3 2 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.forget (blockAxpy hB 11 6 2 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  simp only [blockFile, blockStep, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  simp only [lookup, Nat.reduceEqDiff, if_true, if_false, one_smul, neg_smul,
    sub_eq_add_neg, and_self]

private theorem blockCGRun (A : Matrix (Fin n) (Fin n) ℝ) [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (b : Matrix (Fin n) (Fin l) ℝ)
    (k a : ℕ) (B X : ℕ × ℕ) :
    Runs I (layout B X a (n * l)) (blockSizes n l)
      ⟨[n, l, k, B.2, X.2], [B.1, X.1] ++ (List.range 11).map (a + ·)⟩
      (afterAlloc 11 blockCG.body) [(0, .mat b)] (blockFile (blockState A b k)) := by
  have ht : (blockSizes n l)[5]? = some (l * n) := by rw [Nat.mul_comm l n]; rfl
  refine Runs.seq (one h 11 rfl (by decide) rfl) ?_
  refine Runs.seq (neg h 11 12 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n * l] [1]
    (blockClear h 1 n l rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (blockCopy hB 0 3 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (blockCopy hB 0 2 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n, l] [3, 5]
    (blockTranspose h 3 5 rfl rfl ht (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (blockProduct h 5 3 7 rfl rfl ht rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.loop (fun i => blockFile (blockState A b i)) k rfl ?_ ?_
  · simp only [blockFile, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    refine Runs.seq (blockForward A 2 4 rfl rfl rfl (by decide) rfl rfl rfl) ?_
    exact Runs.wrap [n, l] [1, 3, 2, 4, 7, 5, 8, 9, 10, 6, 11, 12]
      (blockRun A h hB (blockState A b i) rfl) rfl rfl rfl

local notation "C" => EntryCodec.scalar ℝ

/-- The input and output use the same column-major convention. -/
noncomputable def blockCGSpec (A : Matrix (Fin n) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [m, l, k] (bs) → (xs) requires m = n ensures
    xs = (C).packFinMatrix (blockState A ((C).matrix n l bs) k).x

/-- Block CG returns the solution block of the exact pseudoinverse recurrence. -/
theorem blockCG_meets {A : Matrix (Fin n) (Fin n) ℝ} [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) : blockCG.Meets I (blockCGSpec A) := by
  routine_intro [m, l, k] (B, X) reads (bs) memory μ
  obtain rfl : n = m := Eq.symm hpre
  let b := (C).matrix n l bs
  have hx : μ.store.readBlock B.1 B.2 (n * l) = some ((C).packFinMatrix b) := by
    rw [EntryCodec.packFinMatrix_matrix _ _ _ _ (by
      simpa [EntryCodec.scalar, Nat.mul_comm] using Store.length_of_readBlock hbs)]
    exact hbs
  obtain ⟨hb, hz⟩ : B.1 < μ.store.length ∧ X.1 < μ.store.length := by simpa using hl
  have hc : X.2 + n * l ≤ μ.store.len X.1 := by simpa using hroom
  refine writes_allocs (lens := [.var 0 * .var 1, .var 0 * .var 1, .var 0 * .var 1,
    .var 0 * .var 1, .var 0 * .var 1, .var 1 * .var 1, .var 1 * .var 1,
    .var 1 * .var 1, .var 1 * .var 1, .const 1, .const 1])
    (ns := [n * l, n * l, n * l, n * l, n * l, l * l, l * l, l * l, l * l, 1, 1]) rfl ?_
  intro t hs hlens he
  have hi := initial (s := μ) (B := B) (X := X) (m := n * l) (n := n * l)
    (d := [n * l, n * l, n * l, n * l, n * l, l * l, l * l, l * l, l * l, 1, 1])
    (.mat b) hb hz hBX hx hc hs hlens he
  refine (blockCGRun A h hB b k μ.store.length B X hi).mono ?_ ?_
  · exact sup_le_sup le_sup_left le_rfl
  intro u _ ⟨hp, hu⟩ s' _ keep
  refine ⟨hp, [(C).packFinMatrix (blockState A b k).x], Mem.readBlocks_of_cons ?_ rfl, rfl⟩
  exact keep.readBlock_of hz (hu.read (i := 1) (v := .mat (blockState A b k).x) rfl rfl)

end NLAlib.Krylov.OracleSolvers
