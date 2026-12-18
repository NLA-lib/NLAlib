/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Bidiagonal

/-!
# Exact execution of LSMR

Each iteration executes one product pair followed by local rotations.

## Main results

* `NLAlib.Krylov.OracleSolvers.lsmr_meets` identifies the returned solution.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Ops Ops.RealKernels SpectralKernels Registers
open scoped Matrix

variable {L : Layout} {m n : ℕ} {I : Interp DenseSpectralOracleOp CmpTst ℝ}

private noncomputable def lsmrKeep (s : MRState m n) : File :=
  [(1, .vec s.x), (6, .vec s.h), (11, .scalar s.u), (12, .scalar s.f),
    (10, .vec s.d), (16, .scalar s.c), (17, .scalar s.sn), (15, .scalar s.rho), (18,
      .scalar s.rhoBar)]

private noncomputable def lsmrFile (s : MRState m n) := pair s.p (lsmrKeep s)

private theorem lsmrUpdate (A : Matrix (Fin m) (Fin n) ℝ)
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (s : MRState m n)
    (hr : 0 ≤ s.rho) (hR : 0 ≤ s.rhoBar) :
    Runs I L (sizes m n [n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
      (Env.frame [n] ([4, 6, 10, 5, 1, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
      21].map L.ptr))
      mrUpdate (pair (gkStep A s.p) (lsmrKeep s)) (lsmrFile (mrStep A s)) := by
  unfold mrUpdate
  refine Runs.seq (mul h 15 18 21 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [11, 8, 13, 14, 15, 9]
    (rotate_run h 11 8 13 14 15 9 rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (mul h 14 7 19 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 13 7 11 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 17 15 20 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 20 15 20 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [20, 21, 9]
    (quotient_run h 20 21 9 rfl rfl rfl rfl rfl (by decide)
      (mul_nonneg hr hR)) rfl rfl rfl) ?_
  refine Runs.seq (neg h 9 9 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (copy hB 6 5 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (subtract hB 9 10 5 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 5 10 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (mul h 16 15 20 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [20, 19, 16, 17, 18, 9]
    (rotate_run h 20 19 16 17 18 9 rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (mul h 16 12 20 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 17 12 12 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (neg h 12 12 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 15 18 21 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [20, 21, 9]
    (quotient_run h 20 21 9 rfl rfl rfl rfl rfl (by decide)
      (by exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) rfl rfl rfl) ?_
  refine Runs.seq (axpy hB 9 10 1 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [19, 15, 9]
    (quotient_run h 19 15 9 rfl rfl rfl rfl rfl (by decide)
      (Real.sqrt_nonneg _)) rfl rfl rfl) ?_
  refine Runs.seq (neg h 9 9 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (copy hB 4 5 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (subtract hB 9 6 5 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.forget (copy hB 5 6 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  simp only [lsmrFile, pair, lsmrKeep, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lsmrRun (A : Matrix (Fin m) (Fin n) ℝ) [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (b : Fin m → ℝ) (k a : ℕ)
    (B X : ℕ × ℕ) :
    Runs I (layout B X a n) (sizes m n [n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
      ⟨[m, n, k, B.2, X.2], [B.1, X.1] ++ (List.range 20).map (a + ·)⟩
      (afterAlloc 20 lsmr.body) [(0, .vec b)] (lsmrFile (mrState A b k)) := by
  refine Runs.seq (Runs.wrap [n] [1]
    (clear_run h 1 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 0 2 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [m] [2, 8]
    (normalize_run h hB 2 8 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (adjoint A 2 4 rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [4, 7]
    (normalize_run h hB 4 7 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 4 6 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (move h 7 11 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 7 8 12 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (one h 16 rfl (by decide) rfl) ?_
  refine Runs.seq (zero h 17 rfl (by decide) rfl) ?_
  refine Runs.seq (one h 15 rfl (by decide) rfl) ?_
  refine Runs.seq (one h 18 rfl (by decide) rfl) ?_
  refine Runs.seq (Runs.wrap [n] [10]
    (clear_run h 10 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.loop (fun i => lsmrFile (mrState A b i)) k rfl ?_ ?_
  · simp only [lsmrFile, pair, lsmrKeep, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    have hr : 0 ≤ (mrState A b i).rho ∧ 0 ≤ (mrState A b i).rhoBar := by
      cases i with
      | zero => exact ⟨zero_le_one, zero_le_one⟩
      | succ => exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
    refine Runs.seq (Runs.wrap [m, n] [2, 4, 3, 5, 7, 8, 9]
      (bidiagonal_run A h hB (mrState A b i).p [n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
        (lsmrKeep (mrState A b i)) (by simp [lsmrKeep]) (by simp [lsmrKeep]))
      rfl rfl rfl) ?_
    exact Runs.wrap [n] [4, 6, 10, 5, 1, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
      (lsmrUpdate A h hB (mrState A b i) hr.1 hr.2) rfl rfl rfl

/-- Return the exact zero-start LSMR iterate at the supplied horizon. -/
noncomputable def lsmrSpec (A : Matrix (Fin m) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [r, c, k] (bs) → (xs) requires r = m ∧ c = n ensures
    xs = List.ofFn (mrState A (decv id m bs) k).x

/-- The oracle routine computes the analyzed LSMR iterate even at breakdown. -/
theorem lsmr_meets {A : Matrix (Fin m) (Fin n) ℝ} [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) : lsmr.Meets I (lsmrSpec A) := by
  routine_intro [r, c, k] (B, X) reads (bs) memory μ
  obtain ⟨rfl, rfl⟩ : m = r ∧ n = c := ⟨Eq.symm hpre.1, Eq.symm hpre.2⟩
  let b := decv id m bs
  have hx : μ.store.readBlock B.1 B.2 m = some (List.ofFn b) := by
    simp only [b, ofFn_decv (Store.length_of_readBlock hbs), hbs]
  obtain ⟨hb, hz⟩ : B.1 < μ.store.length ∧ X.1 < μ.store.length := by simpa using hl
  have hc : X.2 + n ≤ μ.store.len X.1 := by simpa using hroom
  refine writes_allocs (lens := [.var 0, .var 0, .var 1, .var 1, .var 1, .const 1, .const 1,
      .const 1, .var 1, .const 1, .const 1, .const 1, .const 1, .const 1, .const 1, .const 1,
      .const 1, .const 1, .const 1, .const 1])
    (ns := [m, m, n, n, n, 1, 1, 1, n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl ?_
  intro t hs hlens he
  have hi := initial (s := μ) (B := B) (X := X) (m := m) (n := n)
    (d := [m, m, n, n, n, 1, 1, 1, n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1]) (.vec b) hb hz hBX hx hc hs hlens he
  refine (lsmrRun A h hB b k μ.store.length B X hi).mono ?_ ?_
  · exact sup_le_sup le_sup_left le_rfl
  intro u _ ⟨hp, hu⟩ s' _ keep
  refine ⟨hp, [List.ofFn (mrState A b k).x], Mem.readBlocks_of_cons ?_ rfl, rfl⟩
  exact keep.readBlock_of hz (hu.read (i := 1) (v := .vec (mrState A b k).x) rfl rfl)

end NLAlib.Krylov.OracleSolvers
