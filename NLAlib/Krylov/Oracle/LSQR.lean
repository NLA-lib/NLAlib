/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Bidiagonal

/-!
# Exact execution of LSQR

Each iteration executes one product pair followed by local rotations.

## Main results

* `NLAlib.Krylov.OracleSolvers.lsqr_meets` identifies the returned solution.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Ops Ops.RealKernels SpectralKernels Registers
open scoped Matrix

variable {L : Layout} {m n : ℕ} {I : Interp DenseSpectralOracleOp CmpTst ℝ}

private noncomputable def lsqrKeep (s : QRState m n) : File :=
  [(1, .vec s.x), (6, .vec s.h), (10, .scalar s.u), (11, .scalar s.f)]

private noncomputable def lsqrFile (s : QRState m n) := pair s.p (lsqrKeep s)

private theorem lsqrUpdate (A : Matrix (Fin m) (Fin n) ℝ)
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (s : QRState m n) :
    Runs I L (sizes m n [1, 1, 1, 1, 1, 1])
      (Env.frame [n] ([4, 6, 5, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15].map L.ptr))
      qrUpdate (pair (gkStep A s.p) (lsqrKeep s)) (lsqrFile (qrStep A s)) := by
  unfold qrUpdate
  refine Runs.seq (Runs.wrap [] [10, 8, 12, 13, 14, 9]
    (rotate_run h 10 8 12 13 14 9 rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (mul h 12 11 15 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 13 11 11 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (neg h 11 11 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [15, 14, 9]
    (quotient_run h 15 14 9 rfl rfl rfl rfl rfl (by decide)
      (Real.sqrt_nonneg _)) rfl rfl rfl) ?_
  refine Runs.seq (axpy hB 9 6 1 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (mul h 13 7 15 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 12 7 10 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [15, 14, 9]
    (quotient_run h 15 14 9 rfl rfl rfl rfl rfl (by decide)
      (Real.sqrt_nonneg _)) rfl rfl rfl) ?_
  refine Runs.seq (neg h 9 9 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (copy hB 4 5 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (subtract hB 9 6 5 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.forget (copy hB 5 6 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  simp only [lsqrFile, pair, lsqrKeep, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lsqrRun (A : Matrix (Fin m) (Fin n) ℝ) [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (b : Fin m → ℝ) (k a : ℕ)
    (B X : ℕ × ℕ) :
    Runs I (layout B X a n) (sizes m n [1, 1, 1, 1, 1, 1])
      ⟨[m, n, k, B.2, X.2], [B.1, X.1] ++ (List.range 14).map (a + ·)⟩
      (afterAlloc 14 lsqr.body) [(0, .vec b)] (lsqrFile (qrState A b k)) := by
  refine Runs.seq (Runs.wrap [n] [1]
    (clear_run h 1 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 0 2 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [m] [2, 8]
    (normalize_run h hB 2 8 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (adjoint A 2 4 rfl rfl rfl (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [4, 7]
    (normalize_run h hB 4 7 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 4 6 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (move h 7 10 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (move h 8 11 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.loop (fun i => lsqrFile (qrState A b i)) k rfl ?_ ?_
  · simp only [lsqrFile, pair, lsqrKeep, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    refine Runs.seq (Runs.wrap [m, n] [2, 4, 3, 5, 7, 8, 9]
      (bidiagonal_run A h hB (qrState A b i).p [1, 1, 1, 1, 1, 1]
        (lsqrKeep (qrState A b i)) (by simp [lsqrKeep]) (by simp [lsqrKeep]))
      rfl rfl rfl) ?_
    exact Runs.wrap [n] [4, 6, 5, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15]
      (lsqrUpdate A h hB (qrState A b i)) rfl rfl rfl

/-- Return the exact zero-start LSQR iterate at the supplied horizon. -/
noncomputable def lsqrSpec (A : Matrix (Fin m) (Fin n) ℝ) : Routine.Spec ℝ :=
  spec% [r, c, k] (bs) → (xs) requires r = m ∧ c = n ensures
    xs = List.ofFn (qrState A (decv id m bs) k).x

/-- The oracle routine computes the analyzed LSQR iterate even at breakdown. -/
theorem lsqr_meets {A : Matrix (Fin m) (Fin n) ℝ} [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) : lsqr.Meets I (lsqrSpec A) := by
  routine_intro [r, c, k] (B, X) reads (bs) memory μ
  obtain ⟨rfl, rfl⟩ : m = r ∧ n = c := ⟨Eq.symm hpre.1, Eq.symm hpre.2⟩
  let b := decv id m bs
  have hx : μ.store.readBlock B.1 B.2 m = some (List.ofFn b) := by
    simp only [b, ofFn_decv (Store.length_of_readBlock hbs), hbs]
  obtain ⟨hb, hz⟩ : B.1 < μ.store.length ∧ X.1 < μ.store.length := by simpa using hl
  have hc : X.2 + n ≤ μ.store.len X.1 := by simpa using hroom
  refine writes_allocs (lens := [.var 0, .var 0, .var 1, .var 1, .var 1, .const 1, .const 1,
      .const 1, .const 1, .const 1, .const 1, .const 1, .const 1, .const 1])
    (ns := [m, m, n, n, n, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl ?_
  intro t hs hlens he
  have hi := initial (s := μ) (B := B) (X := X) (m := m) (n := n)
    (d := [m, m, n, n, n, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (.vec b) hb hz hBX hx hc hs hlens he
  refine (lsqrRun A h hB b k μ.store.length B X hi).mono ?_ ?_
  · exact sup_le_sup le_sup_left le_rfl
  intro u _ ⟨hp, hu⟩ s' _ keep
  refine ⟨hp, [List.ofFn (qrState A b k).x], Mem.readBlocks_of_cons ?_ rfl, rfl⟩
  exact keep.readBlock_of hz (hu.read (i := 1) (v := .vec (qrState A b k).x) rfl rfl)

end NLAlib.Krylov.OracleSolvers
