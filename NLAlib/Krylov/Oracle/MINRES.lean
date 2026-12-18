/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Bidiagonal

public import NLAlib.Krylov.Oracle.ShortMINRES

/-!
# Exact execution of short MINRES

The two stored directions and two rotations reproduce the real Paige–Saunders state.

## Main results

* `NLAlib.Krylov.OracleSolvers.minres_meets` identifies the returned solution.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open Ops Ops.RealKernels SpectralKernels Registers
open scoped Matrix

variable {L : Layout} {n : ℕ} {I : Interp DenseSpectralOracleOp CmpTst ℝ}

private noncomputable def symFile (s : MINRESState ℝ (Fin n)) : File :=
  [(1, .vec s.x), (2, .vec s.lanczos.prev), (3, .vec s.lanczos.cur), (5, .vec s.d₁),
    (6, .vec s.d₂), (8, .scalar s.lanczos.beta), (9, .scalar s.c₁), (10, .scalar s.s₁),
    (11, .scalar s.c₂), (12, .scalar s.s₂), (13, .scalar s.phi)]

private theorem guard_eq (a b : ℝ) :
    (if 0 < pivot a b then 1 / pivot a b else 0) = 1 / pivot a b := by
  split
  · rfl
  · rw [le_antisymm (le_of_not_gt ‹_›) (show 0 ≤ pivot a b from Real.sqrt_nonneg _), div_zero]

private theorem symRun (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (s : MINRESState ℝ (Fin n)) :
    Runs I L [n, n, n, n, n, n, n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      (Env.frame [n] ([2, 3, 4, 5, 6, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18].map L.ptr)) symUpdate
      ((4, .vec (A *ᵥ s.lanczos.cur)) :: symFile s) (symFile (shortStep A s)) := by
  unfold symUpdate
  refine Runs.seq (neg h 8 16 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (subtract hB 16 2 4 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (dot hB 3 4 7 rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (neg h 7 16 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (subtract hB 16 3 4 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 3 2 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 4 3 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (mul h 12 8 17 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 11 8 18 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [3, 8]
    (normalize_run h hB 3 8 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (mul h 9 18 16 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 10 7 14 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (plus h 16 14 16 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 10 18 14 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (mul h 9 7 15 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (neg h 14 14 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (plus h 15 14 14 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (move h 9 11 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (move h 10 12 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (Runs.wrap [] [14, 8, 9, 10, 15, 18]
    (rotate_run h 14 8 9 10 15 18 rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 2 4 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (neg h 17 17 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (subtract hB 17 6 4 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (neg h 16 16 rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (subtract hB 16 5 4 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 5 6 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (one h 14 rfl (by decide) rfl) ?_
  refine Runs.seq (Runs.wrap [] [14, 15, 16]
    (quotient_run h 14 15 16 rfl rfl rfl rfl rfl (by decide)
      (Real.sqrt_nonneg _)) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [5]
    (clear_run h 5 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (axpy hB 16 4 5 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (mul h 9 13 16 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.seq (axpy hB 16 5 1 rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (mul h 10 13 13 rfl rfl rfl rfl rfl (by decide) rfl rfl) ?_
  refine Runs.forget (neg h 13 13 rfl rfl rfl (by decide) rfl rfl) ?_
  simp only [symFile, shortStep, guard_eq, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  simp only [lookup, Nat.reduceEqDiff, if_true, if_false, zero_add, and_self]

private theorem minresRun (A : Matrix (Fin n) (Fin n) ℝ) [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (b : Fin n → ℝ) (k a : ℕ)
    (B X : ℕ × ℕ) :
    Runs I (layout B X a n) [n, n, n, n, n, n, n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
      ⟨[n, k, B.2, X.2], [B.1, X.1] ++ (List.range 17).map (a + ·)⟩
      (afterAlloc 17 minres.body) [(0, .vec b)] (symFile (shortState A b k)) := by
  refine Runs.seq (Runs.wrap [n] [1]
    (clear_run h 1 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [2]
    (clear_run h 2 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [5]
    (clear_run h 5 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [6]
    (clear_run h 6 n rfl (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (copy hB 0 3 rfl rfl rfl (by decide) (by decide) rfl rfl rfl) ?_
  refine Runs.seq (Runs.wrap [n] [3, 13]
    (normalize_run h hB 3 13 rfl rfl rfl (by decide) (by decide) (by decide)) rfl rfl rfl) ?_
  refine Runs.seq (zero h 8 rfl (by decide) rfl) ?_
  refine Runs.seq (one h 9 rfl (by decide) rfl) ?_
  refine Runs.seq (one h 11 rfl (by decide) rfl) ?_
  refine Runs.seq (zero h 10 rfl (by decide) rfl) ?_
  refine Runs.seq (zero h 12 rfl (by decide) rfl) ?_
  refine Runs.loop (fun i => symFile (shortState A b i)) k rfl ?_ ?_
  · simp only [symFile, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i
    refine Runs.seq (forward A 3 4 rfl rfl rfl (by decide) rfl rfl rfl) ?_
    exact Runs.wrap [n] [2, 3, 4, 5, 6, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
      (symRun A h hB (shortState A b i)) rfl rfl rfl

/-- The short recurrence satisfies the same MINRES specification as full Arnoldi
on symmetric invertible systems. Its recurrence identity needs no such hypotheses. -/
theorem minres_meets {A : Matrix (Fin n) (Fin n) ℝ} [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) : minres.Meets I (Arnoldi.minresSpec A) := by
  routine_intro [m, k] (B, X) reads (bs) memory μ
  obtain rfl : n = m := Eq.symm hpre
  let b := decv id n bs
  have hx : μ.store.readBlock B.1 B.2 n = some (List.ofFn b) := by
    simp only [b, ofFn_decv (Store.length_of_readBlock hbs), hbs]
  obtain ⟨hb, hz⟩ : B.1 < μ.store.length ∧ X.1 < μ.store.length := by simpa using hl
  have hc : X.2 + n ≤ μ.store.len X.1 := by simpa using hroom
  refine writes_allocs (lens := [.var 0, .var 0, .var 0, .var 0, .var 0, .const 1, .const 1,
      .const 1, .const 1, .const 1, .const 1, .const 1, .const 1, .const 1, .const 1,
      .const 1, .const 1])
    (ns := [n, n, n, n, n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl ?_
  intro t hs hlens he
  have hi := initial (s := μ) (B := B) (X := X) (m := n) (n := n)
    (d := [n, n, n, n, n, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (.vec b) hb hz hBX hx hc hs hlens he
  refine (minresRun A h hB b k μ.store.length B X hi).mono ?_ ?_
  · exact sup_le_sup le_sup_left le_rfl
  intro u _ ⟨hp, hu⟩ s' _ keep
  refine ⟨hp, [List.ofFn (shortState A b k).x], Mem.readBlocks_of_cons ?_ rfl, ?_⟩
  · exact keep.readBlock_of hz (hu.read (i := 1) (v := .vec (shortState A b k).x) rfl rfl)
  · rw [shortState_eq]; rfl

/-- With a symmetric invertible oracle the short program returns the GMRES iterate. -/
theorem minres_gmres_meets {A : Matrix (Fin n) (Fin n) ℝ} [IsBatchedOracle I A]
    (h : ExactLocal I) (hB : RCLikeBlas.IsExact I) (ha : A.IsHermitian) (hu : IsUnit A) :
    minres.Meets I (Arnoldi.gmresSpec A) := by
  simpa only [Arnoldi.minresSpec, Arnoldi.gmresSpec, ha.minresState_x_eq_gmresIterate hu] using
    minres_meets (A := A) h hB

end NLAlib.Krylov.OracleSolvers
