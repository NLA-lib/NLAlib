/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Blas.GemmExecution
public import NLAlibTools.Blas.GemmAccuracy

/-!
# Componentwise accuracy of a shared-storage scalar Schur update

The output of the physical GEMM call is decoded from its original strided destination.
Only the visited scalar operations require range assumptions. An empty call preserves the
original destination without reading the factors or issuing any arithmetic operations.

## Main results

* `run_roundoff` bounds each returned destination word and identifies the untouched storage.
* `run_exact` recovers the exact Schur update when the visited operations are exact.
-/

@[expose] public section

namespace NLAlib.Blas.Gemm

open Ops Ops.ScalarMatrix
open scoped Matrix

variable {K Op Tst : Type} [Inhabited K] [Has ScalarOp Op]

/-- Input conditions for the physical update with nonempty operands. The input views may
share storage. Only destination columns must be separated by their leading dimension. -/
structure Inputs (v : View) (m : Mem K) (as bs : List K) : Prop where
  /-- Each operand points into a live buffer. -/
  live : m.Live [v.a, v.b, v.c]
  /-- Packed words read from the left factor. -/
  left : m.store.readView v.a.1 v.a.2 ⟨v.rows, some (v.inner, v.lda)⟩ = some as
  /-- Packed words read from the right factor. -/
  right : m.store.readView v.b.1 v.b.2 ⟨v.inner, some (v.cols, v.ldb)⟩ = some bs
  /-- Logical destination columns occupy distinct cells. -/
  stride : v.rows ≤ v.ldc

/-- A run succeeds, preserves the tape position and the memory outside its destination,
and returns destination words satisfying the supplied predicate. -/
def Returns (v : View) (I : Interp Op Tst K) (τ : Tape K) (m : Mem K)
    (P : List K → Prop) : Prop :=
  ∃ μ, run v I τ m = some μ ∧
    m.store.EqOff (Fp.inView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩) μ.store ∧
    μ.pos = m.pos ∧ ∃ ts,
      μ.store.readView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩ = some ts ∧ P ts

private theorem empty_error (dec : K → ℝ) {u : ℝ} (hu : 0 ≤ u) {r p c : ℕ}
    (he : r = 0 ∨ p = 0 ∨ c = 0) (as bs cs : List K) :
    UpdateError dec u r p c as bs cs cs := by
  rcases he with rfl | rfl | rfl
  · intro i; exact i.elim0
  · intro i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero, sub_self, abs_zero, mul_zero, add_zero]
    positivity
  · intro i j; exact j.elim0

/-- The physical untransposed Schur update satisfies the componentwise standard-model bound
on its actual output. Empty dimensions require neither factor reads nor arithmetic ranges. -/
theorem run_roundoff (v : View) {M : Machine K} {I : Interp Op Tst K} (hI : IsScalar M I)
    {τ : Tape K} {m : Mem K} {dec : K → ℝ} {u : ℝ} (hu : 0 ≤ u)
    {as bs cs : List K}
    (hc : m.store.readView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩ = some cs)
    (hin : ¬ v.empty → Inputs v m as bs)
    (hr : ¬ v.empty → UpdateRange M dec u v.rows v.inner v.cols as bs cs) :
    Returns v I τ m (UpdateError dec u v.rows v.inner v.cols as bs cs) := by
  by_cases he : v.empty
  · exact ⟨m, run_empty _ _ _ _ he, Store.EqOff.refl _ _, rfl, cs,
      hc, empty_error dec hu he as bs cs⟩
  · have hp : 0 < v.rows ∧ 0 < v.inner ∧ 0 < v.cols := by unfold View.empty at he; omega
    have hi := hin he
    obtain ⟨μ, hm, hf, hpos, ts, hts, hpost⟩ :=
      run_nonempty v hI hp hi.live hi.left hi.right hc hi.stride
    exact ⟨μ, hm, hf, hpos, ts, hts, updateSpec_roundoff hu (hr he) hpost⟩

/-- The actual destination represents the exact Schur update when each arithmetic operation
encountered has zero rounding error. -/
theorem run_exact (v : View) {M : Machine K} {I : Interp Op Tst K} (hI : IsScalar M I)
    {τ : Tape K} {m : Mem K} {dec : K → ℝ} {as bs cs : List K}
    (hc : m.store.readView v.c.1 v.c.2 ⟨v.rows, some (v.cols, v.ldc)⟩ = some cs)
    (hin : ¬ v.empty → Inputs v m as bs)
    (hr : ¬ v.empty → UpdateRange M dec 0 v.rows v.inner v.cols as bs cs) :
    Returns v I τ m (fun ts => decodeMatrix dec v.rows v.cols ts =
      decodeMatrix dec v.rows v.cols cs -
        decodeMatrix dec v.rows v.inner as * decodeMatrix dec v.inner v.cols bs) := by
  obtain ⟨μ, hm, hf, hpos, ts, hts, he⟩ :=
    run_roundoff (τ := τ) v hI le_rfl hc hin hr
  refine ⟨μ, hm, hf, hpos, ts, hts, ?_⟩
  ext i j
  simpa only [zero_mul, add_zero, one_pow, sub_self, abs_nonpos_iff, sub_eq_zero] using he i j

end NLAlib.Blas.Gemm
