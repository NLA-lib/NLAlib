/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.BatchedOracle
public import NLAlib.Ops.RoutineSyntax
public import NLAlib.Ops.Logic.Functional

/-!
# Batched oracle programs for low-rank sketches

Generalized Nyström submits both test matrices at entry. Randomized SVD uses
the first answer as its second input. These routines expose the oracle phase
only and accept any operation signature with the batched oracle group.

## Main results

* `NLAlib.LowRank.batchedGeneralizedNystrom_oracleCost` counts one pass.
* `NLAlib.LowRank.batchedRSVD_oracleCost` counts two passes.
-/

@[expose] public section

namespace NLAlib.LowRank

open Ops
open scoped Matrix

variable {Op Tst : Type} [Has BatchedOperatorOp Op]

/-- Read two starting matrices together and write the forward and adjoint sketches. -/
def batchedGeneralizedNystrom : Routine Op Tst :=
  routine% [m, n, l, p] (X : n * l, P : m * p) → (Y : m * l, Z : n * p) {
    call (Has.inj BatchedOperatorOp.both) [l, p] (X, P) → (Y, Z)
  }

/-- Apply the adjoint to the materialized first sketch. -/
def batchedRSVD : Routine Op Tst :=
  routine% [m, n, l] (X : n * l) → (Y : m * l, Z : n * l) {
    call (Has.inj BatchedOperatorOp.forward) [l] (X) → (Y);
    call (Has.inj BatchedOperatorOp.adjoint) [l] (Y) → (Z)
  }

/-- One pass, with independent forward and adjoint widths. -/
theorem batchedGeneralizedNystrom_oracleCost (m n l p : ℕ) :
    Count.oracleCost (stmtCost (batchedGeneralizedNystrom : Routine Op Tst).body
      [m, n, l, p, 0, 0, 0, 0]) = (1, l, p) := by
  simp [batchedGeneralizedNystrom, stmtCost, useCost, IExp.evalList, IExp.eval,
    BatchedOperatorOp.cost]

/-- Two passes of the same width, one in each direction. -/
theorem batchedRSVD_oracleCost (m n l : ℕ) :
    Count.oracleCost (stmtCost (batchedRSVD : Routine Op Tst).body
      [m, n, l, 0, 0, 0]) = (2, l, l) := by
  simp [batchedRSVD, stmtCost, useCost, IExp.evalList, IExp.eval, BatchedOperatorOp.cost]

variable {m n l p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
  {I : Interp Op Tst ℝ} [h : IsBatchedOracle I A] (τ : Tape ℝ)
  {s : Mem ℝ} {X : Matrix (Fin n) (Fin l) ℝ} {P : Matrix (Fin m) (Fin p) ℝ}

local notation "codec" => EntryCodec.scalar ℝ

/-- Both products are available after one call on the supplied test matrices. -/
theorem batchedGeneralizedNystrom_writes (hs : 4 ≤ s.store.length)
    (hx : s.store.readBlock 0 0 (n * l) = some ((codec).packFinMatrix X))
    (hp : s.store.readBlock 1 0 (m * p) = some ((codec).packFinMatrix P))
    (hy : m * l ≤ s.store.len 2) (hz : n * p ≤ s.store.len 3) :
    Writes .total I τ batchedGeneralizedNystrom.body
      (Env.frame [m, n, l, p] (slots 4))
      (Store.inBlock 2 0 (m * l) ⊔ Store.inBlock 3 0 (n * p))
      (fun t => t.pos = s.pos ∧
        t.store.readBlock 2 0 (m * l) = some ((codec).packFinMatrix (A * X)) ∧
        t.store.readBlock 3 0 (n * p) = some ((codec).packFinMatrix (Aᴴ * P))) s := by
  refine writes_call_fn2 (h.exact_call .both) (d := [l, p]) (a := [(0, 0), (1, 0)])
    (z₁ := (2, 0)) (z₂ := (3, 0))
    (xs := [(codec).packFinMatrix X, (codec).packFinMatrix P]) rfl rfl rfl rfl rfl trivial
    (Fp.disj_inBlock_of_ne (by omega)) ?_ ?_ (BatchedOperatorOp.kernel_both A X P)
    ?_ ?_ (by simpa using hy) (by simpa using hz)
  · simp [Mem.Live]; omega
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, hx, hp]
  · simp [EntryCodec.scalar, mul_comm]
  · simp [EntryCodec.scalar, mul_comm]

/-- The second pass consumes the first sketch and leaves it available for reconstruction. -/
theorem batchedRSVD_writes (hs : 3 ≤ s.store.length)
    (hx : s.store.readBlock 0 0 (n * l) = some ((codec).packFinMatrix X))
    (hy : m * l ≤ s.store.len 1) (hz : n * l ≤ s.store.len 2) :
    Writes .total I τ batchedRSVD.body (Env.frame [m, n, l] (slots 3))
      (Store.inBlock 1 0 (m * l) ⊔ Store.inBlock 2 0 (n * l))
      (fun t => t.pos = s.pos ∧
        t.store.readBlock 1 0 (m * l) = some ((codec).packFinMatrix (A * X)) ∧
        t.store.readBlock 2 0 (n * l) = some ((codec).packFinMatrix (Aᴴ * (A * X)))) s := by
  refine Writes.seq (writes_call_fn1 (h.exact_call .forward) (d := [l])
    (a := [(0, 0)]) (z := (1, 0)) (xs := [(codec).packFinMatrix X])
    rfl rfl rfl rfl rfl trivial ?_ ?_ (BatchedOperatorOp.kernel_forward A X)
    ?_ (by simpa using hy)) ?_
  · simp [Mem.Live]; omega
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, hx]
  · simp [EntryCodec.scalar, mul_comm]
  rintro t ht ⟨hpos, hY⟩
  refine (writes_call_fn1 (h.exact_call .adjoint) (d := [l]) (a := [(1, 0)])
    (z := (2, 0)) (xs := [(codec).packFinMatrix (A * X)]) (m := t) (l := n * l)
    rfl rfl rfl rfl rfl trivial ?_ ?_ (BatchedOperatorOp.kernel_adjoint A (A * X))
    ?_ ?_).mono le_rfl ?_
  · simp [Mem.Live, ht.length_eq]; omega
  · simp [BatchedOperatorOp.kernel, Mem.readBlocks, hY]
  · simp [EntryCodec.scalar, mul_comm]
  · simpa [ht.len_eq] using hz
  · intro u hu hpost
    exact ⟨hpost.1.trans hpos, hu.readBlock_of hY (by simp [Store.inBlock]), hpost.2⟩

end NLAlib.LowRank
