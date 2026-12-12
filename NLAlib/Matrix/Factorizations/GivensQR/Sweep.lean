/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Trace
public import NLAlib.Matrix.Factorizations.GivensQR.Routine

/-!
# The two loops of packed full Givens QR

The loop indices select exactly the adjacent elimination and column represented in the
word-level traversal. The full basis and the transformed rectangular factor remain readable
in their respective buffers after every round.

## Main results

* `NLAlib.GivensQR.sweep_writes_of` composes the elimination steps into the stored factors.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops

variable {O Q : Type} [Has ScalarOp O] [Has CmpTst Q]

/-- The original double loop in the QR routine's frame, after allocating T, C, S and W. -/
def sweepBody : Stmt O Q :=
  .loop (.var 1) (.loop (.var 0 - (.var 5 + .const 1))
    (.frame [.var 0, .var 1, .var 5, .var 0 - (.var 6 + .const 2)]
      [⟨3, .const 0⟩, ⟨1, .var 3⟩, ⟨4, .const 0⟩, ⟨5, .const 0⟩, ⟨6, .const 0⟩] eliminatePair))

/-- Frame of the allocated sweep within the original three-port QR program. -/
def sweepFrame (m n B : ℕ) (a q r : ℕ × ℕ) : Env :=
  ((((Env.frame [m, n] [a, q, r]).pushBuf B).pushBuf (B + 1)).pushBuf (B + 2)).pushBuf (B + 3)

/-- The output basis and local QR scratch are the only buffers writable during the sweep. -/
def sweepRegion (m B : ℕ) (q : ℕ × ℕ) : Fp := Store.inBlock q.1 q.2 (2 * (m * m)) ⊔ Fp.above B

/-- The triangular factor occupies the first local buffer, and the basis sits in its output. -/
def Stored {m n : ℕ} (B : ℕ) (q : ℕ × ℕ) (s : Factors m n) (μ : Mem ℝ) : Prop :=
  HoldsMatrix (B, 0) s.r μ.store ∧ HoldsMatrix q s.q μ.store

/-- The contract of a single elimination used to compose the loops. -/
def Eliminates (M : Machine ℝ) (I : Interp O Q ℝ) : Prop :=
  ∀ {m n B : ℕ} {q : ℕ × ℕ} {τ : Tape ℝ} {μ : Mem ℝ} (j : Fin n) (k next : Fin m),
    next.val = k.val + 1 → ∀ s : Factors m n, q.1 < B → HoldsMatrix (B, 0) s.r μ.store →
    HoldsMatrix q s.q μ.store → 2 ≤ μ.store.len (B + 1) → 2 ≤ μ.store.len (B + 2) →
    10 ≤ μ.store.len (B + 3) →
    Writes .total I τ eliminatePair
      (Env.frame [m, n, j, k] [(B, 0), q, (B + 1, 0), (B + 2, 0), (B + 3, 0)])
      (sweepRegion m B q) (fun ν => ν.pos = μ.pos ∧ Stored B q (step M j k next s) ν) μ

/-- The completed sweep realizes the matrix trace in both buffers and preserves the tape. -/
theorem sweep_writes_of {M : Machine ℝ} {I : Interp O Q ℝ} (elim : Eliminates M I)
    {m n B : ℕ} {q a r : ℕ × ℕ} {τ : Tape ℝ} {μ : Mem ℝ} (S : Factors m n)
    (qold : q.1 < B) (hT : HoldsMatrix (B, 0) S.r μ.store) (hU : HoldsMatrix q S.q μ.store)
    (hC : 2 ≤ μ.store.len (B + 1)) (hSn : 2 ≤ μ.store.len (B + 2))
    (hW : 10 ≤ μ.store.len (B + 3)) :
    Writes .total I τ sweepBody (sweepFrame m n B a q r) (sweepRegion m B q)
      (fun ν => ν.pos = μ.pos ∧ Stored B q (fold M S) ν) μ := by
  let F := sweepRegion m B q
  let state (s : Factors m n) (ν : Mem ℝ) := ν.pos = μ.pos ∧ Stored B q s ν
  let cols := columnPrefix (step M) S
  unfold sweepBody
  refine writes_loop (N := n) rfl (fun _ => F) (fun _ _ => le_rfl)
    (fun j => state (cols j)) ⟨rfl, hT, hU⟩ ?_
  intro j hj μ₁ fr₁ init
  let rows := rowPrefix (step M) j (cols j)
  refine writes_loop (N := m - (j + 1)) rfl (fun _ => F) (fun _ _ => le_rfl)
    (fun t => state (rows t)) init ?_
  intro t ht μ₂ fr₂ h
  let k : Fin m := ⟨m - (t + 2), by omega⟩
  let next : Fin m := ⟨m - (t + 1), by omega⟩
  have adjacent : next.val = k.val + 1 := by dsimp [k, next]; omega
  have w := elim (τ := τ) ⟨j, hj⟩ k next adjacent (rows t) qold h.2.1 h.2.2
    (by rw [fr₂.len_eq, fr₁.len_eq]; exact hC)
    (by rw [fr₂.len_eq, fr₁.len_eq]; exact hSn)
    (by rw [fr₂.len_eq, fr₁.len_eq]; exact hW)
  have last : B + 3 < μ₂.store.length := Store.lt_length_of_lt_len
    (show 0 < μ₂.store.len (B + 3) by rw [fr₂.len_eq, fr₁.len_eq]; omega)
  refine (w.in_frame rfl rfl ?_).mono le_rfl ?_
  · simp only [Mem.live_cons, Mem.live_nil, and_true]
    exact ⟨by omega, by omega, by omega, by omega, last⟩
  · intro ν _ ⟨pos, read⟩
    refine ⟨pos.trans h.1, ?_⟩
    simpa only [rows, rowPrefix, round, dif_pos hj, dif_pos ht, k, next] using read

end NLAlib.GivensQR
