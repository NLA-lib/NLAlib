/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Sweep
public import NLAlib.Matrix.Factorizations.GivensQR.Initialization
public import NLAlib.Ops.Logic.AllocatedRun
public import NLAlib.Ops.Blas.MatrixCorrect

/-!
# Packed full QR initialization and output

The input is stagedSweep before the basis is initialized. The trapezoidal factor is copied
last, including for overlapping caller buffers. All four temporary buffers are released.

## Main results

* `NLAlib.GivensQR.eval_of_eliminates`
  connects the full QR program to its sequence of eliminations.
-/

@[expose] public section
namespace NLAlib.GivensQR
open Ops

variable {O T : Type} [Has ScalarOp O] [Has CmpTst T]

/-- Sizes of the temporary matrix, coefficient pair and rotation workspace. -/
private def scratchSizes (m n : ℕ) : List ℕ := [2 * m * n, 2, 2, 10]
/-- Allocation lengths in the full QR caller frame. -/
private def scratchLengths : List IExp :=
  [.const 2 * .var 0 * .var 1, .const 2, .const 2, .const 10]

/-- Staging, identity initialization, QR sweep and final copy. -/
private def stagedSweep (sweep : Stmt O T) : Stmt O T :=
  .seq (.frame [.var 0, .var 1] [⟨0, .var 2⟩, ⟨3, .const 0⟩] PairMatrix.copyRoutine.body)
    (.seq (.frame [.var 0] [⟨1, .var 3⟩] PairMatrix.identityRoutine.body)
      (.seq sweep (.frame [.var 0, .var 1] [⟨3, .const 0⟩, ⟨2, .var 4⟩]
        PairMatrix.copyRoutine.body)))

/-- Popping temporary buffers commutes with a write in a surviving buffer. -/
private theorem iterate_pop_updBlock {K : Type} (k : ℕ) (x : Store K) (r : ℕ × ℕ) (words : List K)
    (hk : r.1 + k < x.length) :
    Store.pop^[k] (x.updBlock r.1 r.2 words) = (Store.pop^[k] x).updBlock r.1 r.2 words := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Store.pop_updBlock_of_lt (by omega)]
    exact ih _ (by simp [Store.pop]; omega)

/-- Evaluate the actual initialization, execute a verified QR sweep, and commit the returned
factors in the same order as a dense QR call. The caller buffers may overlap arbitrarily. -/
private theorem eval_of_sweep {I : Interp O T ℝ} {M : Machine ℝ} (hS : IsScalar M I)
    (hz : M.lit 0 = 0) (ho : M.lit 1 = 1) {τ : Tape ℝ} {m n : ℕ} {s : Mem ℝ}
    {a q r : ℕ × ℕ} {A R : Matrix (Fin m) (Fin n) ℂ} {Q : Matrix (Fin m) (Fin m) ℂ}
    (sweep : Stmt O T)
    (tree : program = Stmt.allocs scratchLengths (stagedSweep sweep))
    (live : s.Live [a, q, r]) (input : HoldsMatrix a A s.store)
    (qr : q.2 + 2 * (m * m) ≤ s.store.len q.1) (rr : r.2 + 2 * (m * n) ≤ s.store.len r.1)
    (run : ∀ (v : Mem ℝ), v.store.length = s.store.length + 4 →
      (∀ i : Fin 4, v.store.len (s.store.length + i) = (scratchSizes m n)[i]) →
      HoldsMatrix (s.store.length, 0) A v.store →
      HoldsMatrix q (1 : Matrix (Fin m) (Fin m) ℂ) v.store →
      Writes .total I τ sweep (sweepFrame m n s.store.length a q r)
        (Store.inBlock q.1 q.2 (2 * (m * m)) ⊔ Fp.above s.store.length)
        (fun w => w.pos = v.pos ∧ HoldsMatrix (s.store.length, 0) R w.store ∧
          HoldsMatrix q Q w.store) v) :
    eval I τ program (Env.frame [m, n] [a, q, r]) s =
      some ((s.updBlock q (matrixWords Q)).updBlock r (matrixWords R)) := by
  let B := s.store.length
  let t : ℕ × ℕ := (B, 0)
  let v : Mem ℝ := ⟨s.store.pushAll (scratchSizes m n), s.pos⟩
  let ρ := sweepFrame m n B a q r
  obtain ⟨al, ql, rl, _⟩ : a.1 < B ∧ q.1 < B ∧ r.1 < B ∧ True := by simpa [Mem.Live, B] using live
  have len : v.store.length = B + 4 := Store.length_pushAll _ _
  have sz (i : Fin 4) : v.store.len (B + i) = (scratchSizes m n)[i] :=
    Store.len_pushAll _ _ _ i.isLt
  have below : Store.Below B s.store v.store := Store.below_pushAll _ _
  have tl : t.1 < v.store.length := by change B < _; omega
  have ta : t.1 ≠ a.1 := by change B ≠ _; omega
  have tq : t.1 ≠ q.1 := by change B ≠ _; omega
  have tr : t.1 ≠ r.1 := by change B ≠ _; omega
  have ts : t.2 + 2 * (m * n) ≤ v.store.len t.1 := by
    have h := sz 0
    simpa [scratchSizes, Nat.mul_assoc, t] using h.ge
  have ac : v.store.readBlock a.1 a.2 (2 * (m * n)) = some (matrixWords A) := by
    rw [below.readBlock al]
    simpa only [HoldsMatrix, Nat.mul_comm m n] using input
  have liveAT : v.Live [a, t] := by simp [Mem.Live, tl]; omega
  have copy := PairMatrix.copy_writes (τ := τ) hS liveAT (Fp.disj_inBlock_of_ne ta.symm) ac ts
  have copy' := copy.in_frame (ρ := ρ) (ds := [.var 0, .var 1])
    (args := [⟨0, .var 2⟩, ⟨3, .const 0⟩])
    rfl rfl liveAT
  obtain ⟨v₁, e₁, f₁, p₁, ar⟩ := wp_total_iff.mp copy'
  have qr₁ : q.2 + 2 * (m * m) ≤ v₁.store.len q.1 := by rw [f₁.len_eq, (below _ ql).1]; exact qr
  have liveQ : v₁.Live [q] := by simp [Mem.Live, f₁.length_eq, len]; omega
  have init := PairMatrix.identity_writes (τ := τ) hS qr₁
  have init' := init.in_frame (ρ := ρ) (ds := [.var 0]) (args := [⟨1, .var 3⟩]) rfl rfl liveQ
  obtain ⟨v₂, e₂, f₂, idWords, p₂⟩ := wp_total_iff.mp init'
  have input₂ : HoldsMatrix t A v₂.store := by
    change v₂.store.readBlock t.1 t.2 (2 * (n * m)) = _
    rw [f₂.readBlock_eq (fun _ _ h => tq h.1)]
    simpa only [Nat.mul_comm n m] using ar
  have identity₂ : HoldsMatrix q (1 : Matrix (Fin m) (Fin m) ℂ) v₂.store :=
    holdsMatrix_one_of_holdsVec (by simpa only [ho, hz] using idWords)
  obtain ⟨v₃, e₃, f₃, p₃, hR, hQ⟩ := wp_total_iff.mp
    (run v₂ (f₂.length_eq.trans (f₁.length_eq.trans len))
      (fun i => by rw [f₂.len_eq, f₁.len_eq]; exact sz i) input₂ identity₂)
  let F := Store.inBlock q.1 q.2 (2 * (m * m)) ⊔ Fp.above B
  have f : Store.EqOff F v.store v₃.store :=
    ((f₁.mono (fun _ _ h => Or.inr (by change B ≤ _; exact h.1.ge))).trans
      (f₂.mono (fun _ _ h => Or.inl h))).trans f₃
  have len₃ := f.length_eq.trans len
  have liveTR : v₃.Live [t, r] := by simp [Mem.Live, t, len₃]; omega
  have rr₃ : r.2 + 2 * (m * n) ≤ v₃.store.len r.1 := by rw [f.len_eq, (below _ rl).1]; exact rr
  have last := PairMatrix.copy_writes (τ := τ) hS liveTR (Fp.disj_inBlock_of_ne tr)
    (by simpa only [HoldsMatrix, Nat.mul_comm n m] using hR) rr₃
  have last' := last.in_frame (ρ := ρ) (ds := [.var 0, .var 1])
    (args := [⟨3, .const 0⟩, ⟨2, .var 4⟩])
    rfl rfl liveTR
  obtain ⟨v₄, e₄, f₄, p₄, readR⟩ := wp_total_iff.mp last'
  have afterR := f₄.eq_updBlock readR
  have afterQ : Store.pop^[4] v₃.store = s.store.updBlock q.1 q.2 (matrixWords Q) :=
    f.iterate_pop.eq_updBlock (by
      change (Store.pop^[4] v₃.store).readBlock q.1 q.2 (2 * (m * m)) = _
      rw [(Store.below_iterate_pop 4 len₃).readBlock ql]; exact hQ)
  rw [tree, eval_allocs (ns := scratchSizes m n) (by rfl)]
  change (eval I τ (stagedSweep sweep) ρ v).map _ = _
  have seq {b c : Stmt O T} {x y z : Mem ℝ} (e : eval I τ b ρ x = some y)
      (f : eval I τ c ρ y = some z) : eval I τ (.seq b c) ρ x = some z := by
    change (eval I τ b ρ x).bind _ = _
    rw [e]
    exact f
  have done : eval I τ (stagedSweep sweep) ρ v = some v₄ := seq e₁ (seq e₂ (seq e₃ e₄))
  rw [done]
  change some (Mem.mk (Store.pop^[4] v₄.store) v₄.pos) = some (Mem.mk _ _)
  simp only [Option.some.injEq, Mem.mk.injEq]
  constructor
  · rw [afterR, iterate_pop_updBlock 4 v₃.store r (matrixWords R) (by omega), afterQ]
    rfl
  · exact p₄.trans (p₃.trans (p₂.trans p₁))

/-- The full program, with all temporary storage scoped out, writes the factors of the
word-level QR fold. The equation includes the input copy and output alias behavior. -/
theorem eval_of_eliminates {I : Interp O T ℝ} {M : Machine ℝ} (hS : IsScalar M I)
    (hz : M.lit 0 = 0) (ho : M.lit 1 = 1) (elim : Eliminates M I)
    {τ : Tape ℝ} {m n : ℕ} {s : Mem ℝ} {a q r : ℕ × ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (live : s.Live [a, q, r]) (input : HoldsMatrix a A s.store)
    (room : s.Room [q, r] [2 * (m * m), 2 * (n * m)]) :
    let out := fold M ⟨1, A⟩
    eval I τ program (Env.frame [m, n] [a, q, r]) s =
      some ((s.updBlock q (matrixWords out.q)).updBlock r (matrixWords out.r)) := by
  simp only [Mem.room_cons, Mem.room_nil, and_true] at room
  apply eval_of_sweep hS hz ho sweepBody rfl live input room.1
    (by simpa [Nat.mul_comm] using room.2)
  intro v _ sz readA readQ
  apply sweep_writes_of elim (⟨1, A⟩ : Factors m n) _ readA readQ
  · simpa [scratchSizes] using (sz 1).ge
  · simpa [scratchSizes] using (sz 2).ge
  · simpa [scratchSizes] using (sz 3).ge
  · simp only [Mem.live_cons, Mem.live_nil, and_true] at live
    exact live.2.1

end NLAlib.GivensQR
