/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Catalog.OperatorPair
public import NLAlib.Ops.RoutineSyntax
public import NLAlib.Ops.Static

/-!
# Oracle routines for generalized Nyström and randomized SVD

The routines take fixed test matrices in column-major buffers and compute the two
sketch blocks. Sampling and pseudoinverse reconstruction are outside the routines.

## Main results

* `NLAlib.LowRank.eval_generalizedNystromRoutine_blocks` gives both independent products.
* `NLAlib.LowRank.eval_rsvdRoutine_blocks` gives the forward and dependent adjoint products.
-/

@[expose] public section

namespace NLAlib.LowRank

open Ops
open scoped Matrix

/-- Generalized Nyström oracle phase. The caller supplies both test matrices in column order. -/
def generalizedNystromRoutine : Routine OperatorPairOp Empty :=
  routine% [m, n, l, p] (X : l * n, P : p * m) → (Y : l * m, Z : p * n) {
    for j < l { call OperatorPairOp.matvec [m, n] (X[j * n]) → (Y[j * m]) };
    for j < p { call OperatorPairOp.rmatvec [n, m] (P[j * m]) → (Z[j * n]) }
  }

/-- Randomized SVD oracle phase. The adjoint loop reads the forward loop's output. -/
def rsvdRoutine : Routine OperatorPairOp Empty :=
  routine% [m, n, l] (X : l * n) → (Y : l * m, Z : l * n) {
    for j < l { call OperatorPairOp.matvec [m, n] (X[j * n]) → (Y[j * m]) };
    for j < l { call OperatorPairOp.rmatvec [n, m] (Y[j * m]) → (Z[j * n]) }
  }

variable {m n l p : ℕ} {I : Interp OperatorPairOp Empty ℝ} {o : OperatorPairOp}
  {A : Matrix (Fin m) (Fin n) ℝ} (τ : Tape ℝ)

/-- The first columns of a column-major buffer agree with a matrix. -/
def HasColumns (s : Mem ℝ) (b : ℕ) (X : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) : Prop :=
  ∀ j : Fin l, j.val < k → ∀ r : Fin n,
    s.store.get b (j.val * n + r.val) = some (X r j)

/-- An exact product reads one column and writes a possibly different column. -/
theorem call_column
    (h : I.Satisfies .total o ((matvecRel id A).spec (MatvecOperands m n)))
    {s : Mem ℝ} {x y i j : ℕ} (hx : x < s.store.length) (hy : y < s.store.length)
    (hne : x ≠ y) (hr : j * m + m ≤ s.store.len y) (v : Fin n → ℝ)
    (hv : ∀ r : Fin n, s.store.get x (i * n + r.val) = some (v r)) :
    I.callS o [m, n] [(x, i * n)] [(y, j * m)] τ s =
      some (s.updBlock (y, j * m) (List.ofFn (A *ᵥ v))) := by
  have hb : s.store.readBlock x (i * n) n = some (List.ofFn v) := by
    refine Store.readBlock_eq_some_iff.mpr ⟨List.length_ofFn, fun j hj => ?_⟩
    simpa [hj] using hv ⟨j, hj⟩
  have hin : s.readBlocks [(x, i * n)] [n] = some [List.ofFn v] := by
    simp [Mem.readBlocks, hb]
  obtain ⟨t, ht, xs, hs, _, ys, hlen, he, rfl⟩ :=
    h.callS [m, n] [(x, i * n)] [(y, j * m)] τ s
      ⟨rfl, ⟨rfl, by simp [hne]⟩, fun _ =>
        ⟨by simp [Mem.Live, hx, hy], ⟨_, hin, trivial⟩, hr, trivial⟩⟩
  change s.readBlocks _ [n] = some xs at hs
  rw [hin] at hs
  cases hs
  change ys.map List.length = [m] at hlen
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp
    (show ys.length = 1 by simpa using congrArg List.length hlen)
  change decv id m w = A *ᵥ decv id n (List.ofFn v) at he
  rw [decv_ofFn] at he
  rw [← he, ofFn_decv (by simpa using hlen)]
  exact ht

private def batch (I : Interp OperatorPairOp Empty ℝ) (o : OperatorPairOp)
    (m n x y : ℕ) (i : ℕ) :=
  I.callS o [m, n] [(x, i * n)] [(y, i * m)] τ

private theorem eval_batch
    (h : I.Satisfies .total o ((matvecRel id A).spec (MatvecOperands m n)))
    {s : Mem ℝ} {x y : ℕ} (hx : x < s.store.length) (hy : y < s.store.length)
    (hne : x ≠ y) (hr : l * m ≤ s.store.len y) {X : Matrix (Fin n) (Fin l) ℝ}
    (hv : HasColumns s x X l) (k : ℕ) (hk : k ≤ l) :
    ∃ t, iter (batch τ I o m n x y) k s = some t ∧
      t.store.length = s.store.length ∧ (∀ b, t.store.len b = s.store.len b) ∧
      (∀ b, b ≠ y → ∀ i, t.store.get b i = s.store.get b i) ∧ HasColumns t y (A * X) k := by
  induction k with
  | zero => exact ⟨s, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ h => (by omega)⟩
  | succ k ih =>
    obtain ⟨t, ht, htlen, hlen, hsame, hcols⟩ := ih (by omega)
    let v := fun r => X r ⟨k, hk⟩
    have room : k * m + m ≤ t.store.len y := by
      rw [hlen, ← Nat.succ_mul]
      exact le_trans (Nat.mul_le_mul_right m hk) hr
    have hc := call_column (i := k) (j := k) τ h (show x < t.store.length by omega)
      (show y < t.store.length by omega) hne room v
      (fun r => (hsame _ hne _).trans (hv ⟨k, hk⟩ hk r))
    rw [iter, ht, Option.bind_some]
    refine ⟨_, hc, ?_, ?_, ?_, ?_⟩
    · simp [Mem.updBlock, htlen]
    · simp [Mem.updBlock, hlen]
    · intro b hb i
      exact (Store.get_updBlock_of_buf_ne hb _ _ _).trans (hsame _ hb i)
    intro j hj r
    by_cases he : j.val = k
    · have hjk : j = ⟨k, hk⟩ := Fin.ext he
      subst j
      change (t.store.updBlock y (k * m) (List.ofFn (A *ᵥ v))).get y (k * m + r.val) = _
      rw [Store.get_updBlock (by simpa using room) (by simp)]
      simp only [List.getElem?_ofFn, r.isLt, dite_true]
      rfl
    have hlt : j.val < k := by omega
    have hn := Nat.mul_le_mul_right m (show j.val + 1 ≤ k from hlt)
    rw [Nat.succ_mul] at hn
    exact (Store.get_updBlock_of_lt (by omega : j.val * m + r.val < k * m) _).trans
      (hcols j hlt r)

/-- Static calls for the generalized Nyström sketch. -/
theorem generalizedNystromRoutine_calls (m n l p : ℕ) :
    stmtCost generalizedNystromRoutine.body [m, n, l, p, 0, 0, 0, 0] =
      l • Count.one .matvec [m, n] + p • Count.one .rmatvec [n, m] := by
  simp [generalizedNystromRoutine, stmtCost, useCost, IExp.evalList, IExp.eval, Finset.sum_const]

/-- Static calls for the randomized SVD sketch. -/
theorem rsvdRoutine_calls (m n l : ℕ) :
    stmtCost rsvdRoutine.body [m, n, l, 0, 0, 0] =
      l • Count.one .matvec [m, n] + l • Count.one .rmatvec [n, m] := by
  simp [rsvdRoutine, stmtCost, useCost, IExp.evalList, IExp.eval, Finset.sum_const]

variable {s : Mem ℝ} {Ω : Matrix (Fin n) (Fin l) ℝ} {Ψ : Matrix (Fin m) (Fin p) ℝ}

/-- For independent input buffers, both output buffers contain the corresponding blocks
of the generalized Nyström sketch. All buffers start at offset zero. -/
theorem eval_generalizedNystromRoutine_blocks (h : IsExactMatvecPair id A I)
    (hs : 4 ≤ s.store.length) (hx : HasColumns s 0 Ω l) (hp : HasColumns s 1 Ψ p)
    (hy : l * m ≤ s.store.len 2) (hz : p * n ≤ s.store.len 3) :
    ∃ t, eval I τ generalizedNystromRoutine.body ⟨[m, n, l, p, 0, 0, 0, 0], [0, 1, 2, 3]⟩ s =
        some t ∧ HasColumns t 2 (A * Ω) l ∧
      HasColumns t 3 (Aᴴ * Ψ) p := by
  obtain ⟨u, hu, huLen, hlen, hsame, hY⟩ :=
    eval_batch τ h.1 (by omega) (by omega) (by omega) hy hx l le_rfl
  have hp' : HasColumns u 1 Ψ p :=
    fun j hj r => (hsame 1 (by omega) _).trans (hp j hj r)
  obtain ⟨t, ht, _, _, hkeep, hZ⟩ :=
    eval_batch (y := 3) τ h.2 (by omega) (by omega) (by omega) (by rwa [hlen 3]) hp' p le_rfl
  refine ⟨t, ?_, ?_, ?_⟩
  · simp only [generalizedNystromRoutine, Port.read, List.getD_eq_getElem?_getD, Port.write,
      eval, IExp.eval, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
      Nat.reduceLT, getElem?_pos, List.getElem_cons_succ, List.getElem_cons_zero,
      IExp.evalList, Env.pushIdx, List.cons_append, List.nil_append, Nat.ofNat_pos,
      Nat.one_lt_ofNat, Operand.evalList, Operand.eval, Nat.lt_add_one, Option.bind_some]
    exact Option.bind_eq_some_iff.mpr ⟨u, hu, ht⟩
  · exact fun j hj r => (hkeep 2 (by omega) _).trans (hY j hj r)
  · exact hZ

/-- With separate buffers at offset zero, the adjoint loop reads the forward answers and
the two outputs contain the randomized SVD sketch blocks. -/
theorem eval_rsvdRoutine_blocks (h : IsExactMatvecPair id A I)
    (hs : 3 ≤ s.store.length) (hx : HasColumns s 0 Ω l)
    (hy : l * m ≤ s.store.len 1) (hz : l * n ≤ s.store.len 2) :
    ∃ t, eval I τ rsvdRoutine.body ⟨[m, n, l, 0, 0, 0], [0, 1, 2]⟩ s =
        some t ∧ HasColumns t 1 (A * Ω) l ∧
      HasColumns t 2 (Aᴴ * (A * Ω)) l := by
  obtain ⟨u, hu, huLen, hlen, _, hY⟩ :=
    eval_batch τ h.1 (by omega) (by omega) (by omega) hy hx l le_rfl
  obtain ⟨t, ht, _, _, hkeep, hZ⟩ :=
    eval_batch (y := 2) τ h.2 (by omega) (by omega) (by omega) (by rwa [hlen 2]) hY l le_rfl
  refine ⟨t, ?_, ?_, ?_⟩
  · simp only [rsvdRoutine, Port.read, List.getD_eq_getElem?_getD, Port.write,
      eval, IExp.eval, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
      Nat.reduceLT, getElem?_pos, List.getElem_cons_succ, List.getElem_cons_zero,
      IExp.evalList, Env.pushIdx, List.cons_append, List.nil_append, Nat.ofNat_pos,
      Nat.one_lt_ofNat, Operand.evalList, Operand.eval, Nat.lt_add_one, Option.bind_some]
    exact Option.bind_eq_some_iff.mpr ⟨u, hu, ht⟩
  · exact fun j hj r => (hkeep 1 (by omega) _).trans (hY j hj r)
  · exact hZ

end NLAlib.LowRank
