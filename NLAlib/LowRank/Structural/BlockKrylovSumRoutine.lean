/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.BlockKrylovSum
public import NLAlib.LowRank.Structural.SketchedLowRankRoutine

/-!
# Matvecs for the two block Krylov spaces of Bakshi, Clarkson and Woodruff

The routine implements the oracle phase of the sum variant of
[BakshiClarksonWoodruff2022, Algorithm 3.2]. Each run appends a block to its starting
buffer by applying the adjoint to the last forward block. The two runs may have
different widths and depths. Only their initial columns need prescribed values.

## Main results

* `NLAlib.LowRank.rbkiSumRoutine_calls` counts the forward and adjoint products.
* `NLAlib.LowRank.eval_rbkiSumRoutine` identifies the contents of all four buffers.
-/

@[expose] public section

namespace NLAlib.LowRank

open Ops
open scoped Matrix

/-- Two runs with widths `l`, `p` and block counts `q`, `r`. The first block of each
updated buffer holds the starting matrix. The remaining columns store Gram powers. -/
def rbkiSumRoutine : Routine OperatorPairOp Empty :=
  routine% [m, n, l, p, q, r] (X : (q * l + l) * n, Z : (r * p + p) * n) →
      (X, Z, Y : q * l * m, W : r * p * m) {
    for j < q * l {
      call OperatorPairOp.matvec [m, n] (X[j * n]) → (Y[j * m]);
      call OperatorPairOp.rmatvec [n, m] (Y[j * m]) → (X[(j + l) * n])
    };
    for j < r * p {
      call OperatorPairOp.matvec [m, n] (Z[j * n]) → (W[j * m]);
      call OperatorPairOp.rmatvec [n, m] (W[j * m]) → (Z[(j + p) * n])
    }
  }

/-- Each Krylov column costs one forward and one adjoint product. -/
theorem rbkiSumRoutine_calls (m n l p q r : ℕ) :
    stmtCost rbkiSumRoutine.body [m, n, l, p, q, r, 0, 0, 0, 0, 0, 0] =
      (q * l + r * p) • (Count.one .matvec [m, n] + Count.one .rmatvec [n, m]) := by
  simp [rbkiSumRoutine, stmtCost, useCost, IExp.evalList, IExp.eval, Finset.sum_const,
    add_smul]
  ac_rfl

variable {m n l p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)

/-- Column `i` of the block Krylov matrix, numbered by block then starting column. -/
noncomputable def krylovColumn (i : ℕ) : Fin n → ℝ :=
  if h : 0 < l then ((Aᴴ * A) ^ (i / l) * X).col ⟨i % l, Nat.mod_lt _ h⟩ else 0

/-- The first block is the supplied starting matrix. -/
theorem krylovColumn_lt {i : ℕ} (hi : i < l) :
    krylovColumn A X i = X.col ⟨i, hi⟩ := by
  simp [krylovColumn, show 0 < l by omega, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

/-- A forward product followed by an adjoint product advances one block. -/
theorem krylovColumn_add (i : ℕ) :
    krylovColumn A X (i + l) = Aᴴ *ᵥ A *ᵥ krylovColumn A X i := by
  by_cases hl : 0 < l
  · simp only [krylovColumn, dif_pos hl, Nat.add_div_right _ hl, Nat.add_mod_right,
      pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc Aᴴ]
    rfl
  · simp [krylovColumn, hl]

/-- A prefix of a column-major buffer, with columns numbered from zero. -/
def StoresPrefix (s : Mem ℝ) (x : ℕ) (V : ℕ → Fin n → ℝ) (a : ℕ) : Prop :=
  ∀ i < a, ∀ j : Fin n, s.store.get x (i * n + j.val) = some (V i j)

private theorem append_column {s : Mem ℝ} {x i : ℕ} {V : ℕ → Fin n → ℝ}
    (hv : StoresPrefix s x V i) (hr : i * n + n ≤ s.store.len x) :
    StoresPrefix (s.updBlock (x, i * n) (List.ofFn (V i))) x V (i + 1) := by
  intro j hj r
  by_cases h : j = i
  · subst j
    change (s.store.updBlock x (i * n) (List.ofFn (V i))).get x (i * n + r.val) = _
    rw [Store.get_updBlock (by simpa using hr) (by simp)]
    simp
  have hn := Nat.mul_le_mul_right n (show j + 1 ≤ i by omega)
  rw [Nat.succ_mul] at hn
  exact (Store.get_updBlock_of_lt (by omega : j * n + r.val < i * n) _).trans
    (hv j (by omega) r)

private theorem keep_prefix {s : Mem ℝ} {x i : ℕ} {V : ℕ → Fin n → ℝ}
    (hv : StoresPrefix s x V i) {y : ℕ} (hne : x ≠ y) (off : ℕ) (v : List ℝ) :
    StoresPrefix (s.updBlock (y, off) v) x V i :=
  fun j hj r => (Store.get_updBlock_of_buf_ne hne _ _ _).trans (hv j hj r)

variable {A X} {I : Interp OperatorPairOp Empty ℝ} (τ : Tape ℝ)

private def step (I : Interp OperatorPairOp Empty ℝ) (m n l x y i : ℕ) (s : Mem ℝ) :=
  (I.callS (Has.inj OperatorPairOp.matvec) [m, n] [(x, i * n)] [(y, i * m)] τ s).bind
    (I.callS (Has.inj OperatorPairOp.rmatvec) [n, m] [(y, i * m)] [(x, (i + l) * n)] τ)

private theorem eval_run (h : IsExactMatvecPair id A I)
    {x y : ℕ} {s : Mem ℝ} (hx : x < s.store.length) (hy : y < s.store.length)
    (hne : x ≠ y) (hv : HasColumns s x X l) {q : ℕ}
    (hr : (q * l + l) * n ≤ s.store.len x) (hs : q * l * m ≤ s.store.len y)
    (k : ℕ) (hk : k ≤ q * l) :
    ∃ t, iter (step τ I m n l x y) k s = some t ∧
      t.store.length = s.store.length ∧ (∀ b, t.store.len b = s.store.len b) ∧
      (∀ b, b ≠ x → b ≠ y → ∀ i, t.store.get b i = s.store.get b i) ∧
      StoresPrefix t x (krylovColumn A X) (k + l) ∧
      StoresPrefix t y (fun i => A *ᵥ krylovColumn A X i) k := by
  induction k with
  | zero =>
    refine ⟨s, rfl, rfl, fun _ => rfl, fun _ _ _ _ => rfl, ?_, fun _ h => by omega⟩
    rw [zero_add]
    intro i hi j
    rw [krylovColumn_lt _ _ hi]
    exact hv ⟨i, hi⟩ hi j
  | succ k ih =>
    obtain ⟨t, ht, htlen, hlen, hsame, hvx, hvy⟩ := ih (by omega)
    have hl : 0 < l := Nat.pos_of_ne_zero fun hz => by simp [hz] at hk
    have ry : k * m + m ≤ t.store.len y := by
      rw [hlen, ← Nat.succ_mul]
      exact (Nat.mul_le_mul_right m hk).trans hs
    have rx : (k + l) * n + n ≤ t.store.len x := by
      rw [hlen, ← Nat.succ_mul]
      exact (Nat.mul_le_mul_right n (by omega : k + l + 1 ≤ q * l + l)).trans hr
    let Y := fun i => A *ᵥ krylovColumn A X i
    let u := t.updBlock (y, k * m) (List.ofFn (Y k))
    have hu : StoresPrefix u y Y (k + 1) := append_column hvy ry
    have hf := call_column (i := k) τ h.1 (show x < t.store.length by omega)
      (show y < t.store.length by omega) hne ry _ (hvx k (by omega))
    have huLen : u.store.length = t.store.length := by simp [u, Mem.updBlock]
    have ru : (k + l) * n + n ≤ u.store.len x := by simpa [u, Mem.updBlock] using rx
    have hb := call_column (i := k) τ h.2 (show y < u.store.length by omega)
      (show x < u.store.length by omega) hne.symm ru _ (hu k (by omega))
    refine ⟨u.updBlock (x, (k + l) * n) (List.ofFn (krylovColumn A X (k + l))),
      ?_, ?_, ?_, ?_, ?_, keep_prefix hu hne.symm _ _⟩
    · rw [iter, ht, Option.bind_some, step, hf, Option.bind_some, krylovColumn_add]
      exact hb
    · simp [u, Mem.updBlock, htlen]
    · simp [u, Mem.updBlock, hlen]
    · intro b bx by' i
      exact (Store.get_updBlock_of_buf_ne bx _ _ _).trans
        ((Store.get_updBlock_of_buf_ne by' _ _ _).trans (hsame _ bx by' i))
    · rw [Nat.succ_add]
      exact append_column (keep_prefix hvx hne _ _) ru

/-- The two buffers of a run contain the input and forward columns. Each adjoint
answer appears one block after its corresponding input. -/
def StoresKrylov (s : Mem ℝ) (x y : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin l) ℝ) (q : ℕ) : Prop :=
  StoresPrefix s x (krylovColumn A X) (q * l + l) ∧
  StoresPrefix s y (fun i => A *ᵥ krylovColumn A X i) (q * l)

/-- Exact execution of both Krylov runs on four separate buffers. The starting
matrices occupy the first columns of buffers zero and one. -/
theorem eval_rbkiSumRoutine (h : IsExactMatvecPair id A I)
    {s : Mem ℝ} {Z : Matrix (Fin n) (Fin p) ℝ} {q r : ℕ}
    (hs : 4 ≤ s.store.length) (hx : HasColumns s 0 X l) (hz : HasColumns s 1 Z p)
    (h₀ : (q * l + l) * n ≤ s.store.len 0) (h₁ : (r * p + p) * n ≤ s.store.len 1)
    (h₂ : q * l * m ≤ s.store.len 2) (h₃ : r * p * m ≤ s.store.len 3) :
    ∃ t, eval I τ rbkiSumRoutine.body
      (Env.frame [m, n, l, p, q, r] (rbkiSumRoutine.env (slots 4))) s = some t ∧
      StoresKrylov t 0 2 A X q ∧ StoresKrylov t 1 3 A Z r := by
  obtain ⟨u, hu, hul, hlen, hsame, hX, hY⟩ :=
    eval_run τ h (by omega) (by omega) (by omega) hx h₀ h₂ _ le_rfl
  have hz' : HasColumns u 1 Z p :=
    fun j hj a => (hsame 1 (by omega) (by omega) _).trans (hz j hj a)
  obtain ⟨t, ht, _, _, hkeep, hZ, hW⟩ :=
    eval_run (q := r) (y := 3) τ h (by omega) (by omega) (by omega) hz'
      (by rwa [hlen]) (by rwa [hlen]) _ le_rfl
  refine ⟨t, ?_, ⟨fun i hi j => (hkeep 0 (by omega) (by omega) _).trans (hX i hi j),
    fun i hi j => (hkeep 2 (by omega) (by omega) _).trans (hY i hi j)⟩, hZ, hW⟩
  rw [show Env.frame [m, n, l, p, q, r] (rbkiSumRoutine.env (slots 4)) =
    ⟨[m, n, l, p, q, r, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 2, 3]⟩ from rfl]
  simp only [rbkiSumRoutine, Port.update, Port.write, eval, IExp.eval, List.length_cons,
    List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLT, getElem?_pos, List.getElem_cons_succ,
    List.getElem_cons_zero, IExp.evalList, Env.pushIdx, List.cons_append, List.nil_append,
    Nat.ofNat_pos, Operand.evalList, Operand.eval, Nat.lt_add_one, Option.bind_some,
    List.getD_eq_getElem?_getD]
  exact Option.bind_eq_some_iff.mpr ⟨u, hu, ht⟩

end NLAlib.LowRank
