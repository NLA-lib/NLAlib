/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.SingletonOracle

/-!
# Columnwise error contracts for matrix oracles

Each submitted column has the ordinary vector error allowance. A joint call
uses separate forward and adjoint allowances and reads both blocks on entry.
No independence or shared perturbation across columns is required.

## Main results

* `NLAlib.Ops.IsBatchedOracle.error` discharges every nonnegative allowance.
* `NLAlib.Ops.BatchedOperatorOp.columns_one` recovers the vector relation.
-/

@[expose] public section

namespace NLAlib.Ops

open scoped Matrix

variable {m n : ℕ} {Op Tst K : Type}

namespace BatchedOperatorOp

local notation "codec" => EntryCodec.scalar ℝ

/-- Apply the ordinary normwise vector relation to each matching column. -/
def columns (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) {l : ℕ}
    (X : Matrix (Fin n) (Fin l) ℝ) (Y : Matrix (Fin m) (Fin l) ℝ) : Prop :=
  ∀ j, (matvecErrorRel id A δ).rel [m, n] [List.ofFn (X.col j)] [] [List.ofFn (Y.col j)]

/-- A width-one block has exactly the single-vector error predicate. -/
theorem columns_one (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (X : Matrix (Fin n) (Fin 1) ℝ) (Y : Matrix (Fin m) (Fin 1) ℝ) :
    columns A δ X Y ↔
      (matvecErrorRel id A δ).rel [m, n] [List.ofFn (X.col 0)] [] [List.ofFn (Y.col 0)] := by
  refine ⟨fun h => h 0, fun h j => ?_⟩
  rwa [Subsingleton.elim j 0]

/-- Increasing the allowance preserves all the column bounds. -/
theorem columns_mono {A : Matrix (Fin m) (Fin n) ℝ} {δ ε : ℝ} {l : ℕ}
    {X : Matrix (Fin n) (Fin l) ℝ} {Y : Matrix (Fin m) (Fin l) ℝ}
    (h : columns A δ X Y) (hle : δ ≤ ε) : columns A ε X Y := by
  intro j
  specialize h j
  simp only [matvecErrorRel, decv_ofFn] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private theorem exact_columns (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    {l : ℕ} (X : Matrix (Fin n) (Fin l) ℝ) : columns A δ X (A * X) := by
  intro j
  have he : (A * X).col j = A *ᵥ X.col j := rfl
  simp only [matvecErrorRel, decv_ofFn, he, sub_self, WithLp.toLp_zero, norm_zero]
  exact mul_nonneg hd (norm_nonneg _)

/-- The dimensions, windows and input domain are those of the exact block call.
The output words need only meet the vector error contract after decoding. -/
noncomputable def errorRel (dec : K → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (δ ε : ℝ) (o : BatchedOperatorOp) : BlockRel K where
  stream := (o.kernel A).stream
  win := (o.kernel A).win
  nd := (o.kernel A).nd
  inLens := (o.kernel A).inLens
  outLens := (o.kernel A).outLens
  dom d xs w := (o.kernel A).rel.dom d (xs.map (List.map dec)) (w.map dec)
  rel d xs _ ys := match o, d, xs, ys with
    | .forward, [l], [x], [y] =>
      columns A δ ((codec).matrix n l (x.map dec)) ((codec).matrix m l (y.map dec))
    | .adjoint, [p], [x], [y] =>
      columns Aᴴ ε ((codec).matrix m p (x.map dec)) ((codec).matrix n p (y.map dec))
    | .both, [l, p], [x, y], [u, v] =>
      columns A δ ((codec).matrix n l (x.map dec)) ((codec).matrix m l (u.map dec)) ∧
      columns Aᴴ ε ((codec).matrix m p (y.map dec)) ((codec).matrix n p (v.map dec))
    | _, _, _, _ => False

private theorem error_of_exact {A : Matrix (Fin m) (Fin n) ℝ} {δ ε : ℝ}
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (o : BatchedOperatorOp) (d : List ℕ)
    (xs ys : List (List ℝ)) (w : List ℝ) (h : (o.kernel A).fn d w xs = some ys) :
    (o.errorRel id A δ ε).rel d xs w ys := by
  cases o <;> simp only [kernel] at h <;> split at h <;> simp at h
  all_goals subst ys
  all_goals simp [errorRel, exact_columns _ hd, exact_columns _ he]

end BatchedOperatorOp

variable [Has BatchedOperatorOp Op]

/-- Every operation uses the same hidden matrix with separate direction budgets. -/
def IsBatchedMatvec (dec : K → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (δ ε : ℝ)
    (I : Interp Op Tst K) : Prop :=
  ∀ o : BatchedOperatorOp, I.Satisfies .total (Has.inj o) ((o.errorRel dec A δ ε).spec AnyOperands)

/-- Exact implementations satisfy all nonnegative forward and adjoint allowances. -/
theorem IsBatchedOracle.error {I : Interp Op Tst ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : IsBatchedOracle I A) {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    IsBatchedMatvec id A δ ε I := by
  intro o
  refine (h.exact_call o).mono ?_ ?_
  · intro d ins outs w s hp
    simpa [Contract.on, BlockRel.spec, BatchedOperatorOp.errorRel] using hp
  rintro d ins outs w s t _ ⟨xs, hr, hz, ys, hl, hy, rfl⟩
  exact ⟨xs, hr, hz, ys, hl, BatchedOperatorOp.error_of_exact hd he o _ _ _ _ hy, rfl⟩

/-- Forward and adjoint allowances can be relaxed independently. -/
theorem IsBatchedMatvec.mono {I : Interp Op Tst K} {A : Matrix (Fin m) (Fin n) ℝ}
    {dec : K → ℝ} {δ ε δ' ε' : ℝ} (h : IsBatchedMatvec dec A δ ε I)
    (hd : δ ≤ δ') (he : ε ≤ ε') : IsBatchedMatvec dec A δ' ε' I := by
  intro o
  refine (h o).mono (fun _ _ _ _ _ hp => hp) ?_
  rintro d ins outs w s t _ ⟨xs, hr, hz, ys, hl, hy, rfl⟩
  refine ⟨xs, hr, hz, ys, hl, ?_, rfl⟩
  simp only [BatchedOperatorOp.errorRel] at hy ⊢
  split at hy
  · exact BatchedOperatorOp.columns_mono hy hd
  · exact BatchedOperatorOp.columns_mono hy he
  · exact ⟨BatchedOperatorOp.columns_mono hy.1 hd, BatchedOperatorOp.columns_mono hy.2 he⟩
  · contradiction

end NLAlib.Ops
