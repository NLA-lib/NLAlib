/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.LowRank.FewPasses
public import NLAlib.LowRank.Gaussian.OracleResults

/-!
# Two batches as a pass-structured query algorithm

On Hermitian inputs, either direction uses the same oracle. Serialize the first
block and then the second. Every column in the second block sees only the first
block of answers. A fixed permutation accommodates the hard instance's indices.

## Main results

* `NLAlib.QueryAlgorithm.batches_pass` proves the pass constraint.
* `NLAlib.QueryAlgorithm.batches_run` identifies the returned factors.
-/

@[expose] public section

namespace NLAlib.QueryAlgorithm

open MeasureTheory
open scoped Matrix

variable {D S : Type} {n l p k : ℕ}


/-- Decode a consecutive interval of answers, padding unavailable indices by zero. -/
def answers (e : D ≃ Fin n) {i : ℕ} (a b : ℕ) (h : Fin i → D → ℝ) : Matrix (Fin n) (Fin b) ℝ :=
  Matrix.of fun r j => if hj : a + j.val < i then h ⟨a + j.val, hj⟩ (e.symm r) else 0

/-- Submit the columns of X, then those of P evaluated on the first answers.
The final function can process both blocks locally. -/
def batches (e : D ≃ Fin n) (X : Matrix (Fin n) (Fin l) ℝ)
    (P : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (F : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ →
      Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ) :
    QueryAlgorithm (D → ℝ) (D → ℝ) (l + p) (Matrix D (Fin k) ℝ × Matrix (Fin k) D ℝ) where
  query i h r := if hi : i < l then X (e r) ⟨i, hi⟩ else
    if hj : i - l < p then P (answers e 0 l h) (e r) ⟨i - l, hj⟩ else 0
  output h :=
    let y := F (answers e 0 l h) (answers e l p h)
    (y.1.submatrix e id, y.2.submatrix id e)

variable (e : D ≃ Fin n) (X : Matrix (Fin n) (Fin l) ℝ)
    (P : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (F : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ →
      Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ)

/-- Within each batch the query vectors are fixed before observing its answers. -/
theorem batches_pass :
    (batches e X P F).IsPassStructured (fun i => if i < l then 0 else 1) := by
  constructor
  · intro i j hij
    dsimp
    split_ifs <;> omega
  intro i hi h h' he
  funext r
  by_cases hil : i < l
  · simp [batches, hil]
  have ha : answers e 0 l h = answers e 0 l h' := by
    ext a b
    simp only [answers, Matrix.of_apply, zero_add]
    have hb : b.val < i := by omega
    rw [dif_pos hb, dif_pos hb, he ⟨b.val, hb⟩ (by simp [b.isLt, hil])]
  simp [batches, hil, ha]

/-- Joint forward and adjoint requests need no previous responses. -/
theorem batches_nonadaptive (Z : Matrix (Fin n) (Fin p) ℝ) :
    (batches e X (fun _ => Z) F).IsNonAdaptive := by
  intro i _ h h'
  rfl

variable [Fintype D]

private theorem product (A : Matrix D D ℝ) (B : Matrix (Fin n) (Fin l) ℝ) (j : Fin l) (r : Fin n) :
    (A *ᵥ fun u => B (e u) j) (e.symm r) =
      (A.submatrix e.symm e.symm * B) r j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

/-- The simulated transcript reconstructs exactly the two matrix products. -/
theorem batches_run (A : Matrix D D ℝ) :
    (batches e X P F).run A.mulVec =
      let B := A.submatrix e.symm e.symm
      let y := F (B * X) (B * P (B * X))
      (y.1.submatrix e id, y.2.submatrix id e) := by
  let alg := batches e X P F
  have ha (i : ℕ) (hi : l ≤ i) :
      answers e 0 l (alg.history A.mulVec i) = A.submatrix e.symm e.symm * X := by
    ext r j
    have hj : j.val < i := by omega
    simp only [answers, Matrix.of_apply, zero_add, dif_pos hj, history_apply, queryAt]
    simpa [alg, batches, j.isLt] using product e A X j r
  have hb : answers e l p (alg.history A.mulVec (l + p)) =
      A.submatrix e.symm e.symm * P (A.submatrix e.symm e.symm * X) := by
    ext r j
    have hj : l + j.val < l + p := by omega
    simp only [answers, Matrix.of_apply, dif_pos hj, history_apply, queryAt]
    have hh := ha (l + j.val) (by omega)
    have eq : alg.query (l + j.val) (alg.history A.mulVec (l + j.val)) =
        fun r => P (A.submatrix e.symm e.symm * X) (e r) j := by
      change (batches e X P F).query _ (alg.history A.mulVec (l + j.val)) = _
      simp only [batches, dif_neg (Nat.not_lt.mpr (Nat.le_add_right l j.val)), hh]
      simp [j.isLt]
    rw [eq]
    exact product e A _ j r
  change (alg.output (alg.history A.mulVec (l + p))) = _
  dsimp only [alg, batches] at ha hb ⊢
  rw [ha _ (by omega), hb]

omit [Fintype D] in
private theorem measurable_answers (i a b : ℕ) :
    Measurable (answers e (i := i) a b) := by
  refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun j => ?_
  simp only [answers, Matrix.of_apply]
  by_cases hj : a + j.val < i
  · simp only [dif_pos hj]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  simp only [dif_neg hj]
  exact measurable_const

omit [Fintype D] in
/-- Joint measurability is inherited from probe generation and local processing. -/
theorem batches_measurable [MeasurableSpace S]
    {U : S → Matrix (Fin n) (Fin l) ℝ}
    {V : S → Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ}
    {G : S → Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ →
      Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ}
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hg : Measurable fun t : S × Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin p) ℝ =>
      G t.1 t.2.1 t.2.2) :
    IsMeasurableFamily (fun s => batches e (U s) (V s) (G s)) := by
  constructor
  · intro i hi
    refine measurable_pi_iff.2 fun r => ?_
    by_cases hj : i < l
    · simp only [batches, dif_pos hj]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hu.comp measurable_fst))
    have hk : i - l < p := by omega
    simp only [batches, dif_neg hj, dif_pos hk]
    have hm := hv.comp (measurable_fst.prodMk ((measurable_answers e i 0 l).comp measurable_snd))
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hm)
  have hm := hg.comp (measurable_fst.prodMk
    (((measurable_answers e (l + p) 0 l).comp measurable_snd).prodMk
      ((measurable_answers e (l + p) l p).comp measurable_snd)))
  apply Measurable.prodMk
  · refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun j => ?_
    exact (measurable_pi_apply j).comp ((measurable_pi_apply (e r)).comp hm.fst)
  refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun j => ?_
  exact (measurable_pi_apply (e j)).comp ((measurable_pi_apply r).comp hm.snd)

private theorem permute_error (A : Matrix D D ℝ) (Y : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin k) (Fin n) ℝ) :
    frobNorm (A - Y.submatrix e id * Z.submatrix id e) ^ 2 =
      frobNorm (A.submatrix e.symm e.symm - Y * Z) ^ 2 := by
  rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp [Matrix.mul_apply]

private theorem permute_tail (A : Matrix D D ℝ) (k : ℕ) :
    frobNorm (A.submatrix e.symm e.symm -
      truncatedSVD (A.submatrix e.symm e.symm) k) ^ 2 ≤ frobNorm (A - truncatedSVD A k) ^ 2 := by
  have hr : ((truncatedSVD A k).reindex e e).rank ≤ k := by
    rw [Matrix.rank_reindex]
    exact rank_truncatedSVD_le _ _
  refine (pow_le_pow_left₀ (frobNorm_nonneg _)
    (frobNorm_sub_truncatedSVD_le_of_rank_le (A.submatrix e.symm e.symm) hr) 2).trans_eq ?_
  rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
  refine Fintype.sum_equiv e.symm _ _ fun i => Fintype.sum_equiv e.symm _ _ fun j => ?_
  rfl

/-- Two adaptive batches on a Hermitian matrix require more than $k/(6400ε)$
columns in the hard dimension if their rank-k product achieves squared relative
Frobenius error $1+ε$ with probability at least one half for every input. -/
theorem natCast_div_lt_of_batches [MeasurableSpace S] {m : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 6500) (hεk : ε ≤ k / 14000)
    (hm : m = ⌊(k : ℝ) / (8 * ε)⌋₊) (hn : n = k + 3 * m)
    {U : S → Matrix (Fin n) (Fin l) ℝ}
    {V : S → Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ}
    {G : S → Matrix (Fin n) (Fin l) ℝ → Matrix (Fin n) (Fin p) ℝ →
      Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ}
    (hu : Measurable U) (hv : Measurable (Function.uncurry V))
    (hg : Measurable fun t : S × Matrix (Fin n) (Fin l) ℝ × Matrix (Fin n) (Fin p) ℝ =>
      G t.1 t.2.1 t.2.2) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
      1 / 2 ≤ ρ.real {s | let Y := A * U s
                         let Z := G s Y (A * V s Y)
                         frobNorm (A - Z.1 * Z.2) ^ 2 ≤
                           (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2}) :
    (k : ℝ) / (6400 * ε) < ((l + p : ℕ) : ℝ) := by
  let E : (Fin k ⊕ (Fin 3 × Fin m)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [hn])
  refine natCast_div_lt_of_forall_le_measureReal_frobNorm_sub_mul_sq_le hε hε₁ hεk hm
    (batches_measurable E (V := V) (G := G) hu hv hg)
    (fun s => batches_pass E (U s) (V s) (G s)) (fun _ i _ => by split <;> decide) ρ ?_
  intro A ha
  refine (hs _ (ha.submatrix E.symm)).trans (measureReal_mono ?_)
  intro s h
  simp only [Set.mem_ofPred_eq, batches_run, permute_error] at *
  exact h.trans (mul_le_mul_of_nonneg_left (permute_tail E A k) (by positivity))

end NLAlib.QueryAlgorithm
