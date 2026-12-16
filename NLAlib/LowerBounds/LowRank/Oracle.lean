/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowerBounds.LowRank.Batches
public import NLAlib.LowRank.Gaussian.OracleResults
public import NLAlib.LowRank.Structural.Truncation

/-!
# Necessary sketch widths for executed low-rank routines

A measurable two-pass competitor takes the best rank-k projection inside
the first sketch range. It dominates every rank-k output in that range,
even when a tie depends on internal choices of a spectral kernel.

## Main results

* `NLAlib.QueryAlgorithm.natCast_div_lt_of_sketch_range` bounds twice the first width.
-/

@[expose] public section

namespace NLAlib.QueryAlgorithm

open MeasureTheory Ops LowRank
open scoped Matrix

variable {S : Type} [MeasurableSpace S] {m n k l p : ℕ} {ε : ℝ}

private noncomputable def cut (hk : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin n) ℝ :=
  let f := Fin.castLE (show k ≤ min (Fintype.card (Fin n)) (Fintype.card (Fin n)) by simpa)
  (Matrix.of fun i j => svdU B i (f j) * singularValues B (f j),
    (svdV B).submatrix id f |>.conjTranspose)

private theorem cut_mul (hk : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    (cut hk B).1 * (cut hk B).2 = truncatedSVD B k := by
  ext i j
  let f := Fin.castLE (show k ≤ min (Fintype.card (Fin n)) (Fintype.card (Fin n)) by simpa)
  rw [truncatedSVD_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective f (Fin.castLE_injective _) _ _ ?_ ?_
  · intro a ha
    have hn : ¬a.val < k := fun h => ha ⟨⟨a.val, h⟩, rfl⟩
    simp [Matrix.mul_diagonal, hn]
  intro a
  simp [cut, Matrix.mul_diagonal, f]

private theorem measurable_cut (hk : k ≤ n) : Measurable (cut hk) := by
  apply Measurable.prodMk
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_svdU)).mul
      (measurable_singularValues _)
  let f := Fin.castLE (show k ≤ min (Fintype.card (Fin n)) (Fintype.card (Fin n)) by simpa)
  have hv : Measurable fun B : Matrix (Fin n) (Fin n) ℝ => (svdV B).submatrix id f := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact (measurable_pi_apply (f j)).comp ((measurable_pi_apply i).comp measurable_svdV)
  exact continuous_id.matrix_conjTranspose.measurable.comp hv

private theorem best (A : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin l) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hr : Y.rank ≤ k)
    (hy : LinearMap.range Y.mulVecLin ≤ LinearMap.range (A * X).mulVecLin) :
    frobNorm (A - truncatedSVD (rsvd A X) k) ^ 2 ≤ frobNorm (A - Y) ^ 2 := by
  have he := frobNorm_sub_mul_sq (rangeProjector (A * X)) A Y
  rw [(isStarProjection_rangeProjector _).rangeProjector_eq,
    rangeProjector_mul_eq_self_iff.mpr hy, ← sub_rsvd] at he
  rw [he, frobNorm_sub_truncatedSVD_rsvd_sq]
  exact add_le_add le_rfl (pow_le_pow_left₀ (frobNorm_nonneg _)
    (frobNorm_sub_truncatedSVD_le_of_rank_le _ hr) 2)

/-- Every rank-k approximation in the first sketch range requires
more than $k/(12800ε)$ starting columns under the uniform half-success hypothesis. -/
theorem natCast_div_lt_of_sketch_range
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 6500) (hεk : ε ≤ k / 14000)
    (hm : m = ⌊(k : ℝ) / (8 * ε)⌋₊) (hn : n = k + 3 * m)
    {X : S → Matrix (Fin n) (Fin l) ℝ} (hx : Measurable X)
    (Y : Matrix (Fin n) (Fin n) ℝ → S → Matrix (Fin n) (Fin n) ℝ)
    (hy : ∀ A, A.IsHermitian → ∀ s, (Y A s).rank ≤ k ∧
      LinearMap.range (Y A s).mulVecLin ≤ LinearMap.range (A * X s).mulVecLin)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
      1 / 2 ≤ ρ.real {s | frobNorm (A - Y A s) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2}) :
    (k : ℝ) / (6400 * ε) < ((l + l : ℕ) : ℝ) := by
  have hk : k ≤ n := by omega
  refine natCast_div_lt_of_batches hε hε₁ hεk hm hn
    (V := fun _ B => B) (G := fun _ B Z => cut hk (Oracle.reconstruction B B Z))
    hx measurable_snd ?_ ρ ?_
  · apply (measurable_cut hk).comp
    exact (measurable_snd.fst.matrix_mul (measurable_pinv.comp
      ((continuous_id.matrix_conjTranspose.measurable.comp measurable_snd.fst).matrix_mul
        measurable_snd.fst))).matrix_mul
      (continuous_id.matrix_conjTranspose.measurable.comp measurable_snd.snd)
  intro A ha
  refine (hs A ha).trans (measureReal_mono ?_)
  intro s h
  simp only [Set.mem_ofPred_eq, cut_mul]
  have he := Oracle.reconstruction_eq_rsvd A (X s)
  rw [ha.eq] at he
  rw [he]
  exact (best A (X s) _ (hy A ha s).1 (hy A ha s).2).trans h

end NLAlib.QueryAlgorithm

namespace NLAlib.LowRank.Gaussian

open MeasureTheory Ops Oracle

variable {S : Type} [MeasurableSpace S] {m n k l p z : ℕ} {ε : ℝ}
  {law : ℕ → Measure ℝ} {ξ : S → Tape ℝ} {ρ : Measure S}
  {I : Matrix (Fin n) (Fin n) ℝ → Interp Operation CmpTst ℝ} {s : Mem ℝ}

private theorem measurable_start (ht : IsTapeLaw law ρ ξ) (b n l : ℕ) :
    Measurable fun ω => block (ξ ω) b n l := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have he (τ : Tape ℝ) : block τ b n l i j = τ (b + (j * n + i)) Stream.gauss := by
    unfold block EntryCodec.matrix
    rw [EntryCodec.scalar_entry]
    exact vec_window _ _ _ (by rw [Nat.mul_comm n l]; exact Idx.add_lt_mul j.isLt i.isLt)
  simp only [he]
  exact ht.measurable _ _

/-- A necessary first-sketch width for the output read from `lateRSVDFactors`.
The bound permits arbitrary best cuts, including ties. -/
theorem natCast_div_lt_of_lateRSVDFactors [IsProbabilityMeasure ρ]
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 6500) (hεk : ε ≤ k / 14000)
    (hm : m = ⌊(k : ℝ) / (8 * ε)⌋₊) (hn : n = k + 3 * m)
    (ht : IsTapeLaw law ρ ξ)
    (ho : ∀ A, IsBatchedOracle ((I A).link includeCore) A)
    (hs : ∀ A, IsSample (I A)) (h : ∀ A, ExactLocal ((I A).link includeCore))
    (hz : z < s.store.length)
    (hc : n * capped n n l k + capped n n l k * n ≤ s.store.len z)
    (hsucc : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
      1 / 2 ≤ ρ.real {ω | frobNorm (A -
        result lateRSVDFactors (I A) s z n n (capped n n l k) [n, n, l, k] (ξ ω)) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2}) :
    (k : ℝ) / (6400 * ε) < ((l + l : ℕ) : ℝ) := by
  refine QueryAlgorithm.natCast_div_lt_of_sketch_range hε hε₁ hεk hm hn
    (measurable_start ht s.pos n l)
    (fun A ω => result lateRSVDFactors (I A) s z n n (capped n n l k)
      [n, n, l, k] (ξ ω)) ?_ ρ hsucc
  intro A ha ω
  let := ho A
  have hy := best_result_of_writes
    (lateRSVDFactors_writes (A := A) (l := l) (τ := ξ ω)
      (hs A) (h A) k hz hc)
  exact ⟨hy.rank_le, (rangeProjector_mul_eq_self_iff.mp hy.rangeProjector_mul).trans
    (range_rsvd_le A _)⟩

/-- A necessary first-sketch width for the output read from `lateGNFactors`.
The bound permits arbitrary best cuts, including ties. -/
theorem natCast_div_lt_of_lateGNFactors [IsProbabilityMeasure ρ]
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 6500) (hεk : ε ≤ k / 14000)
    (hm : m = ⌊(k : ℝ) / (8 * ε)⌋₊) (hn : n = k + 3 * m)
    (ht : IsTapeLaw law ρ ξ)
    (ho : ∀ A, IsBatchedOracle ((I A).link includeCore) A)
    (hs : ∀ A, IsSample (I A)) (h : ∀ A, ExactLocal ((I A).link includeCore))
    (hz : z < s.store.length)
    (hc : n * capped n n p k + capped n n p k * n ≤ s.store.len z)
    (hsucc : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
      1 / 2 ≤ ρ.real {ω | frobNorm (A -
        result lateGNFactors (I A) s z n n (capped n n p k) [n, n, l, p, k] (ξ ω)) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2}) :
    (k : ℝ) / (6400 * ε) < ((l + l : ℕ) : ℝ) := by
  refine QueryAlgorithm.natCast_div_lt_of_sketch_range hε hε₁ hεk hm hn
    (measurable_start ht s.pos n l)
    (fun A ω => result lateGNFactors (I A) s z n n (capped n n p k)
      [n, n, l, p, k] (ξ ω)) ?_ ρ hsucc
  intro A ha ω
  let := ho A
  have hy := best_result_of_writes
    (lateGNFactors_writes (A := A) (l := l) (p := p) (τ := ξ ω)
      (hs A) (h A) k hz hc)
  exact ⟨hy.rank_le, (rangeProjector_mul_eq_self_iff.mp hy.rangeProjector_mul).trans
    (range_generalizedNystrom_le A _ _)⟩

/-- A necessary first-sketch width for the output read from `lateNystromFactors`.
The bound permits arbitrary best cuts, including ties. -/
theorem natCast_div_lt_of_lateNystromFactors [IsProbabilityMeasure ρ]
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 6500) (hεk : ε ≤ k / 14000)
    (hm : m = ⌊(k : ℝ) / (8 * ε)⌋₊) (hn : n = k + 3 * m)
    (ht : IsTapeLaw law ρ ξ)
    (ho : ∀ A, IsBatchedOracle ((I A).link includeCore) A)
    (hs : ∀ A, IsSample (I A)) (h : ∀ A, ExactLocal ((I A).link includeCore))
    (hz : z < s.store.length)
    (hc : n * capped n n l k + capped n n l k * n ≤ s.store.len z)
    (hsucc : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
      1 / 2 ≤ ρ.real {ω | frobNorm (A -
        result lateNystromFactors (I A) s z n n (capped n n l k) [n, l, k] (ξ ω)) ^ 2 ≤
        (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2}) :
    (k : ℝ) / (6400 * ε) < ((l + l : ℕ) : ℝ) := by
  refine QueryAlgorithm.natCast_div_lt_of_sketch_range hε hε₁ hεk hm hn
    (measurable_start ht s.pos n l)
    (fun A ω => result lateNystromFactors (I A) s z n n (capped n n l k)
      [n, l, k] (ξ ω)) ?_ ρ hsucc
  intro A ha ω
  let := ho A
  have hy := best_result_of_writes
    (lateNystromFactors_writes (H := A) (l := l) (τ := ξ ω)
      (hs A) (h A) ha k hz hc)
  exact ⟨hy.rank_le, (rangeProjector_mul_eq_self_iff.mp hy.rangeProjector_mul).trans
    (range_generalizedNystrom_le A _ _)⟩

end NLAlib.LowRank.Gaussian
