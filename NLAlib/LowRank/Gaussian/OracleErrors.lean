/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Gaussian.OracleBounds
public import NLAlib.LowRank.Gaussian.NystromBlockKrylov
public import NLAlib.LowRank.Gaussian.BlockKrylovFrobenius
public import NLAlib.LowRank.Gaussian.BlockKrylovSumTail
public import NLAlib.LowRank.Gaussian.RangeFinderTail
public import NLAlib.LowRank.Gaussian.NystromTail
public import NLAlib.LowRank.Gaussian.GeneralizedNystrom
public import NLAlib.LowRank.Gaussian.EarlyTruncation
public import NLAlib.LowRank.Gaussian.Nystrom
public import NLAlib.LowRank.Gaussian.BlockKrylovGapless

/-!
# Error guarantees for Gaussian oracle executions

For a projected matrix all optimal late cuts have the same squared Frobenius error
against the original input. Other late cuts use a perturbation bound and require
a measurable choice for expectations. Deviation inequalities hold for every choice.

## Main results

* `NLAlib.LowRank.Gaussian.integral_frobNorm_sub_lateRBKIFactors_sq_le` gives relative error.
* `NLAlib.LowRank.Gaussian.measureReal_specNorm_sub_lateRSVDFactors_sq_gt_le`
  controls the spectral error at ties.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian

open Ops Ops.RealKernels Oracle MeasureTheory ProbabilityTheory
open scoped Matrix

variable {m n l p z : ℕ} {s : Mem ℝ} {I : Interp Operation CmpTst ℝ}
  {A : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
  {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {law : ℕ → Measure ℝ} {ξ : Ω → Tape ℝ}

/-- Gap-free expected spectral error of the returned Nyström factors. -/
theorem integral_specNorm_sub_nystromSIFactors_le
    [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, specNorm (H -
        result nystromSIFactors I s z n n l [n, l, q] (ξ ω)) ∂μ ≤
      (1 + ε) ^ 2 * singularValues H k +
        Real.exp (-8 * (q : ℝ) * (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * nuclearNorm (H - truncatedSVD H k) := by
  obtain ⟨X, hX, he⟩ :=
    nystromSIFactors_gaussian (H := H) (l := l)
      hS h hH.isHermitian q ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    hH.integral_specNorm_sub_nystrom_pow_mul_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      hX (r := k) (by simpa) q hε

/-- Spectral error for a measurable late Nyström cut, allowing ties. -/
theorem integral_specNorm_sub_lateNystromSIFactors_le
    [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (capped n n l k) + (capped n n l k) * n ≤ s.store.len z)
    (hk : k + 2 ≤ l) {ε : ℝ} (hε : 0 < ε)
    (hm : AEStronglyMeasurable (fun ω =>
      result lateNystromSIFactors I s z n n (capped n n l k) [n, l, q, k] (ξ ω)) μ) :
    ∫ ω, specNorm (H -
        result lateNystromSIFactors I s z n n (capped n n l k) [n, l, q, k] (ξ ω)) ∂μ ≤
      singularValues H k + 2 * ((1 + ε) ^ 2 * singularValues H k +
        Real.exp (-8 * (q : ℝ) * (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * nuclearNorm (H - truncatedSVD H k)) := by
  obtain ⟨X, hX, he⟩ :=
    lateNystromSIFactors_gaussian (H := H) (l := l)
      hS h hH.isHermitian q k ht hg hz hc
  have := hX.isProbabilityMeasure
  have hi := hH.integrable_specNorm_sub_nystrom (X := fun ω => H ^ q * X ω)
    ((measurable_const.matrix_mul measurable_id).comp_aemeasurable hX.aemeasurable)
  have hj := hi.const_mul 2
  refine (integral_mono_ae (hH.integrable_specNorm_sub_of_isBestRankApprox_nystrom he hm)
    ((integrable_const (singularValues H k)).add hj) ?_).trans ?_
  · filter_upwards with ω
    simpa only [lpGauge_top_matrixNorm, specNorm_sub_truncatedSVD, Pi.add_apply,
      NLAlib.nystromBKI, Function.comp_apply] using
      (he ω).matrixNorm_sub_le_add_two_mul (lpGauge ⊤) H
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [Fintype.card_fin] using
    hH.integral_specNorm_sub_nystrom_pow_mul_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      hX (r := k) (by simpa) q hε

/-- Gap-free expected spectral error of the returned Nyström factors. -/
theorem integral_specNorm_sub_nystromBKIFactors_le
    [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (q * l) + (q * l) * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, specNorm (H -
        result nystromBKIFactors I s z n n (q * l) [n, l, q] (ξ ω)) ∂μ ≤
      (1 + ε) ^ 2 * singularValues H k +
        4 * Real.exp (-8 * ((q : ℝ) - 1) * Real.sqrt (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * nuclearNorm (H - truncatedSVD H k) := by
  obtain ⟨X, hX, he⟩ :=
    nystromBKIFactors_gaussian (H := H) (l := l)
      hS h hH q ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin, NLAlib.nystromBKI, Function.comp_apply] using
    hH.integral_specNorm_sub_nystromBKI_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      hX (r := k) (by simpa) hq hε

/-- Spectral error for a measurable late Nyström cut, allowing ties. -/
theorem integral_specNorm_sub_lateNystromBKIFactors_le
    [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (capped n n (q * l) k) + (capped n n (q * l) k) * n ≤ s.store.len z)
    (hk : k + 2 ≤ l) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hm : AEStronglyMeasurable (fun ω =>
      result lateNystromBKIFactors I s z n n (capped n n (q * l) k) [n, l, q, k] (ξ ω)) μ) :
    ∫ ω, specNorm (H -
        result lateNystromBKIFactors I s z n n (capped n n (q * l) k) [n, l, q, k] (ξ ω)) ∂μ ≤
      singularValues H k + 2 * ((1 + ε) ^ 2 * singularValues H k +
        4 * Real.exp (-8 * ((q : ℝ) - 1) * Real.sqrt (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * nuclearNorm (H - truncatedSVD H k)) := by
  obtain ⟨X, hX, he⟩ :=
    lateNystromBKIFactors_gaussian (H := H) (l := l)
      hS h hH q k ht hg hz hc
  have := hX.isProbabilityMeasure
  have hi := hH.integrable_specNorm_sub_nystrom
    ((measurable_blockKrylovMatrix H q).comp_aemeasurable hX.aemeasurable)
  have hj := hi.const_mul 2
  refine (integral_mono_ae (hH.integrable_specNorm_sub_of_isBestRankApprox_nystrom he hm)
    ((integrable_const (singularValues H k)).add hj) ?_).trans ?_
  · filter_upwards with ω
    simpa only [lpGauge_top_matrixNorm, specNorm_sub_truncatedSVD, Pi.add_apply,
      NLAlib.nystromBKI, Function.comp_apply] using
      (he ω).matrixNorm_sub_le_add_two_mul (lpGauge ⊤) H
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj, integral_const, probReal_univ, one_smul,
    integral_const_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [Fintype.card_fin, NLAlib.nystromBKI, Function.comp_apply] using
    hH.integral_specNorm_sub_nystromBKI_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      hX (r := k) (by simpa) hq hε

/-- Expected spectral error of the measurable late Nyström output. -/
theorem integral_specNorm_sub_lateNystromFactors_le
    [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (capped n n l k) + (capped n n l k) * n ≤ s.store.len z)
    (hk : k + 2 ≤ l)
    (hm : AEStronglyMeasurable (fun ω =>
      result lateNystromFactors I s z n n (capped n n l k) [n, l, k] (ξ ω)) μ) :
    ∫ ω, specNorm (H -
        result lateNystromFactors I s z n n (capped n n l k) [n, l, k] (ξ ω)) ∂μ ≤
      singularValues H k +
        (k : ℝ) / ((l : ℝ) - k - 1) * nuclearNorm (H - truncatedSVD H k) := by
  obtain ⟨X, hX, he⟩ :=
    lateNystromFactors_gaussian (H := H) (l := l)
      hS h hH.isHermitian k ht hg hz hc
  simpa only [Fintype.card_fin] using
    hH.integral_specNorm_sub_le_of_isBestRankApprox_nystrom_of_hasLaw_gaussianMatrix
      hX (k := k) (by simpa) he hm

/-- Deviation probability for the product decoded from the output buffer. -/
theorem measureReal_frobNorm_sub_rsvdFactors_sq_gt_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z)
    {k d : ℕ} (hd : k + d = l + 1) {u t : ℝ} (hu : 0 ≤ u) (htp : 0 < t) :
    μ.real {ω | frobNorm (A - truncatedSVD A k) ^ 2 + t * k / d *
        (frobNorm (A - truncatedSVD A k) + u * singularValues A k) ^ 2 <
        frobNorm (A -
        result rsvdFactors I s z m n l [m, n, l] (ξ ω)) ^ 2} ≤
      Real.exp (-u ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  obtain ⟨X, hX, he⟩ :=
    rsvdFactors_gaussian (A := A) (l := l)
      hS h ht hg hz hc
  simp_rw [he]
  exact measureReal_frobNorm_sub_rsvd_sq_gt_le_of_hasLaw_gaussianMatrix
    A hX (k := k) (d := d) (by simpa) hu htp

/-- Deviation probability for the product decoded from the output buffer. -/
theorem measureReal_specNorm_sub_rsvdFactors_sq_gt_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z)
    {k d : ℕ} (hd : k + d = l + 1) {u t : ℝ} (hu : 0 ≤ u) (htp : 0 < t) :
    μ.real {ω | singularValues A k ^ 2 + t * k / d *
        (frobNorm (A - truncatedSVD A k) + u * singularValues A k) ^ 2 <
        specNorm (A -
        result rsvdFactors I s z m n l [m, n, l] (ξ ω)) ^ 2} ≤
      Real.exp (-u ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  obtain ⟨X, hX, he⟩ :=
    rsvdFactors_gaussian (A := A) (l := l)
      hS h ht hg hz hc
  simp_rw [he]
  exact measureReal_specNorm_sub_rsvd_sq_gt_le_of_hasLaw_gaussianMatrix
    A hX (k := k) (d := d) (by simpa) hu htp

/-- Deviation probability for the product decoded from the output buffer. -/
theorem measureReal_specNorm_sub_lateRSVDFactors_sq_gt_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z)
    {d : ℕ} (hd : k + d = l + 1) {u t : ℝ} (hu : 0 ≤ u) (htp : 0 < t) :
    μ.real {ω | singularValues A k ^ 2 + t * k / d *
        (frobNorm (A - truncatedSVD A k) + u * singularValues A k) ^ 2 <
        specNorm (A -
        result lateRSVDFactors I s z m n (capped m n l k) [m, n, l, k] (ξ ω)) ^ 2} ≤
      Real.exp (-u ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  obtain ⟨X, hX, he⟩ :=
    lateRSVDFactors_gaussian (A := A) (l := l)
      hS h k ht hg hz hc
  exact measureReal_specNorm_sub_sq_gt_le_of_isBestRankApprox_of_hasLaw_gaussianMatrix
    A hX (k := k) (d := d) (by simpa) he hu htp

/-- Deviation probability for the product decoded from the output buffer. -/
theorem measureReal_specNorm_sub_nystromFactors_gt_le
    [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z)
    {k d : ℕ} (hd : k + d = l + 1) {u t : ℝ} (hu : 0 ≤ u) (htp : 0 < t) :
    μ.real {ω | singularValues H k + t * k / d *
        (Real.sqrt (nuclearNorm (H - truncatedSVD H k)) + u * Real.sqrt (singularValues H k)) ^ 2 <
        specNorm (H -
        result nystromFactors I s z n n l [n, l] (ξ ω))} ≤
      Real.exp (-u ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  obtain ⟨X, hX, he⟩ :=
    nystromFactors_gaussian (H := H) (l := l)
      hS h hH.isHermitian ht hg hz hc
  simp_rw [he]
  exact hH.measureReal_specNorm_sub_nystrom_gt_le_of_hasLaw_gaussianMatrix
    hX (k := k) (d := d) (by simpa) hu htp


private theorem projected {L : Type} [Fintype L] {W : Matrix (Fin n) L ℝ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} (hy : IsBestRankApprox (NLAlib.rsvd A W) k Y) :
    frobNorm (A - Y) ^ 2 = frobNorm (A - truncatedSVD (NLAlib.rsvd A W) k) ^ 2 := by
  rw [hy.frobNorm_sub_sq_eq_frobNorm_sub_rsvd_sq_add, hy.frobNorm_sub,
    frobNorm_sub_truncatedSVD_rsvd_sq]

/-- Relative Frobenius error of late block Krylov for every best cut. -/
theorem integral_frobNorm_sub_lateRBKIFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (q * l) k) + (capped m n (q * l) k) * n ≤ s.store.len z)
    (hk : 0 < k) (hl : 2 * k + 1 ≤ l) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 1 + Real.sqrt 3 * Real.log (24 * k / ε) / (2 * Real.sqrt ε) ≤ q) :
    ∫ ω, frobNorm (A -
        result lateRBKIFactors I s z m n (capped m n (q * l) k) [m, n, l, q, k] (ξ ω)) ^ 2 ∂μ ≤
      (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, hX, he⟩ :=
    lateRBKIFactors_gaussian (A := A) (l := l)
      hS h q k ht hg hz hc
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall
    fun ω => projected (he ω)))) ?_
  exact integral_frobNorm_sub_truncatedSVD_rbki_sq_le_one_add_mul_of_hasLaw_gaussianMatrix
    A hX hk (by simpa) hε hε1 hq

/-- Expected squared Frobenius error for the two independent Krylov starts. -/
theorem integral_frobNorm_sub_lateRBKISumFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (r * (p + l) + d * l) k) +
        (capped m n (r * (p + l) + d * l) k) * n ≤ s.store.len z)
    {j : ℕ} (hl : k + 2 ≤ l) (hp : k + j + 2 ≤ p) (hr : 1 ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∫ ω, frobNorm (A -
        result lateRBKISumFactors I s z m n (capped m n (r * (p + l) + d * l) k)
          [m, n, l, p, r, d, k] (ξ ω)) ^ 2 ∂μ ≤
      (1 + 2 * k * γ / ((j : ℝ) + 1) +
        4 * k * Real.exp (-2 * Real.sqrt 2 * (((r + d : ℕ) : ℝ) - 1) * Real.sqrt γ) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) +
        4 * Real.exp (-3 * ((r : ℝ) - 1)) *
          (((k : ℝ) + j) / ((p : ℝ) - k - j - 1))) *
        frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, Z, hX, hZ, hXZ, he⟩ :=
    lateRBKISumFactors_gaussian (A := A) (l := l) (p := p)
      hS h r d k ht hg hz hc
  have hb := integral_frobNorm_sub_truncatedSVD_rbkiSum_sq_le_of_hasLaw_gaussianMatrix
    A hX hZ (k := k) (j := j) (q₁ := r + d) (by simpa) (by simpa) (by omega) hr hγ hγ1
  refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall
    fun ω => projected (he ω)))) ?_
  simpa only [Fintype.card_fin, NLAlib.rbkiSum] using hb

/-- Expected squared Frobenius error for the two independent Krylov starts. -/
theorem integral_frobNorm_sub_rbkiSumFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n ≤ s.store.len z)
    {k j : ℕ} (hl : k + 2 ≤ l) (hp : k + j + 2 ≤ p) (hr : 1 ≤ r)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∫ ω, frobNorm (A -
        result rbkiSumFactors I s z m n (r * (p + l) + d * l) [m, n, l, p, r, d] (ξ ω)) ^ 2 ∂μ ≤
      (1 + 2 * k * γ / ((j : ℝ) + 1) +
        4 * k * Real.exp (-2 * Real.sqrt 2 * (((r + d : ℕ) : ℝ) - 1) * Real.sqrt γ) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) +
        4 * Real.exp (-3 * ((r : ℝ) - 1)) *
          (((k : ℝ) + j) / ((p : ℝ) - k - j - 1))) *
        frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, Z, hX, hZ, hXZ, he⟩ :=
    rbkiSumFactors_gaussian (A := A) (l := l) (p := p)
      hS h r d ht hg hz hc
  have hb := integral_frobNorm_sub_truncatedSVD_rbkiSum_sq_le_of_hasLaw_gaussianMatrix
    A hX hZ (k := k) (j := j) (q₁ := r + d) (by simpa) (by simpa) (by omega) hr hγ hγ1
  have := hX.isProbabilityMeasure
  simp_rw [he]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_frobNorm_sub_truncatedSVD_rbkiSum_sq A hX.aemeasurable hZ.aemeasurable
      (r + d) r k) ?_).trans ?_
  · filter_upwards with ω
    rw [NLAlib.rbkiSum, frobNorm_sub_truncatedSVD_rsvd_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simpa only [Fintype.card_fin, NLAlib.rbkiSum] using hb


private theorem late_error {f g : Ω → ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hn : ∀ ω, 0 ≤ g ω) (h : ∀ ω, g ω ≤ 2 * a + 8 * f ω) (hb : ∫ ω, f ω ∂μ ≤ b) :
    ∫ ω, g ω ∂μ ≤ 2 * a + 8 * b := by
  have hi : Integrable (fun ω => 2 * a + 8 * f ω) μ :=
    (integrable_const _).add (hf.const_mul _)
  have hj := hi.mono' hg (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
    exact h ω)
  refine (integral_mono hj hi h).trans ?_
  rw [integral_add (integrable_const _) (hf.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num))

private theorem late_sq {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ a + 2 * b) :
    x ^ 2 ≤ 2 * a ^ 2 + 8 * b ^ 2 := by
  nlinarith [pow_le_pow_left₀ hx h 2, sq_nonneg (a - 2 * b)]

/-- Perturbation bound for a measurable late cut, including repeated singular values. -/
theorem integral_specNorm_sub_lateRSIFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z)
    (hk : k + 2 ≤ l) {ε : ℝ} (hε : 0 < ε)
    (hm : AEStronglyMeasurable (fun ω =>
      result lateRSIFactors I s z m n (capped m n l k) [m, n, l, q, k] (ξ ω)) μ) :
    ∫ ω, specNorm (A -
        result lateRSIFactors I s z m n (capped m n l k) [m, n, l, q, k] (ξ ω)) ^ 2 ∂μ ≤
      2 * singularValues A k ^ 2 +
        8 * ((1 + ε) ^ 2 * singularValues A k ^ 2 +
        Real.exp (-8 * (q : ℝ) * (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * frobNorm (A - truncatedSVD A k) ^ 2) := by
  obtain ⟨X, hX, he⟩ :=
    lateRSIFactors_gaussian (A := A) (l := l)
      hS h q k ht hg hz hc
  have := hX.isProbabilityMeasure
  have hi := integrable_specNorm_sub_rsvd_sq A (X := fun ω => (Aᴴ * A) ^ q * X ω)
    ((measurable_const.matrix_mul measurable_id).comp_aemeasurable hX.aemeasurable)
  refine late_error hi ?_ (fun _ => sq_nonneg _) ?_ ?_
  · exact ((continuous_specNorm.comp (continuous_const.sub continuous_id)).pow
      2).comp_aestronglyMeasurable hm
  · intro ω
    apply late_sq (specNorm_nonneg _)
    simpa only [lpGauge_top_matrixNorm, specNorm_sub_truncatedSVD] using
      (he ω).matrixNorm_sub_le_add_two_mul (lpGauge ⊤) A
  simpa only [Fintype.card_fin] using
    integral_specNorm_sub_rsvd_pow_mul_sq_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      A hX (r := k) (by simpa) q hε

/-- Perturbation bound for a measurable late cut, including repeated singular values. -/
theorem integral_frobNorm_sub_lateGNFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n p k) + (capped m n p k) * n ≤ s.store.len z)
    (hk : k + 2 ≤ l) (hp : l + 2 ≤ p)
    (hm : AEStronglyMeasurable (fun ω =>
      result lateGNFactors I s z m n (capped m n p k) [m, n, l, p, k] (ξ ω)) μ) :
    ∫ ω, frobNorm (A -
        result lateGNFactors I s z m n (capped m n p k) [m, n, l, p, k] (ξ ω)) ^ 2 ∂μ ≤
      2 * frobNorm (A - truncatedSVD A k) ^ 2 +
        8 * (gaussianProjectionFactor l p * gaussianProjectionFactor k l *
        frobNorm (A - truncatedSVD A k) ^ 2) := by
  obtain ⟨X, Z, hX, hZ, hXZ, he⟩ :=
    lateGNFactors_gaussian (A := A) (l := l) (p := p)
      hS h k ht hg hz hc
  have := hX.isProbabilityMeasure
  have hi := integrable_frobNorm_sub_generalizedNystrom_sq_of_hasLaw_gaussianMatrix
    A hX.aemeasurable hZ hXZ (Filter.Eventually.of_forall fun ω => by
      have hw := Matrix.rank_le_card_width (A * X ω)
      simp only [Fintype.card_fin] at hw ⊢
      omega)
  refine late_error hi ?_ (fun _ => sq_nonneg _) ?_ ?_
  · exact ((continuous_frobNorm.comp (continuous_const.sub continuous_id)).pow
      2).comp_aestronglyMeasurable hm
  · intro ω
    apply late_sq (frobNorm_nonneg _)
    simpa only [lpGauge_two_matrixNorm] using
      (he ω).matrixNorm_sub_le_add_two_mul (lpGauge 2) A
  simpa only [Fintype.card_fin] using
    integral_frobNorm_sub_generalizedNystrom_sq_le_of_hasLaw_gaussianMatrix
      A hX hZ hXZ (k := k) (by simpa) (by simpa)

/-- Perturbation bound for a measurable late cut, including repeated singular values. -/
theorem integral_frobNorm_sub_earlyLateRSVDFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (j k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (retained m l j) k) +
        (capped m n (retained m l j) k) * n ≤ s.store.len z)
    (hj : 100 * j ≤ l) (hl : 900 ≤ l)
    (hm : AEStronglyMeasurable (fun ω =>
      result earlyLateRSVDFactors I s z m n (capped m n (retained m l j) k)
          [m, n, l, j, k] (ξ ω)) μ) :
    ∫ ω, frobNorm (A -
        result earlyLateRSVDFactors I s z m n (capped m n (retained m l j) k)
          [m, n, l, j, k] (ξ ω)) ^ 2 ∂μ ≤
      2 * frobNorm (A - truncatedSVD A k) ^ 2 +
        8 * (earlyTruncatedRSVDFactor j l * frobNorm (A - truncatedSVD A j) ^ 2) := by
  obtain ⟨X, hX, he⟩ :=
    earlyLateRSVDFactors_gaussian (A := A) (l := l)
      hS h j k ht hg hz hc
  have := hX.isProbabilityMeasure
  have hi := integrable_frobNorm_sub_earlyTruncatedRSVD_sq A hX.aemeasurable j
  refine late_error hi ?_ (fun _ => sq_nonneg _) ?_ ?_
  · exact ((continuous_frobNorm.comp (continuous_const.sub continuous_id)).pow
      2).comp_aestronglyMeasurable hm
  · intro ω
    apply late_sq (frobNorm_nonneg _)
    simpa only [lpGauge_two_matrixNorm] using
      (he ω).matrixNorm_sub_le_add_two_mul (lpGauge 2) A
  simpa only [Fintype.card_fin] using
    integral_frobNorm_sub_earlyTruncatedRSVD_sq_le_of_hasLaw_gaussianMatrix
      A hX (k := j) (by simpa) (by simpa)

/-- The two-space Frobenius tail for arbitrary optimal cuts. The first depth and
second width depend on the inverse cube root of the requested relative error. -/
theorem measureReal_frobNorm_sub_lateRBKISumFactors_gt_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (r * (p + l) + d * l) k) +
        (capped m n (r * (p + l) + d * l) k) * n ≤ s.store.len z)
    {j : ℕ} (hk : 0 < k) (hl : k + 2 ≤ l) (hp : k + j + 2 ≤ p)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hj : Real.exp 2 * k / (ε * 2) ^ (3 : ℝ)⁻¹ ≤ (j : ℝ) + 1)
    (hq : 1 + (2 ^ (6 : ℝ)⁻¹ / (2 * ε ^ (3 : ℝ)⁻¹) + Real.sqrt (4 * 2 + 1) / 8) *
      Real.log (256 * k ^ 3 * (2 + 1) * (min m n : ℕ) / (ε ^ 2 * δ)) ≤ ((r + d : ℕ) : ℝ))
    (hr : 1 + Real.sqrt (4 * 2 + 1) / 8 *
      Real.log (256 * k ^ 2 * ((k : ℝ) + j) * (2 + 1) * (min m n : ℕ) / (ε ^ 2 * δ)) ≤ r) :
    μ.real {ω | (1 + ε) * frobNorm (A - truncatedSVD A k) < frobNorm (A -
      result lateRBKISumFactors I s z m n (capped m n (r * (p + l) + d * l) k)
        [m, n, l, p, r, d, k] (ξ ω))} ≤ δ := by
  obtain ⟨X, Z, hX, hZ, _, he⟩ :=
    lateRBKISumFactors_gaussian (A := A) (l := l) (p := p) hS h r d k ht hg hz hc
  have hb := measureReal_schattenNorm_sub_truncatedSVD_rbkiSum_gt_le_of_hasLaw_gaussianMatrix
    (p := 2) le_rfl (by norm_num) A hX hZ (j := j) (q₁ := r + d) (q₂ := r)
    hk (by simpa) (by simpa) hε hε1 hδ (by simpa) (by simpa using hq) (by simpa using hr)
  simp only [schattenNorm_two] at hb
  have := hX.isProbabilityMeasure
  refine le_trans (measureReal_mono ?_) hb
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_eq hω (by
    apply le_antisymm
    · exact le_of_sq_le_sq (projected (he ω)).le (frobNorm_nonneg _)
    · exact le_of_sq_le_sq (projected (he ω)).ge (frobNorm_nonneg _))

end NLAlib.LowRank.Gaussian
