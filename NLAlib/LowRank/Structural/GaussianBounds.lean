/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.GaussianResults
public import NLAlib.LowRank.Gaussian.GeneralizedNystrom
public import NLAlib.LowRank.Gaussian.EarlyTruncation
public import NLAlib.LowRank.Gaussian.Nystrom
public import NLAlib.LowRank.Gaussian.BlockKrylovGapless

/-!
# Expected errors of tape-driven factor routines

The integrands use the product read from the executed routine. The initial memory
and oracle are fixed independently of the tape. Exact products can be substituted
pointwise. A late cut permits ties and requires measurability of the chosen output.

## Main results

* `NLAlib.LowRank.Gaussian.integral_frobNorm_sub_rsvdFactors_sq_le` bounds the projection error.
* `NLAlib.LowRank.Gaussian.integral_frobNorm_sub_generalizedNystromFactors_sq_le`
  covers both sketches.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian

open Ops Ops.RealKernels Oracle MeasureTheory ProbabilityTheory
open scoped Matrix

variable {m n l p z : ℕ} {s : Mem ℝ} {I : Interp Operation CmpTst ℝ}
  {A : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
  {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {law : ℕ → Measure ℝ} {ξ : Ω → Tape ℝ}

/-- Expected squared Frobenius error for the returned factors. -/
theorem integral_frobNorm_sub_rsvdFactors_sq_le [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) :
    ∫ ω, frobNorm (A -
      result rsvdFactors I s z m n l [m, n, l] (ξ ω)) ^ 2 ∂μ ≤
      gaussianProjectionFactor k l * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, hX, he⟩ :=
    rsvdFactors_gaussian (A := A) (l := l)
      hS h ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    integral_frobNorm_sub_rsvd_sq_le_of_hasLaw_gaussianMatrix A hX (k := k) (by simpa)

/-- Expected squared Frobenius error for the returned factors. -/
theorem integral_frobNorm_sub_generalizedNystromFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * p + p * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) (hp : l + 2 ≤ p) :
    ∫ ω, frobNorm (A -
      result generalizedNystromFactors I s z m n p [m, n, l, p] (ξ ω)) ^ 2 ∂μ ≤
      gaussianProjectionFactor l p * gaussianProjectionFactor k l *
        frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, Y, hX, hY, hXY, he⟩ :=
    generalizedNystromFactors_gaussian (A := A) (l := l) (p := p)
      hS h ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    integral_frobNorm_sub_generalizedNystrom_sq_le_of_hasLaw_gaussianMatrix
      A hX hY hXY (k := k) (by simpa) (by simpa)

/-- Expected nuclear error for the returned factors. -/
theorem integral_nuclearNorm_sub_nystromFactors_le [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) :
    ∫ ω, nuclearNorm (H -
      result nystromFactors I s z n n l [n, l] (ξ ω)) ∂μ ≤
      gaussianProjectionFactor k l * nuclearNorm (H - truncatedSVD H k) := by
  obtain ⟨X, hX, he⟩ :=
    nystromFactors_gaussian (H := H) (l := l)
      hS h hH.isHermitian ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    hH.integral_nuclearNorm_sub_nystrom_le_of_hasLaw_gaussianMatrix hX (k := k) (by simpa)

/-- Expected error after early truncation for the returned factors. -/
theorem integral_frobNorm_sub_earlyRSVDFactors_sq_le [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (retained m l k) + (retained m l k) * n ≤ s.store.len z)
    (hkl : 100 * k ≤ l) (hl : 900 ≤ l) :
    ∫ ω, frobNorm (A -
      result earlyRSVDFactors I s z m n (retained m l k) [m, n, l, k] (ξ ω)) ^ 2 ∂μ ≤
      earlyTruncatedRSVDFactor k l * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, hX, he⟩ :=
    earlyRSVDFactors_gaussian (A := A) (l := l)
      hS h k ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    integral_frobNorm_sub_earlyTruncatedRSVD_sq_le_of_hasLaw_gaussianMatrix
      A hX (k := k) (by simpa) (by simpa)

set_option linter.style.longLine false in
/-- Expected error after early truncation for the returned factors. -/
theorem integral_frobNorm_sub_earlyGNFactors_sq_le [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * p + p * n ≤ s.store.len z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hl : earlyTruncatedGNRangeDim k ε ≤ l) (hp : earlyTruncatedGNCorangeDim k ε ≤ p) :
    ∫ ω, frobNorm (A -
      result earlyGNFactors I s z m n p [m, n, l, p, k] (ξ ω)) ^ 2 ∂μ ≤
      (1 + ε) * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, Y, hX, hY, hXY, he⟩ :=
    earlyGNFactors_gaussian (A := A) (l := l) (p := p)
      hS h k ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    integral_frobNorm_sub_earlyTruncatedGeneralizedNystrom_sq_le_one_add_mul_of_hasLaw_gaussianMatrix_of_earlyTruncatedGNRangeDim_le
      A hX hY hXY (k := k) hε hε1 (by simpa) (by simpa)

/-- Expected spectral error after a measurable late cut for the returned factors. -/
theorem integral_specNorm_sub_lateRSVDFactors_sq_le
    [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z)
    (hk : k + 2 ≤ l)
    (hm : AEStronglyMeasurable
      (fun ω => result lateRSVDFactors I s z m n (capped m n l k) [m, n, l, k] (ξ ω)) μ) :
    ∫ ω, specNorm (A -
      result lateRSVDFactors I s z m n (capped m n l k) [m, n, l, k] (ξ ω)) ^ 2 ∂μ ≤
      singularValues A k ^ 2 +
        (k : ℝ) / ((l : ℝ) - k - 1) * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, hX, he⟩ :=
    lateRSVDFactors_gaussian (A := A) (l := l)
      hS h k ht hg hz hc
  simpa only [Fintype.card_fin] using
    integral_specNorm_sub_sq_le_of_isBestRankApprox_of_hasLaw_gaussianMatrix
      A hX (k := k) (by simpa) he hm

/-- Gap-free expected squared spectral error for the returned factors. -/
theorem integral_specNorm_sub_rsiFactors_sq_le [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, specNorm (A -
      result rsiFactors I s z m n l [m, n, l, q] (ξ ω)) ^ 2 ∂μ ≤
      (1 + ε) ^ 2 * singularValues A k ^ 2 +
        Real.exp (-8 * (q : ℝ) * (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, hX, he⟩ :=
    rsiFactors_gaussian (A := A) (l := l)
      hS h q ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    integral_specNorm_sub_rsvd_pow_mul_sq_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      A hX (r := k) (by simpa) q hε

/-- Gap-free expected squared spectral error for the returned factors. -/
theorem integral_specNorm_sub_rbkiFactors_sq_le [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (q * l) + (q * l) * n ≤ s.store.len z)
    {k : ℕ} (hk : k + 2 ≤ l) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, specNorm (A -
      result rbkiFactors I s z m n (q * l) [m, n, l, q] (ξ ω)) ^ 2 ∂μ ≤
      (1 + ε) ^ 2 * singularValues A k ^ 2 +
        4 * Real.exp (-8 * ((q : ℝ) - 1) * Real.sqrt (ε / (2 + ε))) *
          ((k : ℝ) / ((l : ℝ) - k - 1)) * frobNorm (A - truncatedSVD A k) ^ 2 := by
  obtain ⟨X, hX, he⟩ :=
    rbkiFactors_gaussian (A := A) (l := l)
      hS h q ht hg hz hc
  simp_rw [he]
  simpa only [Fintype.card_fin] using
    integral_specNorm_sub_rbki_sq_le_one_add_sq_mul_of_hasLaw_gaussianMatrix
      A hX (r := k) (by simpa) hq hε

end NLAlib.LowRank.Gaussian
