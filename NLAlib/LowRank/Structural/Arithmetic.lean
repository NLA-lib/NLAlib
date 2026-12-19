/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.GaussianCertification
public import NLAlib.LowRank.Structural.GaussianResources
public import NLAlib.LowRank.Structural.OracleCertification

/-!
# Arithmetic corollaries for certified factor programs

Every bound holds on the same execution as the factor guarantee. The SVD
charge is the one selected in the spectral model. Both variants use the
same local arithmetic convention. The tape variant adds the sampling price.

## Main results

* `NLAlib.LowRank.Oracle.Certification.rsvd_arithmetic` prices the supplied sketch.
* `NLAlib.LowRank.Gaussian.Certification.rsvd_arithmetic` includes the tape window.
-/

@[expose] public section

namespace NLAlib.LowRank

open Ops Ops.RealKernels Oracle

/-- Price both the internal sketch blocks and the supplied-sketch body.
The sampling charge is additive even when the two windows have unequal sizes. -/
theorem Gaussian.Budget.localWork_le {B : Routine Gaussian.Operation CmpTst}
    {R : Routine DenseSpectralOracleOp CmpTst} {d offs : List ℕ} {u bound : ℕ}
    (h : Gaussian.Budget B R d offs u) (sv : ℕ → ℕ → ℕ) (w : ℕ)
    (hr : localWork sv (stmtCost R.body (d ++ offs)) = bound) :
    Count.lift (Gaussian.price sv w) (stmtCost B.body (d ++ [0])) ≤ u * w + bound := by
  apply (Count.lift_mono _ h.count).trans
  rw [(Gaussian.budgetCost_prices _ _ sv w).2, hr]

variable (prices : SpectralPrices) (draw : ℕ)

namespace Oracle.Certification

/-- Local arithmetic for `generalizedNystromFactors` with supplied sketches. -/
theorem generalizedNystrom_arithmetic (m n l p : ℕ) :
    (generalizedNystromAlgorithm prices).BoundedBy ![m, n, l, p]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m l p) := by
  apply Algorithm.boundedBy_original
  exact ((generalizedNystromFactors_resources prices.svdWork m n l p).1).le

/-- Local arithmetic for `rsvdFactors` with supplied sketches. -/
theorem rsvd_arithmetic (m n l : ℕ) :
    (rsvdAlgorithm prices).BoundedBy ![m, n, l]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m l l) := by
  apply Algorithm.boundedBy_original
  exact ((rsvdFactors_resources prices.svdWork m n l).1).le

/-- Local arithmetic for `nystromFactors` with supplied sketches. -/
theorem nystrom_arithmetic (n l : ℕ) :
    (nystromAlgorithm prices).BoundedBy ![n, l]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork n l l) := by
  apply Algorithm.boundedBy_original
  exact ((nystromFactors_resources prices.svdWork n l).1).le

/-- Local arithmetic for `rsiFactors` with supplied sketches. -/
theorem rsi_arithmetic (m n l q : ℕ) :
    (rsiAlgorithm prices).BoundedBy ![m, n, l, q]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m l l) := by
  apply Algorithm.boundedBy_original
  exact ((rsiFactors_resources prices.svdWork m n l q).1).le

/-- Local arithmetic for `nystromSIFactors` with supplied sketches. -/
theorem nystromSI_arithmetic (n l q : ℕ) :
    (nystromSIAlgorithm prices).BoundedBy ![n, l, q]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork n l l) := by
  apply Algorithm.boundedBy_original
  exact ((nystromSIFactors_resources prices.svdWork n l q).1).le

/-- Local arithmetic for `nystromBKIFactors` with supplied sketches. -/
theorem nystromBKI_arithmetic (n l q : ℕ) :
    (nystromBKIAlgorithm prices).BoundedBy ![n, l, q]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork n (q * l) (q * l)) := by
  apply Algorithm.boundedBy_original
  exact ((nystromBKIFactors_resources prices.svdWork n l q).1).le

/-- Local arithmetic for `rbkiSumFactors` with supplied sketches. -/
theorem rbkiSum_arithmetic (m n l p r d : ℕ) :
    (rbkiSumAlgorithm prices).BoundedBy ![m, n, l, p, r, d]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m (sumWidth l p r d) (sumWidth l p r d)) := by
  apply Algorithm.boundedBy_original
  exact ((rbkiSumFactors_resources prices.svdWork m n l p r d).1).le

/-- Local arithmetic for `rbkiFactors` with supplied sketches. -/
theorem rbki_arithmetic (m n l q : ℕ) :
    (rbkiAlgorithm prices).BoundedBy ![m, n, l, q]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m (q * l) (q * l)) := by
  apply Algorithm.boundedBy_original
  exact ((rbkiFactors_resources prices.svdWork m n l q).1).le

/-- Local arithmetic for `earlyGNFactors` with supplied sketches. -/
theorem earlyGN_arithmetic (m n l p k : ℕ) :
    (earlyGNAlgorithm prices).BoundedBy ![m, n, l, p, k]
      ((localWork prices.svdWork).comp Count.original)
      (sketchWork prices.svdWork m l k + factorWork prices.svdWork m l p) := by
  apply Algorithm.boundedBy_original
  exact ((earlyGNFactors_resources prices.svdWork m n l p k).1).le

/-- Local arithmetic for `earlyRSVDFactors` with supplied sketches. -/
theorem earlyRSVD_arithmetic (m n l k : ℕ) :
    (earlyRSVDAlgorithm prices).BoundedBy ![m, n, l, k]
      ((localWork prices.svdWork).comp Count.original)
      (prices.svdWork m l + gemmWork m l (min k (min m l)) + factorWork prices.svdWork m (min k
        (min m l)) (min k (min m l))) := by
  apply Algorithm.boundedBy_original
  exact ((earlyRSVDFactors_resources prices.svdWork m n l k).1).le

/-- Local arithmetic for `lateGNFactors` with supplied sketches. -/
theorem lateGN_arithmetic (m n l p k : ℕ) :
    (lateGNAlgorithm prices).BoundedBy ![m, n, l, p, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m l p + compressWork prices.svdWork m n p k) := by
  apply Algorithm.boundedBy_original
  exact ((lateGNFactors_resources prices.svdWork m n l p k).1.trans
    (congrArg (· + _) (generalizedNystromFactors_resources prices.svdWork m n l p).1)).le

/-- Local arithmetic for `lateRSVDFactors` with supplied sketches. -/
theorem lateRSVD_arithmetic (m n l k : ℕ) :
    (lateRSVDAlgorithm prices).BoundedBy ![m, n, l, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m l l + compressWork prices.svdWork m n l k) := by
  apply Algorithm.boundedBy_original
  exact ((lateRSVDFactors_resources prices.svdWork m n l k).1.trans
    (congrArg (· + _) (rsvdFactors_resources prices.svdWork m n l).1)).le

/-- Local arithmetic for `lateNystromFactors` with supplied sketches. -/
theorem lateNystrom_arithmetic (n l k : ℕ) :
    (lateNystromAlgorithm prices).BoundedBy ![n, l, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork n l l + compressWork prices.svdWork n n l k) := by
  apply Algorithm.boundedBy_original
  exact ((lateNystromFactors_resources prices.svdWork n l k).1.trans
    (congrArg (· + _) (nystromFactors_resources prices.svdWork n l).1)).le

/-- Local arithmetic for `lateRSIFactors` with supplied sketches. -/
theorem lateRSI_arithmetic (m n l q k : ℕ) :
    (lateRSIAlgorithm prices).BoundedBy ![m, n, l, q, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m l l + compressWork prices.svdWork m n l k) := by
  apply Algorithm.boundedBy_original
  exact ((lateRSIFactors_resources prices.svdWork m n l q k).1.trans
    (congrArg (· + _) (rsiFactors_resources prices.svdWork m n l q).1)).le

/-- Local arithmetic for `lateNystromSIFactors` with supplied sketches. -/
theorem lateNystromSI_arithmetic (n l q k : ℕ) :
    (lateNystromSIAlgorithm prices).BoundedBy ![n, l, q, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork n l l + compressWork prices.svdWork n n l k) := by
  apply Algorithm.boundedBy_original
  exact ((lateNystromSIFactors_resources prices.svdWork n l q k).1.trans
    (congrArg (· + _) (nystromSIFactors_resources prices.svdWork n l q).1)).le

/-- Local arithmetic for `lateNystromBKIFactors` with supplied sketches. -/
theorem lateNystromBKI_arithmetic (n l q k : ℕ) :
    (lateNystromBKIAlgorithm prices).BoundedBy ![n, l, q, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork n (q * l) (q * l) +
        compressWork prices.svdWork n n (q * l) k) := by
  apply Algorithm.boundedBy_original
  exact ((lateNystromBKIFactors_resources prices.svdWork n l q k).1.trans
    (congrArg (· + _) (nystromBKIFactors_resources prices.svdWork n l q).1)).le

/-- Local arithmetic for `lateRBKIFactors` with supplied sketches. -/
theorem lateRBKI_arithmetic (m n l q k : ℕ) :
    (lateRBKIAlgorithm prices).BoundedBy ![m, n, l, q, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m (q * l) (q * l) +
        compressWork prices.svdWork m n (q * l) k) := by
  apply Algorithm.boundedBy_original
  exact ((lateRBKIFactors_resources prices.svdWork m n l q k).1.trans
    (congrArg (· + _) (rbkiFactors_resources prices.svdWork m n l q).1)).le

/-- Local arithmetic for `lateRBKISumFactors` with supplied sketches. -/
theorem lateRBKISum_arithmetic (m n l p r d k : ℕ) :
    (lateRBKISumAlgorithm prices).BoundedBy ![m, n, l, p, r, d, k]
      ((localWork prices.svdWork).comp Count.original)
      (factorWork prices.svdWork m (sumWidth l p r d) (sumWidth l p r d) + compressWork
        prices.svdWork m n (sumWidth l p r d) k) := by
  apply Algorithm.boundedBy_original
  exact ((lateRBKISumFactors_resources prices.svdWork m n l p r d k).1.trans
    (congrArg (· + _) (rbkiSumFactors_resources prices.svdWork m n l p r d).1)).le

/-- Local arithmetic for `earlyLateRSVDFactors` with supplied sketches. -/
theorem earlyLateRSVD_arithmetic (m n l j k : ℕ) :
    (earlyLateRSVDAlgorithm prices).BoundedBy ![m, n, l, j, k]
      ((localWork prices.svdWork).comp Count.original)
      (prices.svdWork m l + gemmWork m l (min j (min m l)) + factorWork prices.svdWork m (min j
        (min m l)) (min j (min m l)) + compressWork prices.svdWork m n (min j (min m l)) k) := by
  apply Algorithm.boundedBy_original
  exact ((earlyLateRSVDFactors_resources prices.svdWork m n l j k).1.trans
    (congrArg (· + _) (earlyRSVDFactors_resources prices.svdWork m n l j).1)).le

end Oracle.Certification

namespace Gaussian.Certification

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem generalizedNystrom_arithmetic (m n l p : ℕ) :
    (generalizedNystromAlgorithm prices draw).BoundedBy ![m, n, l, p]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      ((n * l + m * p) * draw + (factorWork prices.svdWork m l p)) := by
  apply Algorithm.boundedBy_original
  exact (generalizedNystromFactors_budget m n l p).localWork_le prices.svdWork draw
    ((generalizedNystromFactors_resources prices.svdWork m n l p).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem rsvd_arithmetic (m n l : ℕ) :
    (rsvdAlgorithm prices draw).BoundedBy ![m, n, l]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork m l l)) := by
  apply Algorithm.boundedBy_original
  exact (rsvdFactors_budget m n l).localWork_le prices.svdWork draw
    ((rsvdFactors_resources prices.svdWork m n l).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem nystrom_arithmetic (n l : ℕ) :
    (nystromAlgorithm prices draw).BoundedBy ![n, l]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork n l l)) := by
  apply Algorithm.boundedBy_original
  exact (nystromFactors_budget n l).localWork_le prices.svdWork draw
    ((nystromFactors_resources prices.svdWork n l).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem rsi_arithmetic (m n l q : ℕ) :
    (rsiAlgorithm prices draw).BoundedBy ![m, n, l, q]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork m l l)) := by
  apply Algorithm.boundedBy_original
  exact (rsiFactors_budget m n l q).localWork_le prices.svdWork draw
    ((rsiFactors_resources prices.svdWork m n l q).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem nystromSI_arithmetic (n l q : ℕ) :
    (nystromSIAlgorithm prices draw).BoundedBy ![n, l, q]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork n l l)) := by
  apply Algorithm.boundedBy_original
  exact (nystromSIFactors_budget n l q).localWork_le prices.svdWork draw
    ((nystromSIFactors_resources prices.svdWork n l q).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem nystromBKI_arithmetic (n l q : ℕ) :
    (nystromBKIAlgorithm prices draw).BoundedBy ![n, l, q]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork n (q * l) (q * l))) := by
  apply Algorithm.boundedBy_original
  exact (nystromBKIFactors_budget n l q).localWork_le prices.svdWork draw
    ((nystromBKIFactors_resources prices.svdWork n l q).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem rbkiSum_arithmetic (m n l p r d : ℕ) :
    (rbkiSumAlgorithm prices draw).BoundedBy ![m, n, l, p, r, d]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      ((n * l + n * p) * draw + (factorWork prices.svdWork m (sumWidth l p r d) (sumWidth l p r
        d))) := by
  apply Algorithm.boundedBy_original
  exact (rbkiSumFactors_budget m n l p r d).localWork_le prices.svdWork draw
    ((rbkiSumFactors_resources prices.svdWork m n l p r d).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem rbki_arithmetic (m n l q : ℕ) :
    (rbkiAlgorithm prices draw).BoundedBy ![m, n, l, q]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork m (q * l) (q * l))) := by
  apply Algorithm.boundedBy_original
  exact (rbkiFactors_budget m n l q).localWork_le prices.svdWork draw
    ((rbkiFactors_resources prices.svdWork m n l q).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem earlyGN_arithmetic (m n l p k : ℕ) :
    (earlyGNAlgorithm prices draw).BoundedBy ![m, n, l, p, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      ((n * l + m * p) * draw + (sketchWork prices.svdWork m l k + factorWork prices.svdWork m l
        p)) := by
  apply Algorithm.boundedBy_original
  exact (earlyGNFactors_budget m n l p k).localWork_le prices.svdWork draw
    ((earlyGNFactors_resources prices.svdWork m n l p k).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem earlyRSVD_arithmetic (m n l k : ℕ) :
    (earlyRSVDAlgorithm prices draw).BoundedBy ![m, n, l, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (prices.svdWork m l + gemmWork m l (min k (min m l)) + factorWork
        prices.svdWork m (min k (min m l)) (min k (min m l)))) := by
  apply Algorithm.boundedBy_original
  exact (earlyRSVDFactors_budget m n l k).localWork_le prices.svdWork draw
    ((earlyRSVDFactors_resources prices.svdWork m n l k).1)

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateGN_arithmetic (m n l p k : ℕ) :
    (lateGNAlgorithm prices draw).BoundedBy ![m, n, l, p, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      ((n * l + m * p) * draw + (factorWork prices.svdWork m l p + compressWork prices.svdWork m
        n p k)) := by
  apply Algorithm.boundedBy_original
  exact (lateGNFactors_budget m n l p k).localWork_le prices.svdWork draw
    ((lateGNFactors_resources prices.svdWork m n l p k).1.trans
      (congrArg (· + _) (generalizedNystromFactors_resources prices.svdWork m n l p).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateRSVD_arithmetic (m n l k : ℕ) :
    (lateRSVDAlgorithm prices draw).BoundedBy ![m, n, l, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork m l l + compressWork prices.svdWork m n l k)) := by
  apply Algorithm.boundedBy_original
  exact (lateRSVDFactors_budget m n l k).localWork_le prices.svdWork draw
    ((lateRSVDFactors_resources prices.svdWork m n l k).1.trans
      (congrArg (· + _) (rsvdFactors_resources prices.svdWork m n l).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateNystrom_arithmetic (n l k : ℕ) :
    (lateNystromAlgorithm prices draw).BoundedBy ![n, l, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork n l l + compressWork prices.svdWork n n l k)) := by
  apply Algorithm.boundedBy_original
  exact (lateNystromFactors_budget n l k).localWork_le prices.svdWork draw
    ((lateNystromFactors_resources prices.svdWork n l k).1.trans
      (congrArg (· + _) (nystromFactors_resources prices.svdWork n l).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateRSI_arithmetic (m n l q k : ℕ) :
    (lateRSIAlgorithm prices draw).BoundedBy ![m, n, l, q, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork m l l + compressWork prices.svdWork m n l k)) := by
  apply Algorithm.boundedBy_original
  exact (lateRSIFactors_budget m n l q k).localWork_le prices.svdWork draw
    ((lateRSIFactors_resources prices.svdWork m n l q k).1.trans
      (congrArg (· + _) (rsiFactors_resources prices.svdWork m n l q).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateNystromSI_arithmetic (n l q k : ℕ) :
    (lateNystromSIAlgorithm prices draw).BoundedBy ![n, l, q, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork n l l + compressWork prices.svdWork n n l k)) := by
  apply Algorithm.boundedBy_original
  exact (lateNystromSIFactors_budget n l q k).localWork_le prices.svdWork draw
    ((lateNystromSIFactors_resources prices.svdWork n l q k).1.trans
      (congrArg (· + _) (nystromSIFactors_resources prices.svdWork n l q).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateNystromBKI_arithmetic (n l q k : ℕ) :
    (lateNystromBKIAlgorithm prices draw).BoundedBy ![n, l, q, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork n (q * l) (q * l) + compressWork prices.svdWork
        n n (q * l) k)) := by
  apply Algorithm.boundedBy_original
  exact (lateNystromBKIFactors_budget n l q k).localWork_le prices.svdWork draw
    ((lateNystromBKIFactors_resources prices.svdWork n l q k).1.trans
      (congrArg (· + _) (nystromBKIFactors_resources prices.svdWork n l q).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateRBKI_arithmetic (m n l q k : ℕ) :
    (lateRBKIAlgorithm prices draw).BoundedBy ![m, n, l, q, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (factorWork prices.svdWork m (q * l) (q * l) + compressWork prices.svdWork
        m n (q * l) k)) := by
  apply Algorithm.boundedBy_original
  exact (lateRBKIFactors_budget m n l q k).localWork_le prices.svdWork draw
    ((lateRBKIFactors_resources prices.svdWork m n l q k).1.trans
      (congrArg (· + _) (rbkiFactors_resources prices.svdWork m n l q).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem lateRBKISum_arithmetic (m n l p r d k : ℕ) :
    (lateRBKISumAlgorithm prices draw).BoundedBy ![m, n, l, p, r, d, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      ((n * l + n * p) * draw + (factorWork prices.svdWork m (sumWidth l p r d) (sumWidth l p r
        d) + compressWork prices.svdWork m n (sumWidth l p r d) k)) := by
  apply Algorithm.boundedBy_original
  exact (lateRBKISumFactors_budget m n l p r d k).localWork_le prices.svdWork draw
    ((lateRBKISumFactors_resources prices.svdWork m n l p r d k).1.trans
      (congrArg (· + _) (rbkiSumFactors_resources prices.svdWork m n l p r d).1))

/-- The same arithmetic bound with the charge for the actual tape windows. -/
theorem earlyLateRSVD_arithmetic (m n l j k : ℕ) :
    (earlyLateRSVDAlgorithm prices draw).BoundedBy ![m, n, l, j, k]
      ((Count.lift (price prices.svdWork draw)).comp Count.original)
      (n * l * draw + (prices.svdWork m l + gemmWork m l (min j (min m l)) + factorWork
        prices.svdWork m (min j (min m l)) (min j (min m l)) + compressWork prices.svdWork m n
        (min j (min m l)) k)) := by
  apply Algorithm.boundedBy_original
  exact (earlyLateRSVDFactors_budget m n l j k).localWork_le prices.svdWork draw
    ((earlyLateRSVDFactors_resources prices.svdWork m n l j k).1.trans
      (congrArg (· + _) (earlyRSVDFactors_resources prices.svdWork m n l j).1))

end Gaussian.Certification

end NLAlib.LowRank
