/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Gaussian.OracleLaw

/-!
# Gaussian interpretation of the returned factors

The random matrices below are the actual tape windows in the execution proofs.
The same sample space carries the stored product and the mathematical approximation.
This permits pointwise substitution in error bounds. At a late truncation the conclusion
is a best approximation, so the argument does not assume a particular tie breaking rule.

## Main results

* `NLAlib.LowRank.Gaussian.rsvdFactors_gaussian` identifies the stored projection.
* `NLAlib.LowRank.Gaussian.rbkiSumFactors_gaussian` gives independent Krylov starts.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian

open Ops Ops.RealKernels Oracle MeasureTheory ProbabilityTheory
open scoped Matrix

variable {m n l p z : ℕ} {s : Mem ℝ} {I : Interp Operation CmpTst ℝ}
  {A : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
  {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {law : ℕ → Measure ℝ} {ξ : Ω → Tape ℝ}

/-- With independent Gaussian starts, the product equals the matrix
$\mathsf{earlyTruncatedGeneralizedNystrom}(\mathbf{A},\mathbf{X},\mathbf{P},k)$. -/
theorem earlyGNFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * p + p * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ)
      (P : Ω → Matrix (Fin m) (Fin p) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      HasLaw P (gaussianMatrix (Fin m) (Fin p)) μ ∧ IndepFun X P μ ∧
      ∀ ω, result earlyGNFactors I s z m n p
        [m, n, l, p, k] (ξ ω) =
        earlyTruncatedGeneralizedNystrom A (X ω) (P ω) k := by
  refine ⟨fun ω => block (ξ ω) s.pos n l,
    fun ω => block (ξ ω) (s.pos + n * l) m p,
    hasLaw_block ht hg _ _ _, hasLaw_block ht hg _ _ _, indepFun_blocks ht _ _ _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (earlyGNFactors_writes (τ := ξ ω) hS h k hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{earlyTruncatedRSVD}(\mathbf{A},\mathbf{X},k)$. -/
theorem earlyRSVDFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (retained m l k) + (retained m l k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result earlyRSVDFactors I s z m n (retained m l k)
        [m, n, l, k] (ξ ω) =
        earlyTruncatedRSVD A (X ω) k := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (earlyRSVDFactors_writes (τ := ξ ω) hS h k hz hc)

/-- With independent Gaussian starts, the product equals the matrix
$\mathsf{generalizedNystrom}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem generalizedNystromFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * p + p * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ)
      (P : Ω → Matrix (Fin m) (Fin p) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      HasLaw P (gaussianMatrix (Fin m) (Fin p)) μ ∧ IndepFun X P μ ∧
      ∀ ω, result generalizedNystromFactors I s z m n p
        [m, n, l, p] (ξ ω) =
        NLAlib.generalizedNystrom A (X ω) (P ω) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l,
    fun ω => block (ξ ω) (s.pos + n * l) m p,
    hasLaw_block ht hg _ _ _, hasLaw_block ht hg _ _ _, indepFun_blocks ht _ _ _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (generalizedNystromFactors_writes (τ := ξ ω) hS h hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem rsvdFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result rsvdFactors I s z m n l
        [m, n, l] (ξ ω) =
        NLAlib.rsvd A (X ω) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (rsvdFactors_writes (τ := ξ ω) hS h hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem nystromFactors_gaussian [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result nystromFactors I s z n n l
        [n, l] (ξ ω) =
        NLAlib.nystrom H (X ω) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (nystromFactors_writes (τ := ξ ω) hS h hH hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem rsiFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result rsiFactors I s z m n l
        [m, n, l, q] (ξ ω) =
        NLAlib.rsvd A ((Aᴴ * A) ^ q * (X ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (rsiFactors_writes (τ := ξ ω) hS h q hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem nystromSIFactors_gaussian [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result nystromSIFactors I s z n n l
        [n, l, q] (ξ ω) =
        NLAlib.nystrom H (H ^ q * (X ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (nystromSIFactors_writes (τ := ξ ω) hS h hH q hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem nystromBKIFactors_gaussian [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (q * l) + (q * l) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result nystromBKIFactors I s z n n (q * l)
        [n, l, q] (ξ ω) =
        NLAlib.nystromBKI H (X ω) q := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (nystromBKIFactors_writes (τ := ξ ω) hS h hH q hz hc)

/-- With independent Gaussian starts, the product equals the matrix
$\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem rbkiSumFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ)
      (Z : Ω → Matrix (Fin n) (Fin p) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      HasLaw Z (gaussianMatrix (Fin n) (Fin p)) μ ∧ IndepFun X Z μ ∧
      ∀ ω, result rbkiSumFactors I s z m n (r * (p + l) + d * l)
        [m, n, l, p, r, d] (ξ ω) =
        NLAlib.rbkiSum A (X ω) (Z ω) (r + d) r := by
  refine ⟨fun ω => block (ξ ω) s.pos n l,
    fun ω => block (ξ ω) (s.pos + n * l) n p,
    hasLaw_block ht hg _ _ _, hasLaw_block ht hg _ _ _, indepFun_blocks ht _ _ _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (rbkiSumFactors_writes (τ := ξ ω) hS h r d hz hc)

/-- With a Gaussian start, the product equals the matrix
$\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem rbkiFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (q * l) + (q * l) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, result rbkiFactors I s z m n (q * l)
        [m, n, l, q] (ξ ω) =
        NLAlib.rbki A (X ω) q := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact result_of_writes
    (rbkiFactors_writes (τ := ξ ω) hS h q hz hc)

/-- With independent Gaussian starts, the product equals a best rank-$k$ approximation to
$\mathsf{generalizedNystrom}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem lateGNFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n p k) + (capped m n p k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ)
      (P : Ω → Matrix (Fin m) (Fin p) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      HasLaw P (gaussianMatrix (Fin m) (Fin p)) μ ∧ IndepFun X P μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.generalizedNystrom A (X ω) (P ω)) k
        (result lateGNFactors I s z m n (capped m n p k)
        [m, n, l, p, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l,
    fun ω => block (ξ ω) (s.pos + n * l) m p,
    hasLaw_block ht hg _ _ _, hasLaw_block ht hg _ _ _, indepFun_blocks ht _ _ _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateGNFactors_writes (τ := ξ ω) hS h k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem lateRSVDFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.rsvd A (X ω)) k
        (result lateRSVDFactors I s z m n (capped m n l k)
        [m, n, l, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateRSVDFactors_writes (τ := ξ ω) hS h k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem lateNystromFactors_gaussian [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian) (k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (capped n n l k) + (capped n n l k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.nystrom H (X ω)) k
        (result lateNystromFactors I s z n n (capped n n l k)
        [n, l, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateNystromFactors_writes (τ := ξ ω) hS h hH k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem lateRSIFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.rsvd A ((Aᴴ * A) ^ q * (X ω))) k
        (result lateRSIFactors I s z m n (capped m n l k)
        [m, n, l, q, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateRSIFactors_writes (τ := ξ ω) hS h q k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem lateNystromSIFactors_gaussian [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (capped n n l k) + (capped n n l k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.nystrom H (H ^ q * (X ω))) k
        (result lateNystromSIFactors I s z n n (capped n n l k)
        [n, l, q, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateNystromSIFactors_writes (τ := ξ ω) hS h hH q k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem lateNystromBKIFactors_gaussian [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : n * (capped n n (q * l) k) + (capped n n (q * l) k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.nystromBKI H (X ω) q) k
        (result lateNystromBKIFactors I s z n n (capped n n (q * l) k)
        [n, l, q, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateNystromBKIFactors_writes (τ := ξ ω) hS h hH q k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem lateRBKIFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (q * l) k) + (capped m n (q * l) k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.rbki A (X ω) q) k
        (result lateRBKIFactors I s z m n (capped m n (q * l) k)
        [m, n, l, q, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateRBKIFactors_writes (τ := ξ ω) hS h q k hz hc)

/-- With independent Gaussian starts, the product equals a best rank-$k$ approximation to
$\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem lateRBKISumFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (r * (p + l) + d * l) k) +
        (capped m n (r * (p + l) + d * l) k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ)
      (Z : Ω → Matrix (Fin n) (Fin p) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      HasLaw Z (gaussianMatrix (Fin n) (Fin p)) μ ∧ IndepFun X Z μ ∧
      ∀ ω, IsBestRankApprox (NLAlib.rbkiSum A (X ω) (Z ω) (r + d) r) k
        (result lateRBKISumFactors I s z m n (capped m n (r * (p + l) + d * l) k)
        [m, n, l, p, r, d, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l,
    fun ω => block (ξ ω) (s.pos + n * l) n p,
    hasLaw_block ht hg _ _ _, hasLaw_block ht hg _ _ _, indepFun_blocks ht _ _ _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (lateRBKISumFactors_writes (τ := ξ ω) hS h r d k hz hc)

/-- With a Gaussian start, the product equals a best rank-$k$ approximation to
$\mathsf{earlyTruncatedRSVD}(\mathbf{A},\mathbf{X},j)$. -/
theorem earlyLateRSVDFactors_gaussian [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (j k : ℕ)
    (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (hz : z < s.store.length)
    (hc : m * (capped m n (retained m l j) k) +
        (capped m n (retained m l j) k) * n ≤ s.store.len z) :
    ∃ (X : Ω → Matrix (Fin n) (Fin l) ℝ),
      HasLaw X (gaussianMatrix (Fin n) (Fin l)) μ ∧
      ∀ ω, IsBestRankApprox (earlyTruncatedRSVD A (X ω) j) k
        (result earlyLateRSVDFactors I s z m n (capped m n (retained m l j) k)
        [m, n, l, j, k] (ξ ω)) := by
  refine ⟨fun ω => block (ξ ω) s.pos n l, hasLaw_block ht hg _ _ _, ?_⟩
  intro ω
  exact best_result_of_writes
    (earlyLateRSVDFactors_writes (τ := ξ ω) hS h j k hz hc)

end NLAlib.LowRank.Gaussian
