/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.FactorInputs

/-!
# Counted factor programs with supplied sketches

Each program reserves a single factor pair. Late truncation allows any optimal
truncation in a tied singular subspace. The supplied sketches stay in their input slots.

## Main results

* `NLAlib.LowRank.Oracle.Certification.rsvd_checked` certifies the range projection.
* `NLAlib.LowRank.Oracle.Certification.generalizedNystrom_checked` covers both sketches.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle.Certification

open Ops Ops.RealKernels Oracle
open scoped Matrix

variable (price : SpectralPrices)

/-- Factor storage and matrix assumptions for `earlyGNFactors`. -/
noncomputable def earlyGNInputs : Inputs ℝ 5 3 :=
  FactorInputs.two (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 0) (fun v => v 3)
    (fun v => v 3) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `earlyGNFactors` with the full program budget. -/
noncomputable def earlyGNAlgorithm :
    Algorithm (price.model earlyGNInputs (fun _ A => A))
      (earlyGNInputs.manifest (price.model earlyGNInputs (fun _ A => A))
        ⟨earlyGNFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 2 (v 3)
            (earlyTruncatedGeneralizedNystrom A x.2.1 x.2.2 (v 4)))) := by
  refine earlyGNInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hp, hc⟩ := FactorInputs.two_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 0) (fun v => v 3) (fun v => v 3)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (earlyGNFactors_writes (s := earlyGNInputs.memory v x.val.1) (z := 2)
    hl (v 4) hx hp (by simp [Inputs.memory]) (by simp [Inputs.memory])
      (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def earlyGNOracles :
    earlyGNInputs.Oracles (price.model earlyGNInputs (fun _ A => A)) :=
  price.oracles earlyGNInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `earlyGNFactors`. -/
theorem earlyGN_checked : earlyGNInputs.ExecutionGuarantees (earlyGNAlgorithm price) :=
  earlyGNInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `earlyRSVDFactors`. -/
noncomputable def earlyRSVDInputs : Inputs ℝ 4 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => retained (v 0) (v 2) (v 3)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `earlyRSVDFactors` with the full program budget. -/
noncomputable def earlyRSVDAlgorithm :
    Algorithm (price.model earlyRSVDInputs (fun _ A => A))
      (earlyRSVDInputs.manifest (price.model earlyRSVDInputs (fun _ A => A))
        ⟨earlyRSVDFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 (retained (v 0) (v 2) (v 3))
            (earlyTruncatedRSVD A x.2 (v 3)))) := by
  refine earlyRSVDInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => retained (v 0) (v 2) (v 3))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (earlyRSVDFactors_writes (s := earlyRSVDInputs.memory v x.val.1) (z := 1)
    hl (v 3) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def earlyRSVDOracles :
    earlyRSVDInputs.Oracles (price.model earlyRSVDInputs (fun _ A => A)) :=
  price.oracles earlyRSVDInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `earlyRSVDFactors`. -/
theorem earlyRSVD_checked : earlyRSVDInputs.ExecutionGuarantees (earlyRSVDAlgorithm price) :=
  earlyRSVDInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `generalizedNystromFactors`. -/
noncomputable def generalizedNystromInputs : Inputs ℝ 4 3 :=
  FactorInputs.two (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 0) (fun v => v 3)
    (fun v => v 3) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `generalizedNystromFactors` with the full program budget. -/
noncomputable def generalizedNystromAlgorithm :
    Algorithm (price.model generalizedNystromInputs (fun _ A => A))
      (generalizedNystromInputs.manifest (price.model generalizedNystromInputs (fun _ A => A))
        ⟨generalizedNystromFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 2 (v 3)
            (NLAlib.generalizedNystrom A x.2.1 x.2.2))) := by
  refine generalizedNystromInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hp, hc⟩ := FactorInputs.two_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 0) (fun v => v 3) (fun v => v 3)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (generalizedNystromFactors_writes (s := generalizedNystromInputs.memory v x.val.1) (z := 2)
    hl hx hp (by simp [Inputs.memory]) (by simp [Inputs.memory]) (by simp [Inputs.memory])
      hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def generalizedNystromOracles :
    generalizedNystromInputs.Oracles (price.model generalizedNystromInputs (fun _ A => A)) :=
  price.oracles generalizedNystromInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `generalizedNystromFactors`. -/
theorem generalizedNystrom_checked : generalizedNystromInputs.ExecutionGuarantees
  (generalizedNystromAlgorithm price) :=
  generalizedNystromInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rsvdFactors`. -/
noncomputable def rsvdInputs : Inputs ℝ 3 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => v 2) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rsvdFactors` with the full program budget. -/
noncomputable def rsvdAlgorithm :
    Algorithm (price.model rsvdInputs (fun _ A => A))
      (rsvdInputs.manifest (price.model rsvdInputs (fun _ A => A))
        ⟨rsvdFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 (v 2)
            (NLAlib.rsvd A x.2))) := by
  refine rsvdInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 2)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rsvdFactors_writes (s := rsvdInputs.memory v x.val.1) (z := 1)
    hl hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rsvdOracles :
    rsvdInputs.Oracles (price.model rsvdInputs (fun _ A => A)) :=
  price.oracles rsvdInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `rsvdFactors`. -/
theorem rsvd_checked : rsvdInputs.ExecutionGuarantees (rsvdAlgorithm price) :=
  rsvdInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `nystromFactors`. -/
noncomputable def nystromInputs : Inputs ℝ 2 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (fun v => v 1) (fun _ H => H.IsHermitian) (fun _ => Matrix.isHermitian_zero)

/-- Total execution of `nystromFactors` with the full program budget. -/
noncomputable def nystromAlgorithm :
    Algorithm (price.model nystromInputs (fun _ A => A))
      (nystromInputs.manifest (price.model nystromInputs (fun _ A => A))
        ⟨nystromFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 (v 1)
            (NLAlib.nystrom A x.2))) := by
  refine nystromInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1) (fun v => v 1)
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (nystromFactors_writes (s := nystromInputs.memory v x.val.1) (z := 1)
    hl x.property.1 hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h
      => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def nystromOracles :
    nystromInputs.Oracles (price.model nystromInputs (fun _ A => A)) :=
  price.oracles nystromInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `nystromFactors`. -/
theorem nystrom_checked : nystromInputs.ExecutionGuarantees (nystromAlgorithm price) :=
  nystromInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rsiFactors`. -/
noncomputable def rsiInputs : Inputs ℝ 4 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => v 2) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rsiFactors` with the full program budget. -/
noncomputable def rsiAlgorithm :
    Algorithm (price.model rsiInputs (fun _ A => A))
      (rsiInputs.manifest (price.model rsiInputs (fun _ A => A))
        ⟨rsiFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 (v 2)
            (NLAlib.rsvd A ((Aᴴ * A) ^ (v 3) * x.2)))) := by
  refine rsiInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 2)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rsiFactors_writes (s := rsiInputs.memory v x.val.1) (z := 1)
    hl (v 3) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rsiOracles :
    rsiInputs.Oracles (price.model rsiInputs (fun _ A => A)) :=
  price.oracles rsiInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `rsiFactors`. -/
theorem rsi_checked : rsiInputs.ExecutionGuarantees (rsiAlgorithm price) :=
  rsiInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `nystromSIFactors`. -/
noncomputable def nystromSIInputs : Inputs ℝ 3 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (fun v => v 1) (fun _ H => H.IsHermitian) (fun _ => Matrix.isHermitian_zero)

/-- Total execution of `nystromSIFactors` with the full program budget. -/
noncomputable def nystromSIAlgorithm :
    Algorithm (price.model nystromSIInputs (fun _ A => A))
      (nystromSIInputs.manifest (price.model nystromSIInputs (fun _ A => A))
        ⟨nystromSIFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 (v 1)
            (NLAlib.nystrom A (A ^ (v 2) * x.2)))) := by
  refine nystromSIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1) (fun v => v 1)
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (nystromSIFactors_writes (s := nystromSIInputs.memory v x.val.1) (z := 1)
    hl x.property.1 (v 2) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp
      (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def nystromSIOracles :
    nystromSIInputs.Oracles (price.model nystromSIInputs (fun _ A => A)) :=
  price.oracles nystromSIInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `nystromSIFactors`. -/
theorem nystromSI_checked : nystromSIInputs.ExecutionGuarantees (nystromSIAlgorithm price) :=
  nystromSIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `nystromBKIFactors`. -/
noncomputable def nystromBKIInputs : Inputs ℝ 3 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (fun v => (v 2) * (v 1)) (fun _ H => H.PosSemidef) (fun _ => Matrix.PosSemidef.zero)

/-- Total execution of `nystromBKIFactors` with the full program budget. -/
noncomputable def nystromBKIAlgorithm :
    Algorithm (price.model nystromBKIInputs (fun _ A => A))
      (nystromBKIInputs.manifest (price.model nystromBKIInputs (fun _ A => A))
        ⟨nystromBKIFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 ((v 2) * (v 1))
            (NLAlib.nystromBKI A x.2 (v 2)))) := by
  refine nystromBKIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1) (fun v => (v 2) * (v 1))
    (ok := (fun _ H => H.PosSemidef)) (zero := (fun _ => Matrix.PosSemidef.zero)) v x.val.1
  exact (nystromBKIFactors_writes (s := nystromBKIInputs.memory v x.val.1) (z := 1)
    hl x.property.1 (v 2) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp
      (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def nystromBKIOracles :
    nystromBKIInputs.Oracles (price.model nystromBKIInputs (fun _ A => A)) :=
  price.oracles nystromBKIInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `nystromBKIFactors`. -/
theorem nystromBKI_checked : nystromBKIInputs.ExecutionGuarantees (nystromBKIAlgorithm price) :=
  nystromBKIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rbkiSumFactors`. -/
noncomputable def rbkiSumInputs : Inputs ℝ 6 3 :=
  FactorInputs.two (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 1) (fun v => v 3)
    (fun v => (v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rbkiSumFactors` with the full program budget. -/
noncomputable def rbkiSumAlgorithm :
    Algorithm (price.model rbkiSumInputs (fun _ A => A))
      (rbkiSumInputs.manifest (price.model rbkiSumInputs (fun _ A => A))
        ⟨rbkiSumFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 2 ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2))
            (NLAlib.rbkiSum A x.2.1 x.2.2 ((v 4) + (v 5)) (v 4)))) := by
  refine rbkiSumInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hp, hc⟩ := FactorInputs.two_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 1) (fun v => v 3) (fun v => (v 4) *
      ((v 3) + (v 2)) + (v 5) * (v 2))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rbkiSumFactors_writes (s := rbkiSumInputs.memory v x.val.1) (z := 2)
    hl (v 4) (v 5) hx hp (by simp [Inputs.memory]) (by simp [Inputs.memory])
      (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rbkiSumOracles :
    rbkiSumInputs.Oracles (price.model rbkiSumInputs (fun _ A => A)) :=
  price.oracles rbkiSumInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `rbkiSumFactors`. -/
theorem rbkiSum_checked : rbkiSumInputs.ExecutionGuarantees (rbkiSumAlgorithm price) :=
  rbkiSumInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rbkiFactors`. -/
noncomputable def rbkiInputs : Inputs ℝ 4 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => (v 3) * (v 2)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rbkiFactors` with the full program budget. -/
noncomputable def rbkiAlgorithm :
    Algorithm (price.model rbkiInputs (fun _ A => A))
      (rbkiInputs.manifest (price.model rbkiInputs (fun _ A => A))
        ⟨rbkiFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          Factored t 1 ((v 3) * (v 2))
            (NLAlib.rbki A x.2 (v 3)))) := by
  refine rbkiInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => (v 3) * (v 2))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rbkiFactors_writes (s := rbkiInputs.memory v x.val.1) (z := 1)
    hl (v 3) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rbkiOracles :
    rbkiInputs.Oracles (price.model rbkiInputs (fun _ A => A)) :=
  price.oracles rbkiInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `rbkiFactors`. -/
theorem rbki_checked : rbkiInputs.ExecutionGuarantees (rbkiAlgorithm price) :=
  rbkiInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateGNFactors`. -/
noncomputable def lateGNInputs : Inputs ℝ 5 3 :=
  FactorInputs.two (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 0) (fun v => v 3)
    (fun v => capped (v 0) (v 1) (v 3) (v 4)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateGNFactors` with the full program budget. -/
noncomputable def lateGNAlgorithm :
    Algorithm (price.model lateGNInputs (fun _ A => A))
      (lateGNInputs.manifest (price.model lateGNInputs (fun _ A => A))
        ⟨lateGNFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 2 (capped (v 0) (v 1) (v 3) (v 4))
            (v 4) (NLAlib.generalizedNystrom A x.2.1 x.2.2))) := by
  refine lateGNInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hp, hc⟩ := FactorInputs.two_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 0) (fun v => v 3) (fun v => capped
      (v 0) (v 1) (v 3) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateGNFactors_writes (s := lateGNInputs.memory v x.val.1) (z := 2)
    hl (v 4) hx hp (by simp [Inputs.memory]) (by simp [Inputs.memory])
      (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateGNOracles :
    lateGNInputs.Oracles (price.model lateGNInputs (fun _ A => A)) :=
  price.oracles lateGNInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateGNFactors`. -/
theorem lateGN_checked : lateGNInputs.ExecutionGuarantees (lateGNAlgorithm price) :=
  lateGNInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRSVDFactors`. -/
noncomputable def lateRSVDInputs : Inputs ℝ 4 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => capped (v 0) (v 1) (v 2) (v 3)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateRSVDFactors` with the full program budget. -/
noncomputable def lateRSVDAlgorithm :
    Algorithm (price.model lateRSVDInputs (fun _ A => A))
      (lateRSVDInputs.manifest (price.model lateRSVDInputs (fun _ A => A))
        ⟨lateRSVDFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 1) (v 2) (v 3))
            (v 3) (NLAlib.rsvd A x.2))) := by
  refine lateRSVDInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => capped (v 0) (v 1) (v 2) (v 3))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRSVDFactors_writes (s := lateRSVDInputs.memory v x.val.1) (z := 1)
    hl (v 3) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRSVDOracles :
    lateRSVDInputs.Oracles (price.model lateRSVDInputs (fun _ A => A)) :=
  price.oracles lateRSVDInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateRSVDFactors`. -/
theorem lateRSVD_checked : lateRSVDInputs.ExecutionGuarantees (lateRSVDAlgorithm price) :=
  lateRSVDInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateNystromFactors`. -/
noncomputable def lateNystromInputs : Inputs ℝ 3 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 0) (v 1) (v 2)) (fun _ H => H.IsHermitian) (fun _
      => Matrix.isHermitian_zero)

/-- Total execution of `lateNystromFactors` with the full program budget. -/
noncomputable def lateNystromAlgorithm :
    Algorithm (price.model lateNystromInputs (fun _ A => A))
      (lateNystromInputs.manifest (price.model lateNystromInputs (fun _ A => A))
        ⟨lateNystromFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 0) (v 1) (v 2))
            (v 2) (NLAlib.nystrom A x.2))) := by
  refine lateNystromInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 0) (v 1) (v 2))
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (lateNystromFactors_writes (s := lateNystromInputs.memory v x.val.1) (z := 1)
    hl x.property.1 (v 2) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp
      (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateNystromOracles :
    lateNystromInputs.Oracles (price.model lateNystromInputs (fun _ A => A)) :=
  price.oracles lateNystromInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateNystromFactors`. -/
theorem lateNystrom_checked : lateNystromInputs.ExecutionGuarantees (lateNystromAlgorithm price) :=
  lateNystromInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRSIFactors`. -/
noncomputable def lateRSIInputs : Inputs ℝ 5 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => capped (v 0) (v 1) (v 2) (v 4)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateRSIFactors` with the full program budget. -/
noncomputable def lateRSIAlgorithm :
    Algorithm (price.model lateRSIInputs (fun _ A => A))
      (lateRSIInputs.manifest (price.model lateRSIInputs (fun _ A => A))
        ⟨lateRSIFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 1) (v 2) (v 4))
            (v 4) (NLAlib.rsvd A ((Aᴴ * A) ^ (v 3) * x.2)))) := by
  refine lateRSIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => capped (v 0) (v 1) (v 2) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRSIFactors_writes (s := lateRSIInputs.memory v x.val.1) (z := 1)
    hl (v 3) (v 4) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRSIOracles :
    lateRSIInputs.Oracles (price.model lateRSIInputs (fun _ A => A)) :=
  price.oracles lateRSIInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateRSIFactors`. -/
theorem lateRSI_checked : lateRSIInputs.ExecutionGuarantees (lateRSIAlgorithm price) :=
  lateRSIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateNystromSIFactors`. -/
noncomputable def lateNystromSIInputs : Inputs ℝ 4 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 0) (v 1) (v 3)) (fun _ H => H.IsHermitian) (fun _
      => Matrix.isHermitian_zero)

/-- Total execution of `lateNystromSIFactors` with the full program budget. -/
noncomputable def lateNystromSIAlgorithm :
    Algorithm (price.model lateNystromSIInputs (fun _ A => A))
      (lateNystromSIInputs.manifest (price.model lateNystromSIInputs (fun _ A => A))
        ⟨lateNystromSIFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 0) (v 1) (v 3))
            (v 3) (NLAlib.nystrom A (A ^ (v 2) * x.2)))) := by
  refine lateNystromSIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 0) (v 1) (v 3))
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (lateNystromSIFactors_writes (s := lateNystromSIInputs.memory v x.val.1) (z := 1)
    hl x.property.1 (v 2) (v 3) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp
      (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateNystromSIOracles :
    lateNystromSIInputs.Oracles (price.model lateNystromSIInputs (fun _ A => A)) :=
  price.oracles lateNystromSIInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateNystromSIFactors`. -/
theorem lateNystromSI_checked : lateNystromSIInputs.ExecutionGuarantees
  (lateNystromSIAlgorithm price) :=
  lateNystromSIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateNystromBKIFactors`. -/
noncomputable def lateNystromBKIInputs : Inputs ℝ 4 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 0) ((v 2) * (v 1)) (v 3)) (fun _ H => H.PosSemidef) (fun _
      => Matrix.PosSemidef.zero)

/-- Total execution of `lateNystromBKIFactors` with the full program budget. -/
noncomputable def lateNystromBKIAlgorithm :
    Algorithm (price.model lateNystromBKIInputs (fun _ A => A))
      (lateNystromBKIInputs.manifest (price.model lateNystromBKIInputs (fun _ A => A))
        ⟨lateNystromBKIFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 0) ((v 2) * (v 1)) (v 3))
            (v 3) (NLAlib.nystromBKI A x.2 (v 2)))) := by
  refine lateNystromBKIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 0) ((v 2) * (v 1)) (v 3))
    (ok := (fun _ H => H.PosSemidef)) (zero := (fun _ => Matrix.PosSemidef.zero)) v x.val.1
  exact (lateNystromBKIFactors_writes (s := lateNystromBKIInputs.memory v x.val.1) (z := 1)
    hl x.property.1 (v 2) (v 3) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp
      (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateNystromBKIOracles :
    lateNystromBKIInputs.Oracles (price.model lateNystromBKIInputs (fun _ A => A)) :=
  price.oracles lateNystromBKIInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateNystromBKIFactors`. -/
theorem lateNystromBKI_checked : lateNystromBKIInputs.ExecutionGuarantees
  (lateNystromBKIAlgorithm price) :=
  lateNystromBKIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRBKIFactors`. -/
noncomputable def lateRBKIInputs : Inputs ℝ 5 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => capped (v 0) (v 1) ((v 3) * (v 2)) (v 4)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateRBKIFactors` with the full program budget. -/
noncomputable def lateRBKIAlgorithm :
    Algorithm (price.model lateRBKIInputs (fun _ A => A))
      (lateRBKIInputs.manifest (price.model lateRBKIInputs (fun _ A => A))
        ⟨lateRBKIFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 1) ((v 3) * (v 2)) (v 4))
            (v 4) (NLAlib.rbki A x.2 (v 3)))) := by
  refine lateRBKIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => capped (v 0) (v 1) ((v 3) * (v 2)) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRBKIFactors_writes (s := lateRBKIInputs.memory v x.val.1) (z := 1)
    hl (v 3) (v 4) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRBKIOracles :
    lateRBKIInputs.Oracles (price.model lateRBKIInputs (fun _ A => A)) :=
  price.oracles lateRBKIInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateRBKIFactors`. -/
theorem lateRBKI_checked : lateRBKIInputs.ExecutionGuarantees (lateRBKIAlgorithm price) :=
  lateRBKIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRBKISumFactors`. -/
noncomputable def lateRBKISumInputs : Inputs ℝ 7 3 :=
  FactorInputs.two (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 1) (fun v => v 3)
    (fun v => capped (v 0) (v 1) ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (v 6)) (fun _ _
      => True) (fun _ => trivial)

/-- Total execution of `lateRBKISumFactors` with the full program budget. -/
noncomputable def lateRBKISumAlgorithm :
    Algorithm (price.model lateRBKISumInputs (fun _ A => A))
      (lateRBKISumInputs.manifest (price.model lateRBKISumInputs (fun _ A => A))
        ⟨lateRBKISumFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 2 (capped (v 0) (v 1) ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (v 6))
            (v 6) (NLAlib.rbkiSum A x.2.1 x.2.2 ((v 4) + (v 5)) (v 4)))) := by
  refine lateRBKISumInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hp, hc⟩ := FactorInputs.two_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => v 1) (fun v => v 3) (fun v => capped
      (v 0) (v 1) ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (v 6))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRBKISumFactors_writes (s := lateRBKISumInputs.memory v x.val.1) (z := 2)
    hl (v 4) (v 5) (v 6) hx hp (by simp [Inputs.memory]) (by simp [Inputs.memory])
      (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRBKISumOracles :
    lateRBKISumInputs.Oracles (price.model lateRBKISumInputs (fun _ A => A)) :=
  price.oracles lateRBKISumInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `lateRBKISumFactors`. -/
theorem lateRBKISum_checked : lateRBKISumInputs.ExecutionGuarantees (lateRBKISumAlgorithm price) :=
  lateRBKISumInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `earlyLateRSVDFactors`. -/
noncomputable def earlyLateRSVDInputs : Inputs ℝ 5 2 :=
  FactorInputs.one (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (fun v => capped (v 0) (v 1) (retained (v 0) (v 2) (v 3)) (v 4)) (fun _ _ => True) (fun _
      => trivial)

/-- Total execution of `earlyLateRSVDFactors` with the full program budget. -/
noncomputable def earlyLateRSVDAlgorithm :
    Algorithm (price.model earlyLateRSVDInputs (fun _ A => A))
      (earlyLateRSVDInputs.manifest (price.model earlyLateRSVDInputs (fun _ A => A))
        ⟨earlyLateRSVDFactors.body⟩ (fun v x _ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x.1
          t.pos = 0 ∧
          BestFactors t 1 (capped (v 0) (v 1) (retained (v 0) (v 2) (v 3)) (v 4))
            (v 4) (earlyTruncatedRSVD A x.2 (v 3)))) := by
  refine earlyLateRSVDInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, _⟩ := SpectralPrices.laws hI
  have : IsBatchedOracle I x.val.1.1 := ho
  obtain ⟨hx, hc⟩ := FactorInputs.one_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2) (fun v => capped (v 0) (v 1) (retained (v 0)
      (v 2) (v 3)) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (earlyLateRSVDFactors_writes (s := earlyLateRSVDInputs.memory v x.val.1) (z := 1)
    hl (v 3) (v 4) hx (by simp [Inputs.memory]) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def earlyLateRSVDOracles :
    earlyLateRSVDInputs.Oracles (price.model earlyLateRSVDInputs (fun _ A => A)) :=
  price.oracles earlyLateRSVDInputs (fun _ A => A)

/-- Output, work, span and memory guarantees for `earlyLateRSVDFactors`. -/
theorem earlyLateRSVD_checked : earlyLateRSVDInputs.ExecutionGuarantees
  (earlyLateRSVDAlgorithm price) :=
  earlyLateRSVDInputs.executionGuarantees _

end NLAlib.LowRank.Oracle.Certification
