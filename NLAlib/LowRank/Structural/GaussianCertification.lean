/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.FactorInputs

/-!
# Counted factor programs with tape sketches

Each program reserves a single factor pair. Late truncation allows any optimal
truncation in a tied singular subspace. Tape claims hold for each tape separately.

## Main results

* `NLAlib.LowRank.Gaussian.Certification.rsvd_checked` certifies the range projection.
* `NLAlib.LowRank.Gaussian.Certification.generalizedNystrom_checked` covers both sketches.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian.Certification

open Ops Ops.RealKernels Oracle
open scoped Matrix

variable (price : SpectralPrices) (draw : ℕ)

/-- Factor storage and matrix assumptions for `earlyGNFactors`. -/
noncomputable abbrev earlyGNInputs : Inputs ℝ 5 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => v 3) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `earlyGNFactors` with the full program budget. -/
noncomputable def earlyGNAlgorithm :
    Algorithm ((price.model earlyGNInputs (fun _ A => A)).withSamples draw)
      (earlyGNInputs.manifest ((price.model earlyGNInputs (fun _ A => A)).withSamples draw)
        ⟨earlyGNFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) + (v 0) * (v 3) ∧
          Factored t 0 (v 3)
            (earlyTruncatedGeneralizedNystrom A (block τ 0 (v 1) (v 2)) (block τ (0 + (v 1) *
              (v 2)) (v 0) (v 3)) (v 4)))) := by
  refine earlyGNInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 3)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (earlyGNFactors_writes (s := earlyGNInputs.memory v x.val.1) (z := 0)
    hs hl (v 4) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def earlyGNOracles :
    earlyGNInputs.Oracles ((price.model earlyGNInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles earlyGNInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `earlyGNFactors`. -/
theorem earlyGN_checked : earlyGNInputs.ExecutionGuarantees (earlyGNAlgorithm price draw) :=
  earlyGNInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `earlyRSVDFactors`. -/
noncomputable abbrev earlyRSVDInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => retained (v 0) (v 2) (v 3)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `earlyRSVDFactors` with the full program budget. -/
noncomputable def earlyRSVDAlgorithm :
    Algorithm ((price.model earlyRSVDInputs (fun _ A => A)).withSamples draw)
      (earlyRSVDInputs.manifest ((price.model earlyRSVDInputs (fun _ A => A)).withSamples draw)
        ⟨earlyRSVDFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          Factored t 0 (retained (v 0) (v 2) (v 3))
            (earlyTruncatedRSVD A (block τ 0 (v 1) (v 2)) (v 3)))) := by
  refine earlyRSVDInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => retained (v 0) (v 2) (v 3))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (earlyRSVDFactors_writes (s := earlyRSVDInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def earlyRSVDOracles :
    earlyRSVDInputs.Oracles ((price.model earlyRSVDInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles earlyRSVDInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `earlyRSVDFactors`. -/
theorem earlyRSVD_checked : earlyRSVDInputs.ExecutionGuarantees (earlyRSVDAlgorithm price draw) :=
  earlyRSVDInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `generalizedNystromFactors`. -/
noncomputable abbrev generalizedNystromInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => v 3) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `generalizedNystromFactors` with the full program budget. -/
noncomputable def generalizedNystromAlgorithm :
    Algorithm ((price.model generalizedNystromInputs (fun _ A => A)).withSamples draw)
      (generalizedNystromInputs.manifest ((price.model generalizedNystromInputs (fun _ A
        => A)).withSamples draw)
        ⟨generalizedNystromFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) + (v 0) * (v 3) ∧
          Factored t 0 (v 3)
            (NLAlib.generalizedNystrom A (block τ 0 (v 1) (v 2)) (block τ (0 + (v 1) * (v 2))
              (v 0) (v 3))))) := by
  refine generalizedNystromInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 3)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (generalizedNystromFactors_writes (s := generalizedNystromInputs.memory v x.val.1) (z := 0)
    hs hl (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def generalizedNystromOracles :
    generalizedNystromInputs.Oracles ((price.model generalizedNystromInputs (fun _ A
      => A)).withSamples draw) :=
  (price.oracles generalizedNystromInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `generalizedNystromFactors`. -/
theorem generalizedNystrom_checked : generalizedNystromInputs.ExecutionGuarantees
  (generalizedNystromAlgorithm price draw) :=
  generalizedNystromInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rsvdFactors`. -/
noncomputable abbrev rsvdInputs : Inputs ℝ 3 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => v 2) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rsvdFactors` with the full program budget. -/
noncomputable def rsvdAlgorithm :
    Algorithm ((price.model rsvdInputs (fun _ A => A)).withSamples draw)
      (rsvdInputs.manifest ((price.model rsvdInputs (fun _ A => A)).withSamples draw)
        ⟨rsvdFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          Factored t 0 (v 2)
            (NLAlib.rsvd A (block τ 0 (v 1) (v 2))))) := by
  refine rsvdInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rsvdFactors_writes (s := rsvdInputs.memory v x.val.1) (z := 0)
    hs hl (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rsvdOracles :
    rsvdInputs.Oracles ((price.model rsvdInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles rsvdInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `rsvdFactors`. -/
theorem rsvd_checked : rsvdInputs.ExecutionGuarantees (rsvdAlgorithm price draw) :=
  rsvdInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `nystromFactors`. -/
noncomputable abbrev nystromInputs : Inputs ℝ 2 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 0)
    (fun v => v 1) (fun _ H => H.IsHermitian) (fun _ => Matrix.isHermitian_zero)

/-- Total execution of `nystromFactors` with the full program budget. -/
noncomputable def nystromAlgorithm :
    Algorithm ((price.model nystromInputs (fun _ A => A)).withSamples draw)
      (nystromInputs.manifest ((price.model nystromInputs (fun _ A => A)).withSamples draw)
        ⟨nystromFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x
          t.pos = 0 + (v 0) * (v 1) ∧
          Factored t 0 (v 1)
            (NLAlib.nystrom A (block τ 0 (v 0) (v 1))))) := by
  refine nystromInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (nystromFactors_writes (s := nystromInputs.memory v x.val.1) (z := 0)
    (H := x.val.1) hs hl x.property.1 (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def nystromOracles :
    nystromInputs.Oracles ((price.model nystromInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles nystromInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `nystromFactors`. -/
theorem nystrom_checked : nystromInputs.ExecutionGuarantees (nystromAlgorithm price draw) :=
  nystromInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rsiFactors`. -/
noncomputable abbrev rsiInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => v 2) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rsiFactors` with the full program budget. -/
noncomputable def rsiAlgorithm :
    Algorithm ((price.model rsiInputs (fun _ A => A)).withSamples draw)
      (rsiInputs.manifest ((price.model rsiInputs (fun _ A => A)).withSamples draw)
        ⟨rsiFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          Factored t 0 (v 2)
            (NLAlib.rsvd A ((Aᴴ * A) ^ (v 3) * (block τ 0 (v 1) (v 2)))))) := by
  refine rsiInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => v 2)
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rsiFactors_writes (s := rsiInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rsiOracles :
    rsiInputs.Oracles ((price.model rsiInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles rsiInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `rsiFactors`. -/
theorem rsi_checked : rsiInputs.ExecutionGuarantees (rsiAlgorithm price draw) :=
  rsiInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `nystromSIFactors`. -/
noncomputable abbrev nystromSIInputs : Inputs ℝ 3 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 0)
    (fun v => v 1) (fun _ H => H.IsHermitian) (fun _ => Matrix.isHermitian_zero)

/-- Total execution of `nystromSIFactors` with the full program budget. -/
noncomputable def nystromSIAlgorithm :
    Algorithm ((price.model nystromSIInputs (fun _ A => A)).withSamples draw)
      (nystromSIInputs.manifest ((price.model nystromSIInputs (fun _ A => A)).withSamples draw)
        ⟨nystromSIFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x
          t.pos = 0 + (v 0) * (v 1) ∧
          Factored t 0 (v 1)
            (NLAlib.nystrom A (A ^ (v 2) * (block τ 0 (v 0) (v 1)))))) := by
  refine nystromSIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 0) (fun v => v 1)
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (nystromSIFactors_writes (s := nystromSIInputs.memory v x.val.1) (z := 0)
    (H := x.val.1) hs hl x.property.1 (v 2) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def nystromSIOracles :
    nystromSIInputs.Oracles ((price.model nystromSIInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles nystromSIInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `nystromSIFactors`. -/
theorem nystromSI_checked : nystromSIInputs.ExecutionGuarantees (nystromSIAlgorithm price draw) :=
  nystromSIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `nystromBKIFactors`. -/
noncomputable abbrev nystromBKIInputs : Inputs ℝ 3 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 0)
    (fun v => (v 2) * (v 1)) (fun _ H => H.PosSemidef) (fun _ => Matrix.PosSemidef.zero)

/-- Total execution of `nystromBKIFactors` with the full program budget. -/
noncomputable def nystromBKIAlgorithm :
    Algorithm ((price.model nystromBKIInputs (fun _ A => A)).withSamples draw)
      (nystromBKIInputs.manifest ((price.model nystromBKIInputs (fun _ A => A)).withSamples draw)
        ⟨nystromBKIFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x
          t.pos = 0 + (v 0) * (v 1) ∧
          Factored t 0 ((v 2) * (v 1))
            (NLAlib.nystromBKI A (block τ 0 (v 0) (v 1)) (v 2)))) := by
  refine nystromBKIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 0) (fun v => (v 2) * (v 1))
    (ok := (fun _ H => H.PosSemidef)) (zero := (fun _ => Matrix.PosSemidef.zero)) v x.val.1
  exact (nystromBKIFactors_writes (s := nystromBKIInputs.memory v x.val.1) (z := 0)
    (H := x.val.1) hs hl x.property.1 (v 2) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def nystromBKIOracles :
    nystromBKIInputs.Oracles ((price.model nystromBKIInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles nystromBKIInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `nystromBKIFactors`. -/
theorem nystromBKI_checked : nystromBKIInputs.ExecutionGuarantees (nystromBKIAlgorithm
  price draw) :=
  nystromBKIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rbkiSumFactors`. -/
noncomputable abbrev rbkiSumInputs : Inputs ℝ 6 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => (v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rbkiSumFactors` with the full program budget. -/
noncomputable def rbkiSumAlgorithm :
    Algorithm ((price.model rbkiSumInputs (fun _ A => A)).withSamples draw)
      (rbkiSumInputs.manifest ((price.model rbkiSumInputs (fun _ A => A)).withSamples draw)
        ⟨rbkiSumFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) + (v 1) * (v 3) ∧
          Factored t 0 ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2))
            (NLAlib.rbkiSum A (block τ 0 (v 1) (v 2)) (block τ (0 + (v 1) * (v 2)) (v 1) (v 3))
              ((v 4) + (v 5)) (v 4)))) := by
  refine rbkiSumInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => (v 4) * ((v 3) + (v 2)) + (v 5) * (v 2))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rbkiSumFactors_writes (s := rbkiSumInputs.memory v x.val.1) (z := 0)
    hs hl (v 4) (v 5) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rbkiSumOracles :
    rbkiSumInputs.Oracles ((price.model rbkiSumInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles rbkiSumInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `rbkiSumFactors`. -/
theorem rbkiSum_checked : rbkiSumInputs.ExecutionGuarantees (rbkiSumAlgorithm price draw) :=
  rbkiSumInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `rbkiFactors`. -/
noncomputable abbrev rbkiInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => (v 3) * (v 2)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `rbkiFactors` with the full program budget. -/
noncomputable def rbkiAlgorithm :
    Algorithm ((price.model rbkiInputs (fun _ A => A)).withSamples draw)
      (rbkiInputs.manifest ((price.model rbkiInputs (fun _ A => A)).withSamples draw)
        ⟨rbkiFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          Factored t 0 ((v 3) * (v 2))
            (NLAlib.rbki A (block τ 0 (v 1) (v 2)) (v 3)))) := by
  refine rbkiInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => (v 3) * (v 2))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (rbkiFactors_writes (s := rbkiInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def rbkiOracles :
    rbkiInputs.Oracles ((price.model rbkiInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles rbkiInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `rbkiFactors`. -/
theorem rbki_checked : rbkiInputs.ExecutionGuarantees (rbkiAlgorithm price draw) :=
  rbkiInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateGNFactors`. -/
noncomputable abbrev lateGNInputs : Inputs ℝ 5 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 1) (v 3) (v 4)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateGNFactors` with the full program budget. -/
noncomputable def lateGNAlgorithm :
    Algorithm ((price.model lateGNInputs (fun _ A => A)).withSamples draw)
      (lateGNInputs.manifest ((price.model lateGNInputs (fun _ A => A)).withSamples draw)
        ⟨lateGNFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) + (v 0) * (v 3) ∧
          BestFactors t 0 (capped (v 0) (v 1) (v 3) (v 4))
            (v 4) (NLAlib.generalizedNystrom A (block τ 0 (v 1) (v 2)) (block τ (0 + (v 1) *
              (v 2)) (v 0) (v 3))))) := by
  refine lateGNInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 1) (v 3) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateGNFactors_writes (s := lateGNInputs.memory v x.val.1) (z := 0)
    hs hl (v 4) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateGNOracles :
    lateGNInputs.Oracles ((price.model lateGNInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles lateGNInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateGNFactors`. -/
theorem lateGN_checked : lateGNInputs.ExecutionGuarantees (lateGNAlgorithm price draw) :=
  lateGNInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRSVDFactors`. -/
noncomputable abbrev lateRSVDInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 1) (v 2) (v 3)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateRSVDFactors` with the full program budget. -/
noncomputable def lateRSVDAlgorithm :
    Algorithm ((price.model lateRSVDInputs (fun _ A => A)).withSamples draw)
      (lateRSVDInputs.manifest ((price.model lateRSVDInputs (fun _ A => A)).withSamples draw)
        ⟨lateRSVDFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          BestFactors t 0 (capped (v 0) (v 1) (v 2) (v 3))
            (v 3) (NLAlib.rsvd A (block τ 0 (v 1) (v 2))))) := by
  refine lateRSVDInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 1) (v 2) (v 3))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRSVDFactors_writes (s := lateRSVDInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRSVDOracles :
    lateRSVDInputs.Oracles ((price.model lateRSVDInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles lateRSVDInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateRSVDFactors`. -/
theorem lateRSVD_checked : lateRSVDInputs.ExecutionGuarantees (lateRSVDAlgorithm price draw) :=
  lateRSVDInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateNystromFactors`. -/
noncomputable abbrev lateNystromInputs : Inputs ℝ 3 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 0)
    (fun v => capped (v 0) (v 0) (v 1) (v 2)) (fun _ H => H.IsHermitian) (fun _
      => Matrix.isHermitian_zero)

/-- Total execution of `lateNystromFactors` with the full program budget. -/
noncomputable def lateNystromAlgorithm :
    Algorithm ((price.model lateNystromInputs (fun _ A => A)).withSamples draw)
      (lateNystromInputs.manifest ((price.model lateNystromInputs (fun _ A => A)).withSamples draw)
        ⟨lateNystromFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x
          t.pos = 0 + (v 0) * (v 1) ∧
          BestFactors t 0 (capped (v 0) (v 0) (v 1) (v 2))
            (v 2) (NLAlib.nystrom A (block τ 0 (v 0) (v 1))))) := by
  refine lateNystromInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 0) (fun v => capped (v 0) (v 0) (v 1) (v 2))
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (lateNystromFactors_writes (s := lateNystromInputs.memory v x.val.1) (z := 0)
    (H := x.val.1) hs hl x.property.1 (v 2) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateNystromOracles :
    lateNystromInputs.Oracles ((price.model lateNystromInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles lateNystromInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateNystromFactors`. -/
theorem lateNystrom_checked : lateNystromInputs.ExecutionGuarantees (lateNystromAlgorithm
  price draw) :=
  lateNystromInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRSIFactors`. -/
noncomputable abbrev lateRSIInputs : Inputs ℝ 5 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 1) (v 2) (v 4)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateRSIFactors` with the full program budget. -/
noncomputable def lateRSIAlgorithm :
    Algorithm ((price.model lateRSIInputs (fun _ A => A)).withSamples draw)
      (lateRSIInputs.manifest ((price.model lateRSIInputs (fun _ A => A)).withSamples draw)
        ⟨lateRSIFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          BestFactors t 0 (capped (v 0) (v 1) (v 2) (v 4))
            (v 4) (NLAlib.rsvd A ((Aᴴ * A) ^ (v 3) * (block τ 0 (v 1) (v 2)))))) := by
  refine lateRSIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 1) (v 2) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRSIFactors_writes (s := lateRSIInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (v 4) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRSIOracles :
    lateRSIInputs.Oracles ((price.model lateRSIInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles lateRSIInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateRSIFactors`. -/
theorem lateRSI_checked : lateRSIInputs.ExecutionGuarantees (lateRSIAlgorithm price draw) :=
  lateRSIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateNystromSIFactors`. -/
noncomputable abbrev lateNystromSIInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 0)
    (fun v => capped (v 0) (v 0) (v 1) (v 3)) (fun _ H => H.IsHermitian) (fun _
      => Matrix.isHermitian_zero)

/-- Total execution of `lateNystromSIFactors` with the full program budget. -/
noncomputable def lateNystromSIAlgorithm :
    Algorithm ((price.model lateNystromSIInputs (fun _ A => A)).withSamples draw)
      (lateNystromSIInputs.manifest ((price.model lateNystromSIInputs (fun _ A
        => A)).withSamples draw)
        ⟨lateNystromSIFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x
          t.pos = 0 + (v 0) * (v 1) ∧
          BestFactors t 0 (capped (v 0) (v 0) (v 1) (v 3))
            (v 3) (NLAlib.nystrom A (A ^ (v 2) * (block τ 0 (v 0) (v 1)))))) := by
  refine lateNystromSIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 0) (fun v => capped (v 0) (v 0) (v 1) (v 3))
    (ok := (fun _ H => H.IsHermitian)) (zero := (fun _ => Matrix.isHermitian_zero)) v x.val.1
  exact (lateNystromSIFactors_writes (s := lateNystromSIInputs.memory v x.val.1) (z := 0)
    (H := x.val.1) hs hl x.property.1 (v 2) (v 3) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h
      => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateNystromSIOracles :
    lateNystromSIInputs.Oracles ((price.model lateNystromSIInputs (fun _ A
      => A)).withSamples draw) :=
  (price.oracles lateNystromSIInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateNystromSIFactors`. -/
theorem lateNystromSI_checked : lateNystromSIInputs.ExecutionGuarantees
  (lateNystromSIAlgorithm price draw) :=
  lateNystromSIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateNystromBKIFactors`. -/
noncomputable abbrev lateNystromBKIInputs : Inputs ℝ 4 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 0)
    (fun v => capped (v 0) (v 0) ((v 2) * (v 1)) (v 3)) (fun _ H => H.PosSemidef) (fun _
      => Matrix.PosSemidef.zero)

/-- Total execution of `lateNystromBKIFactors` with the full program budget. -/
noncomputable def lateNystromBKIAlgorithm :
    Algorithm ((price.model lateNystromBKIInputs (fun _ A => A)).withSamples draw)
      (lateNystromBKIInputs.manifest ((price.model lateNystromBKIInputs (fun _ A
        => A)).withSamples draw)
        ⟨lateNystromBKIFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 0)) ℝ := x
          t.pos = 0 + (v 0) * (v 1) ∧
          BestFactors t 0 (capped (v 0) (v 0) ((v 2) * (v 1)) (v 3))
            (v 3) (NLAlib.nystromBKI A (block τ 0 (v 0) (v 1)) (v 2)))) := by
  refine lateNystromBKIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 0) (fun v => capped (v 0) (v 0) ((v 2) * (v 1)) (v 3))
    (ok := (fun _ H => H.PosSemidef)) (zero := (fun _ => Matrix.PosSemidef.zero)) v x.val.1
  exact (lateNystromBKIFactors_writes (s := lateNystromBKIInputs.memory v x.val.1) (z := 0)
    (H := x.val.1) hs hl x.property.1 (v 2) (v 3) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h
      => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateNystromBKIOracles :
    lateNystromBKIInputs.Oracles ((price.model lateNystromBKIInputs (fun _ A
      => A)).withSamples draw) :=
  (price.oracles lateNystromBKIInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateNystromBKIFactors`. -/
theorem lateNystromBKI_checked : lateNystromBKIInputs.ExecutionGuarantees
  (lateNystromBKIAlgorithm price draw) :=
  lateNystromBKIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRBKIFactors`. -/
noncomputable abbrev lateRBKIInputs : Inputs ℝ 5 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 1) ((v 3) * (v 2)) (v 4)) (fun _ _ => True) (fun _ => trivial)

/-- Total execution of `lateRBKIFactors` with the full program budget. -/
noncomputable def lateRBKIAlgorithm :
    Algorithm ((price.model lateRBKIInputs (fun _ A => A)).withSamples draw)
      (lateRBKIInputs.manifest ((price.model lateRBKIInputs (fun _ A => A)).withSamples draw)
        ⟨lateRBKIFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          BestFactors t 0 (capped (v 0) (v 1) ((v 3) * (v 2)) (v 4))
            (v 4) (NLAlib.rbki A (block τ 0 (v 1) (v 2)) (v 3)))) := by
  refine lateRBKIInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 1) ((v 3) * (v 2)) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRBKIFactors_writes (s := lateRBKIInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (v 4) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRBKIOracles :
    lateRBKIInputs.Oracles ((price.model lateRBKIInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles lateRBKIInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateRBKIFactors`. -/
theorem lateRBKI_checked : lateRBKIInputs.ExecutionGuarantees (lateRBKIAlgorithm price draw) :=
  lateRBKIInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `lateRBKISumFactors`. -/
noncomputable abbrev lateRBKISumInputs : Inputs ℝ 7 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 1) ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (v 6)) (fun _ _
      => True) (fun _ => trivial)

/-- Total execution of `lateRBKISumFactors` with the full program budget. -/
noncomputable def lateRBKISumAlgorithm :
    Algorithm ((price.model lateRBKISumInputs (fun _ A => A)).withSamples draw)
      (lateRBKISumInputs.manifest ((price.model lateRBKISumInputs (fun _ A => A)).withSamples draw)
        ⟨lateRBKISumFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) + (v 1) * (v 3) ∧
          BestFactors t 0 (capped (v 0) (v 1) ((v 4) * ((v 3) + (v 2)) + (v 5) * (v 2)) (v 6))
            (v 6) (NLAlib.rbkiSum A (block τ 0 (v 1) (v 2)) (block τ (0 + (v 1) * (v 2)) (v 1)
              (v 3)) ((v 4) + (v 5)) (v 4)))) := by
  refine lateRBKISumInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 1) ((v 4) * ((v 3) + (v 2)) + (v 5) *
      (v 2)) (v 6))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (lateRBKISumFactors_writes (s := lateRBKISumInputs.memory v x.val.1) (z := 0)
    hs hl (v 4) (v 5) (v 6) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def lateRBKISumOracles :
    lateRBKISumInputs.Oracles ((price.model lateRBKISumInputs (fun _ A => A)).withSamples draw) :=
  (price.oracles lateRBKISumInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `lateRBKISumFactors`. -/
theorem lateRBKISum_checked : lateRBKISumInputs.ExecutionGuarantees (lateRBKISumAlgorithm
  price draw) :=
  lateRBKISumInputs.executionGuarantees _

/-- Factor storage and matrix assumptions for `earlyLateRSVDFactors`. -/
noncomputable abbrev earlyLateRSVDInputs : Inputs ℝ 5 1 :=
  FactorInputs.tape (fun v => v 0) (fun v => v 1)
    (fun v => capped (v 0) (v 1) (retained (v 0) (v 2) (v 3)) (v 4)) (fun _ _ => True) (fun _
      => trivial)

/-- Total execution of `earlyLateRSVDFactors` with the full program budget. -/
noncomputable def earlyLateRSVDAlgorithm :
    Algorithm ((price.model earlyLateRSVDInputs (fun _ A => A)).withSamples draw)
      (earlyLateRSVDInputs.manifest ((price.model earlyLateRSVDInputs (fun _ A
        => A)).withSamples draw)
        ⟨earlyLateRSVDFactors.body⟩ (fun v x τ t =>
          let A : Matrix (Fin (v 0)) (Fin (v 1)) ℝ := x
          t.pos = 0 + (v 1) * (v 2) ∧
          BestFactors t 0 (capped (v 0) (v 1) (retained (v 0) (v 2) (v 3)) (v 4))
            (v 4) (earlyTruncatedRSVD A (block τ 0 (v 1) (v 2)) (v 3)))) := by
  refine earlyLateRSVDInputs.algorithmOfWp _ _ _ ?_
  intro v _ x I hI τ
  obtain ⟨ho, hl, hs⟩ := SpectralPrices.sampled_laws hI
  have : IsBatchedOracle (I.link includeCore) x.val.1 := ho
  obtain hc := FactorInputs.tape_ready
    (fun v => v 0) (fun v => v 1) (fun v => capped (v 0) (v 1) (retained (v 0) (v 2) (v 3)) (v 4))
    (ok := (fun _ _ => True)) (zero := (fun _ => trivial)) v x.val.1
  exact (earlyLateRSVDFactors_writes (s := earlyLateRSVDInputs.memory v x.val.1) (z := 0)
    hs hl (v 3) (v 4) (by simp [Inputs.memory]) hc.ge).wp (fun _ _ h => h)

/-- The batched calls are the only access to the matrix. -/
noncomputable def earlyLateRSVDOracles :
    earlyLateRSVDInputs.Oracles ((price.model earlyLateRSVDInputs (fun _ A
      => A)).withSamples draw) :=
  (price.oracles earlyLateRSVDInputs (fun _ A => A)).withSamples draw

/-- Output, work, span and memory guarantees for `earlyLateRSVDFactors`. -/
theorem earlyLateRSVD_checked : earlyLateRSVDInputs.ExecutionGuarantees
  (earlyLateRSVDAlgorithm price draw) :=
  earlyLateRSVDInputs.executionGuarantees _

end NLAlib.LowRank.Gaussian.Certification
