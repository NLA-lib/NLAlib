/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Arnoldi.Oracle
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Manifest
public import NLAlib.Ops.Profiles.BlasBatches

/-!
# Exact Arnoldi with a batched BLAS oracle

The certificate uses the full tree manifest with the caller's vector and batch prices.
The matrix is absent from the initial buffers.

## Main results

* `NLAlib.Krylov.Arnoldi.Certification.run_checked`
  includes execution, output and resource guarantees.
-/

@[expose] public section

namespace NLAlib.Krylov.Arnoldi.Certification

open Ops BlasBatches

/-- A start vector and separate basis and image buffers. -/
def inputs : (basis (Op := Operation)).Domain ℝ 2 3 where
  valid _ := True
  In d := Matrix (Fin (d 0)) (Fin (d 0)) ℝ × (Fin (d 0) → ℝ)
  accepts _ _ := True
  slot d := ![.stored (Codec.vector (d 0)) Prod.snd, .blank ((d 1 + 1) * d 0),
    .blank (d 1 * d 0)]
  Unstored d := Matrix (Fin (d 0)) (Fin (d 0)) ℝ
  unstored _ := Prod.fst
  faithful d _ _ hu h := Prod.ext hu ((Codec.vector (d 0)).encode_injective (Option.some.inj (h 0)))
  admitted := ⟨0, trivial⟩
  inhabited _ _ := ⟨(0, 0), trivial⟩
  fits := by domain_fits

variable (p : Prices)

/-- Full basis and its images, including zero columns after breakdown. -/
noncomputable def algorithm :
    Algorithm (model p inputs.toInputs (fun _ A => A))
      (inputs.manifest (model p inputs.toInputs (fun _ A => A)) (fun _ x => basisSpec x.1)) := by
  refine inputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I h
    obtain ⟨ho, hs, hb, hc⟩ := laws h
    have : IsBatchedOracle I x.val.1.1 := ho
    exact basis_meets hs hb hc
  · intro d _ x _ τ
    exact rfl

/-- Only the three batch instructions can depend on the operator. -/
noncomputable def access : inputs.Oracles (model p inputs.toInputs (fun _ A => A)) :=
  oracles p inputs.toInputs (fun _ A => A)

/-- Total execution at every size. -/
theorem run_checked : inputs.ExecutionGuarantees (algorithm p) :=
  inputs.executionGuarantees _

end NLAlib.Krylov.Arnoldi.Certification
