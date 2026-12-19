/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Estimation.Trace.HutchPlusPlus.Oracle
public import NLAlib.Ops.Profiles.ElementaryTape
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Manifest
public import NLAlib.Ops.Profiles.BlasBatches

/-!
# Hutch++ with two batched products

The certificate uses the full tree manifest with the caller's vector and batch prices.
The matrix is absent from the initial buffers.

## Main results

* `NLAlib.HutchPlusPlus.Oracle.Certification.run_checked`
  includes execution, output and resource guarantees.
-/

@[expose] public section

namespace NLAlib.HutchPlusPlus.Oracle.Certification

open Ops RealKernels

/-- Empty data port for the generic product routine and one result cell. -/
def inputs (stream : ℕ) : (estimate stream).Domain ℝ 3 2 where
  valid _ := True
  In d := Matrix (Fin (d 0)) (Fin (d 0)) ℝ
  accepts _ _ := True
  slot _ := ![.stored (Codec.words 0) (fun _ => ⟨[], rfl⟩), .blank 1]
  Unstored d := Matrix (Fin (d 0)) (Fin (d 0)) ℝ
  unstored _ := id
  faithful _ _ _ h _ := h
  admitted := ⟨0, trivial⟩
  inhabited _ _ := ⟨0, trivial⟩
  fits := by domain_fits

variable (p : BlasBatches.Prices) (draw stream : ℕ)

/-- The existing index and tape kernels are local. -/
noncomputable def family : Family (RCLikeBlas.Operation ⊕ (SampleOp ⊕ IndexOp)) :=
  (BlasBatches.family p).sum
    (({ ElementaryTape.tapeReads with work := fun _ _ => draw } : Family SampleOp).sum
      (ElementaryTape.indices RCLikeBlas.machine))

/-- Both products use the same square input. -/
noncomputable def model : AccessModel Operation CmpTst (inputs stream).problem :=
  (family p draw).oracleModel (inputs stream).toInputs (fun _ A => A) p.work p.scratch

instance confined : (model p draw stream).Confined := by
  unfold model Family.oracleModel
  infer_instance

/-- The estimator on the two actual tape windows. -/
noncomputable def algorithm :
    Algorithm (model p draw stream) ((inputs stream).manifest (model p draw stream)
      (fun d A => specWith (· = d 0) stream (hidden A))) := by
  refine (inputs stream).algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I h
    have : IsBatchedOracle I x.val.1 := ⟨fun o => h.1 (.inr o)⟩
    exact estimate_meets x.val.1 (fun o => h.1 (Has.inj o)) (fun o => h.1 (Has.inj o))
      (Functional.isCmpWithAdm h) (fun s => h.1 (Has.inj (SampleOp.draw s)))
      (h.1 (Has.inj IndexOp.toScalar)) stream
  · intro d _ x _ τ
    exact rfl

/-- Neither the dimension conversion nor the tape reads inspect the matrix. -/
noncomputable def access : (inputs stream).Oracles (model p draw stream) :=
  (family p draw).oracles (inputs stream).toInputs (fun _ A => A) p.work p.scratch

/-- Total execution at every size. -/
theorem run_checked : (inputs stream).ExecutionGuarantees (algorithm p draw stream) :=
  (inputs stream).executionGuarantees _

end NLAlib.HutchPlusPlus.Oracle.Certification
