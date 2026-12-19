/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.BlockExecution
public import NLAlib.Krylov.Oracle.Execution
public import NLAlib.Krylov.Oracle.LSMR
public import NLAlib.Krylov.Oracle.LSQR
public import NLAlib.Krylov.Oracle.MINRES
public import NLAlib.Matrix.Factorizations.SpectralModel
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Manifest

/-!
# Counted Krylov solvers with a hidden real matrix

The public slots distinguish the right-hand side from the unstored operator.
The routine specifications apply even at breakdown. The program budget includes
all local kernels, control, passes and memory at the supplied prices.

## Main results

* `NLAlib.Krylov.OracleSolvers.Certification.arnoldi_checked` certifies the retained basis.
* `NLAlib.Krylov.OracleSolvers.Certification.gmres_checked` certifies the projected solve.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Certification

open Ops Ops.RealKernels

local notation "Core" => DenseSpectralOracleOp
/-- A rectangular matrix of real cells. -/
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- One supplied right-hand side and a distinct output buffer. The hidden matrix
is the only part of the input absent from the initial memory. -/
def system {r : ℕ} (m n z : (Fin r → ℕ) → ℕ)
    {B : (Fin r → ℕ) → Type} [∀ d, Inhabited (B d)]
    (codec : (d : Fin r → ℕ) → Codec ℝ (B d)) : Inputs ℝ r 2 where
  valid _ := True
  In d := Mat (m d) (n d) × B d
  accepts _ _ := True
  slot d := ![.stored (codec d) Prod.snd, .blank (z d)]
  Unstored d := Mat (m d) (n d)
  unstored _ := Prod.fst
  faithful d _ _ hu h := Prod.ext hu ((codec d).encode_injective (Option.some.inj (h 0)))
  admitted := ⟨0, trivial⟩
  inhabited _ _ := ⟨(0, default), trivial⟩

variable (p : SpectralPrices)

/-- Buffer layout for zero-start GMRES. -/
noncomputable def gmresInputs : Arnoldi.gmres.Domain ℝ 2 2 where
  toInputs := system (fun d => d 0) (fun d => d 0)
    (fun d => d 0) (fun d => Codec.vector (d 0))
  fits := by domain_fits

/-- Counted execution of zero-start GMRES under the exact spectral oracle contracts. -/
noncomputable def gmresAlgorithm :
    Algorithm (p.model gmresInputs.toInputs (fun _ A => A))
      (gmresInputs.manifest (p.model gmresInputs.toInputs (fun _ A => A))
        (fun _ x => Arnoldi.gmresSpec x.1)) := by
  refine gmresInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact Arnoldi.gmres_meets hl hB.blas
  · intro d _ x _ τ
    exact rfl

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def gmresOracles :
    gmresInputs.Oracles (p.model gmresInputs.toInputs (fun _ A => A)) :=
  p.oracles gmresInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for zero-start GMRES. -/
theorem gmres_checked : gmresInputs.ExecutionGuarantees (gmresAlgorithm p) :=
  gmresInputs.executionGuarantees _

/-- Buffer layout for Arnoldi with retained images. -/
noncomputable def arnoldiInputs : (Arnoldi.basis (Op := Core)).Domain ℝ 2 3 where
  valid _ := True
  In d := Mat (d 0) (d 0) × (Fin (d 0) → ℝ)
  accepts _ _ := True
  slot d := ![.stored (Codec.vector (d 0)) Prod.snd, .blank ((d 1 + 1) * d 0),
    .blank (d 1 * d 0)]
  Unstored d := Mat (d 0) (d 0)
  unstored _ := Prod.fst
  faithful d _ _ hu h :=
    Prod.ext hu ((Codec.vector (d 0)).encode_injective (Option.some.inj (h 0)))
  admitted := ⟨0, trivial⟩
  inhabited _ _ := ⟨(0, 0), trivial⟩
  fits := by domain_fits

/-- Counted execution of Arnoldi with retained images under the exact spectral oracle contracts. -/
noncomputable def arnoldiAlgorithm :
    Algorithm (p.model arnoldiInputs.toInputs (fun _ A => A))
      (arnoldiInputs.manifest (p.model arnoldiInputs.toInputs (fun _ A => A))
        (fun _ x => Arnoldi.basisSpec x.1)) := by
  refine arnoldiInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact Arnoldi.basis_meets hB.scalar hB.blas hB.cmp
  · intro d _ x _ τ
    exact rfl

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def arnoldiOracles :
    arnoldiInputs.Oracles (p.model arnoldiInputs.toInputs (fun _ A => A)) :=
  p.oracles arnoldiInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for Arnoldi with retained images. -/
theorem arnoldi_checked : arnoldiInputs.ExecutionGuarantees (arnoldiAlgorithm p) :=
  arnoldiInputs.executionGuarantees _

/-- Buffer layout for full orthogonalization. -/
noncomputable def fomInputs : fom.Domain ℝ 2 2 where
  toInputs := system (fun d => d 0) (fun d => d 0)
    (fun d => d 0) (fun d => Codec.vector (d 0))
  fits := by domain_fits

/-- Counted execution of full orthogonalization under the exact spectral oracle contracts. -/
noncomputable def fomAlgorithm :
    Algorithm (p.model fomInputs.toInputs (fun _ A => A))
      (fomInputs.manifest (p.model fomInputs.toInputs (fun _ A => A))
        (fun _ x => fomSpec x.1)) := by
  refine fomInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact fom_meets hl hB.blas
  · intro d _ x _ τ
    exact rfl

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def fomOracles :
    fomInputs.Oracles (p.model fomInputs.toInputs (fun _ A => A)) :=
  p.oracles fomInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for full orthogonalization. -/
theorem fom_checked : fomInputs.ExecutionGuarantees (fomAlgorithm p) :=
  fomInputs.executionGuarantees _

/-- Buffer layout for block conjugate gradients. -/
noncomputable def blockCGInputs : blockCG.Domain ℝ 3 2 where
  toInputs := system (fun d => d 0) (fun d => d 0)
    (fun d => d 0 * d 1) (fun d => Codec.matrix (EntryCodec.scalar ℝ) (d 0) (d 1))
  fits := by
    domain_fits
    all_goals
      rename_i d _
      simp [system, Nat.mul_comm (d 0) (d 1)]

/-- Counted execution of block conjugate gradients under the exact spectral oracle contracts. -/
noncomputable def blockCGAlgorithm :
    Algorithm (p.model blockCGInputs.toInputs (fun _ A => A))
      (blockCGInputs.manifest (p.model blockCGInputs.toInputs (fun _ A => A))
        (fun _ x => blockCGSpec x.1)) := by
  refine blockCGInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact blockCG_meets hl hB.blas
  · intro d _ x _ τ
    exact rfl

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def blockCGOracles :
    blockCGInputs.Oracles (p.model blockCGInputs.toInputs (fun _ A => A)) :=
  p.oracles blockCGInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for block conjugate gradients. -/
theorem blockCG_checked : blockCGInputs.ExecutionGuarantees (blockCGAlgorithm p) :=
  blockCGInputs.executionGuarantees _

/-- Buffer layout for LSQR. -/
noncomputable def lsqrInputs : lsqr.Domain ℝ 3 2 where
  toInputs := system (fun d => d 0) (fun d => d 1)
    (fun d => d 1) (fun d => Codec.vector (d 0))
  fits := by domain_fits

/-- Counted execution of LSQR under the exact spectral oracle contracts. -/
noncomputable def lsqrAlgorithm :
    Algorithm (p.model lsqrInputs.toInputs (fun _ A => A))
      (lsqrInputs.manifest (p.model lsqrInputs.toInputs (fun _ A => A))
        (fun _ x => lsqrSpec x.1)) := by
  refine lsqrInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact lsqr_meets hl hB.blas
  · intro d _ x _ τ
    exact ⟨rfl, rfl⟩

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def lsqrOracles :
    lsqrInputs.Oracles (p.model lsqrInputs.toInputs (fun _ A => A)) :=
  p.oracles lsqrInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for LSQR. -/
theorem lsqr_checked : lsqrInputs.ExecutionGuarantees (lsqrAlgorithm p) :=
  lsqrInputs.executionGuarantees _

/-- Buffer layout for LSMR. -/
noncomputable def lsmrInputs : lsmr.Domain ℝ 3 2 where
  toInputs := system (fun d => d 0) (fun d => d 1)
    (fun d => d 1) (fun d => Codec.vector (d 0))
  fits := by domain_fits

/-- Counted execution of LSMR under the exact spectral oracle contracts. -/
noncomputable def lsmrAlgorithm :
    Algorithm (p.model lsmrInputs.toInputs (fun _ A => A))
      (lsmrInputs.manifest (p.model lsmrInputs.toInputs (fun _ A => A))
        (fun _ x => lsmrSpec x.1)) := by
  refine lsmrInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact lsmr_meets hl hB.blas
  · intro d _ x _ τ
    exact ⟨rfl, rfl⟩

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def lsmrOracles :
    lsmrInputs.Oracles (p.model lsmrInputs.toInputs (fun _ A => A)) :=
  p.oracles lsmrInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for LSMR. -/
theorem lsmr_checked : lsmrInputs.ExecutionGuarantees (lsmrAlgorithm p) :=
  lsmrInputs.executionGuarantees _

/-- Buffer layout for short-recurrence MINRES. -/
noncomputable def minresInputs : minres.Domain ℝ 2 2 where
  toInputs := system (fun d => d 0) (fun d => d 0)
    (fun d => d 0) (fun d => Codec.vector (d 0))
  fits := by domain_fits

/-- Counted execution of short-recurrence MINRES under the exact spectral oracle contracts. -/
noncomputable def minresAlgorithm :
    Algorithm (p.model minresInputs.toInputs (fun _ A => A))
      (minresInputs.manifest (p.model minresInputs.toInputs (fun _ A => A))
        (fun _ x => Arnoldi.minresSpec x.1)) := by
  refine minresInputs.algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I hI
    obtain ⟨ho, hl, hB⟩ := SpectralPrices.laws hI
    have : IsBatchedOracle I x.val.1.1 := ho
    exact minres_meets hl hB.blas
  · intro d _ x _ τ
    exact rfl

/-- Only forward, adjoint and joint calls can inspect the hidden matrix. -/
noncomputable def minresOracles :
    minresInputs.Oracles (p.model minresInputs.toInputs (fun _ A => A)) :=
  p.oracles minresInputs.toInputs (fun _ A => A)

/-- Execution, output and resource guarantees for short-recurrence MINRES. -/
theorem minres_checked : minresInputs.ExecutionGuarantees (minresAlgorithm p) :=
  minresInputs.executionGuarantees _

end NLAlib.Krylov.OracleSolvers.Certification
