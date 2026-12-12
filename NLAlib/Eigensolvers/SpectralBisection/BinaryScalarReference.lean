/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryKernelReference

/-!
# Numerical reference for bisection with scalar dense kernels

The closed routine supplies classical multiplication, Hermitian square, and Givens QR. A
reference on packed matrices applies when each visited kernel call returns its reference words.
This condition applies to the actual dimensions and operands reached on that run.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.scalarSolve_writes` connects the normalized
  scalar solver to its word-level mathematical result.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K : Type}

/-- Embed scalar arithmetic in the sampled scalar and index instruction set. -/
local instance : Has ScalarOp SpectralSubdivision.ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- The multiplication subroutine whose completed calls must agree with the numerical
matrix-multiplication map is the packed classical algorithm, expanded to binary words. -/
theorem scalar_mul_body :
    (automaticScalarTable.comp scheduleTable) (.inl (.matrix .mul)) = .inl ⟨3, 2, 1,
      ((SpectralSubdivision.packedMultiply (O := SpectralSubdivision.ScalarOperation)
        (Q := ScalarIndex.Queries)).link keepAutomaticScalar).link scheduleTable⟩ := by rfl

/-- The QR subroutine whose completed calls must agree with the numerical QR map is
full rectangular Givens QR, expanded to binary words. -/
theorem scalar_qr_body :
    (automaticScalarTable.comp scheduleTable) (.inl (.matrix .qr)) = .inl ⟨2, 1, 2,
      ((SpectralSubdivision.fullGivensQR (O := SpectralSubdivision.ScalarOperation)
        (Q := ScalarIndex.Queries)).link keepAutomaticScalar).link scheduleTable⟩ := by rfl

/-- Run-local conditions for scalar bisection. For each matrix call, a returning reference
operation must be realized by the closed scalar routine on the same memory. A scalar or
index call must satisfy its usual finite range and domain. The inner solver has no parameter
instructions or triangular solves. -/
noncomputable def scalarKernelGuard [Inhabited K] (F : WordFormat K) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) (τ : Tape K) : PrimitiveRange.Guard AutomaticOp K := fun o d xs ys m =>
  match o with
  | .inl (.matrix .trsm) | .inr _ => False
  | .inl (.matrix .mul) | .inl (.matrix .qr) | .inl (.matrix .hermitianSquare) =>
    ∀ t, (kernelReference F mm qr).call o d xs ys τ m = some t →
      ((SampledBinary.interp F).link (automaticScalarTable.comp scheduleTable)).call
        o d xs ys τ m = some t
  | _ => kernelGuard F o d xs ys m

/-- At a call of dimensions $m,k,n$, the multiplication obligation reads the two packed
matrices, computes the reference product, and requires the closed rectangular multiplication
routine to write that same result and preserve the other memory and the tape position. -/
theorem scalarKernelGuard_mul_iff [Inhabited K] (F : WordFormat K) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) (τ : Tape K) (m k n : ℕ) (a b c : ℕ × ℕ) (s : Mem K) :
    scalarKernelGuard F mm qr τ (.inl (.matrix .mul)) [m, k, n] [a, b] [c] s ↔
      ∀ t, (matrixMulFn (EntryCodec.pair K) mm).apply [m, k, n] [a, b] [c] τ s = some t →
        eval (SampledBinary.interp F) τ
          (((SpectralSubdivision.packedMultiply (O := SpectralSubdivision.ScalarOperation)
            (Q := ScalarIndex.Queries)).link keepAutomaticScalar).link scheduleTable)
          (Env.frame [m, k, n] [a, b, c]) s = some t := by rfl

/-- At a call of dimensions $m,n$, the QR obligation requires the closed Givens loop
to write the reference full basis and rectangular factor, preserving all other cells and
the tape position. -/
theorem scalarKernelGuard_qr_iff [Inhabited K] (F : WordFormat K) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) (τ : Tape K) (m n : ℕ) (a q r : ℕ × ℕ) (s : Mem K) :
    scalarKernelGuard F mm qr τ (.inl (.matrix .qr)) [m, n] [a] [q, r] s ↔
      ∀ t, (matrixQRFn (EntryCodec.pair K) qr).apply [m, n] [a] [q, r] τ s = some t →
        eval (SampledBinary.interp F) τ
          (((SpectralSubdivision.fullGivensQR (O := SpectralSubdivision.ScalarOperation)
            (Q := ScalarIndex.Queries)).link keepAutomaticScalar).link scheduleTable)
          (Env.frame [m, n] [a, q, r]) s = some t := by rfl

/-- The normalized solver only calls scalar instructions, sampling, index conversion,
matrix multiplication, Hermitian square, and QR. -/
theorem inner_uses_supported_kernels :
    (bisectionProgram (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).body.allOps
      (fun o => match o with | .inl (.matrix .trsm) | .inr _ => false | _ => true) = true := by rfl

private theorem scalarReference_call [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (τ : Tape K)
    (o : AutomaticOp) (d : List ℕ) (xs ys : List (ℕ × ℕ)) (m t : Mem K)
    (h : scalarKernelGuard F mm qr τ o d xs ys m)
    (r : (kernelReference F mm qr).call o d xs ys τ m = some t) :
    ((SampledBinary.interp F).link (automaticScalarTable.comp scheduleTable)).call
      o d xs ys τ m = some t := by
  cases o with
  | inr o => exact False.elim h
  | inl o =>
    cases o with
    | matrix f => cases f <;> first | exact h t r | exact False.elim h
    | scalar a =>
      have rr := kernelReference_call F mm qr τ (.inl (.scalar a)) d xs ys m t h r
      cases a <;> exact rr
    | sample a =>
      have rr := kernelReference_call F mm qr τ (.inl (.sample a)) d xs ys m t h r
      cases a; exact rr
    | index a =>
      have rr := kernelReference_call F mm qr τ (.inl (.index a)) d xs ys m t h r
      cases a <;> exact rr

/-- On each visited reference call, scalar results and indices must fit. The actual closed
classical multiplication, Hermitian square, and Givens QR routines must satisfy their reference
maps on the operands of that call. Under these local conditions the closed inner solver returns the
reference eigenpair. -/
theorem scalarSolve_writes [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    {R ε β : K} {n L fuel : ℕ} (B : Matrix (Fin n) (Fin n) (K × K)) {μ : Mem K} (τ : Tape K)
    {a par u dv : ℕ × ℕ} (lit : IsExactNatLit F.decode F.machine (max n 4))
    (live : μ.Live [a, par, u, dv])
    (cells : μ.store.readBlock a.1 a.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix B))
    (params : μ.store.readBlock par.1 par.2 3 = some [R, ε, β])
    (room : μ.Room [u, dv] [2 * (n * n), n])
    (disj : Fp.Disj (Store.inBlock u.1 u.2 (2 * (n * n))) (Store.inBlock dv.1 dv.2 n))
    (range : PrimitiveRange.Holds (kernelReference F mm qr) τ (scalarKernelGuard F mm qr τ)
      (bisectionProgram (Op := AutomaticOp)).body (Env.frame [n, L, fuel] [a, par, u, dv]) μ) :
    let T := tapeMachine F.machine F.decode mm qr n μ.pos τ
    let result := eigh T fuel L B R ε β (eighSlotTree T n fuel R β 0 0 ⟨n, B, R, ε, L⟩)
    Writes .total (SampledBinary.interp F) τ
      ((bisectionProgram (Op := AutomaticOp)).body.link (automaticScalarTable.comp scheduleTable))
      (Env.frame [n, L, fuel] [a, par, u, dv]) (Fp.blocks [u, dv] [2 * (n * n), n])
      (fun ν => ν.pos = μ.pos + (L + 1) * levelSampleSize n ∧
        StoresResult n 0 0 u dv result ν.store) μ := by
  obtain ⟨hS, litRef, hMM, hQR, sample, cmp, idx⟩ :=
    denseInterp_contracts F.machine F.decode (EntryCodec.pair K) mm qr
  apply checkedSolve_writes (automaticScalarTable.comp scheduleTable) (kernelReference F mm qr)
    F.machine F.decode mm qr (fun o => hS o) ⟨litRef, litRef⟩ cmp hMM hQR ⟨idx, idx⟩ sample B τ
    (scalarKernelGuard F mm qr τ) (scalarReference_call F mm qr τ) rfl rfl lit live cells params
    room disj range

end NLAlib.SpectralBisection.BinaryPrograms
