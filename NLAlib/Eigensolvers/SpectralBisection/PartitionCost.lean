/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.SolverOperationCount
public import NLAlib.Eigensolvers.SpectralBisection.WorkCertification

/-!
# The block-size-sensitive cost of dense spectral bisection

For root order `n`, depth `L` and Newton–Schulz cap `c`, the non-matrix work is at most
`1000000 (L + 1) (c + 1) (n + 1)²`. This counts the canonical executor's instructions and
non-matrix primitives across the actual partitions of each level. The additional matrix work
is at most `(L + 1) (2 c + 11) T(n)`, where `T` is a monotone, superadditive envelope for
the supplied matrix multiplication and QR costs.

## Main results

* `NLAlib.SpectralBisection.partitionedBisectionAlgorithm` certifies this combined work and
  span for the supplied-radius program.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops

variable {K : Type} [Inhabited K]

/-- Work and span of the supplied-radius program using the node orders in each level. -/
noncomputable def partitionedSpecification
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (domain : (Fin 3 → ℕ) → Prop) (admitted : ∃ d, domain d)
    (matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ) :
    Specification DenseOp (CmpTst ⊕ IdxTst) (problem (K := K) domain admitted) :=
  { workSpecification M dec mm qr domain admitted matrixWorkspace T with
    work := fun d => 1000000 * (d 1 + 1) * (d 2 + 1) * (d 0 + 1) ^ 2 +
      (d 1 + 1) * (2 * d 2 + 11) * T (d 0)
    span := fun d => 1000000 * (d 1 + 1) * (d 2 + 1) * (d 0 + 1) ^ 2 +
      (d 1 + 1) * (2 * d 2 + 11) * T (d 0) }

/-- Dense spectral bisection with the quadratic bound on non-matrix operations, the supplied
kernel envelope and the output and storage guarantees of `matrixWorkBisectionAlgorithm`. -/
noncomputable def partitionedBisectionAlgorithm
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (domain : (Fin 3 → ℕ) → Prop) (admitted : ∃ d, domain d)
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ)
    (hLit : ∀ d, domain d → IsExactNatLit dec M (max (d 0) 4))
    (hN : ∀ d, domain d → 2 ≤ d 0) (hT : Monotone T)
    (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (hMatrix : ∀ o ds, matrixWork o ds ≤ T (ds.foldr max 0)) :
    Algorithm
      (Dense.functionalModel (problem (K := K) domain admitted) M dec (EntryCodec.pair K) mm qr
        (Dense.resources matrixWork matrixWorkspace))
      (partitionedSpecification M dec mm qr domain admitted matrixWorkspace T) := by
  refine ⟨bisectionProgram (Op := DenseOp) (Tst := CmpTst ⊕ IdxTst), ?_⟩
  refine (Ops.Program.certifies_iff_exec _ _ _).mpr ?_
  intro d hd x I hI τ
  obtain ⟨st, hr, hp, hc, -, -, hm, hgood⟩ := (matrixWorkBisectionAlgorithm M dec mm qr domain
    admitted matrixWork matrixWorkspace T hLit hN hT hadd hMatrix).correct_exec d hd x I hI τ
  rcases Dense.laws_functionalModel M dec (EntryCodec.pair K) mm qr
    (Dense.resources matrixWork matrixWorkspace) d x I hI with
    ⟨hS, hL, hMM, hQR, hSample, hC, hQ⟩
  let _ : Sign.HasCachedSquare mm I := Sign.HasCachedSquare.ofMul (hI.1 (.matrix .hermitianSquare))
  have hKernel := bisectionProgram_kernelWeight_le_of_exec M dec mm qr
    hS hL hC hMM hQR hQ hSample d x (hLit d hd) T hT hadd
    (Dense.resources matrixWork matrixWorkspace) hr
  have hSplit := Dense.work_le_of_kernelWeight_le matrixWork matrixWorkspace T hMatrix
    (le_refl st.cost) hKernel
  have hOps := bisectionProgram_operationCount_le_of_exec M dec mm qr
    hS hL hC hMM hQR hQ hSample d x (hLit d hd) (Dense.resources matrixWork matrixWorkspace) hr
  have hWork : (Dense.resources matrixWork matrixWorkspace).work st.cost ≤
      1000000 * (d 1 + 1) * (d 2 + 1) * (d 0 + 1) ^ 2 +
        (d 1 + 1) * (2 * d 2 + 11) * T (d 0) :=
    hSplit.trans (Nat.add_le_add_right hOps _)
  refine ⟨st, hr, hp, hc, hWork, ?_, hm, hgood⟩
  change (Dense.resources matrixWork matrixWorkspace).span st.cost ≤ _
  rw [Dense.span_eq_work]
  exact hWork

end NLAlib.SpectralBisection
