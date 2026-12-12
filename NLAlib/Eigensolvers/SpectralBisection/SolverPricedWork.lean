/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.ProgramWork
public import NLAlib.Eigensolvers.SpectralBisection.SolverOperationCount
public import NLAlib.Ops.Profiles.DenseWork

/-!
# Priced work of a framed Hermitian spectral bisection solve

The operation counts before this call are preserved. The call increments the nonmatrix
instruction and matrix-kernel counts, including the work of its structural instructions.

## Main results

* `NLAlib.SpectralBisection.solve_pricedWork_le_of_exec` bounds the work charged by the
  chosen matrix kernel prices and the unit-cost scalar and structural instructions.
-/
@[expose] public section
namespace NLAlib.SpectralBisection
open Ops

local notation "State" => Reference.State DenseOp (CmpTst ⊕ IdxTst)
local notation "StmtD" => Stmt DenseOp (CmpTst ⊕ IdxTst)

variable {K : Type} [Inhabited K]

/-- The instrumented solve frame adds at most one level-dependent matrix-weight budget
to its caller's previous counts. -/
theorem solve_kernelWeight_le_instrumented
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (R0 eps beta : K) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp dec I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hQ : IndexQueries dec I) (hSample : IsSample I)
    {τ : Tape K} {μ : Mem K} {L fuel : ℕ} {input par u dv : ℕ × ℕ}
    (hLit : IsExactNatLit dec M (max n 4)) (hl : μ.Live [input, par, u, dv])
    (hA : μ.store.readBlock input.1 input.2 (2 * (n * n)) =
      some ((EntryCodec.pair K).packFinMatrix A))
    (hPar : μ.store.readBlock par.1 par.2 3 = some [R0, eps, beta])
    (T : ℕ → ℕ) (hT : Monotone T) (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {start finish : State K}
    (hmem : start.mem = μ)
    (hr : Reference.instrumented I R τ (solve (node : StmtD))
      (Env.frame [n, L, fuel] [input, par, u, dv]) start = some finish) :
    Dense.kernelWeight T (Count.original finish.cost) ≤
      Dense.kernelWeight T (Count.original start.cost) + (L + 1) * (2 * fuel + 11) * T n := by
  let st : St DenseOp (CmpTst ⊕ IdxTst) K :=
    ⟨start.mem, Count.original start.cost, start.cur, start.peak⟩
  obtain ⟨raw, exec, -, hc⟩ := evalCounted_original_instrument_from
    (rawStart := st) rfl rfl hr
  have h := solve_kernelWeight_le_of_exec M dec mm qr R0 eps beta A hS hL hC hMM hQR hQ
    hSample hLit hl hA hPar T hT hadd R.workspace (start := st) hmem exec
  simpa only [st, hc] using h

/-- The priced work of an actual framed solve, including scalar work and bookkeeping, with
a monotone superadditive common price bound for calls at each maximum dimension. -/
theorem solve_pricedWork_le_of_exec
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (R0 eps beta : K) {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp dec I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm I) (hQR : IsMatrixQR (EntryCodec.pair K) qr I)
    (hQ : IndexQueries dec I) (hSample : IsSample I)
    {τ : Tape K} {μ : Mem K} {L fuel : ℕ} {input par u dv : ℕ × ℕ}
    (hLit : IsExactNatLit dec M (max n 4)) (hl : μ.Live [input, par, u, dv])
    (hA : μ.store.readBlock input.1 input.2 (2 * (n * n)) =
      some ((EntryCodec.pair K).packFinMatrix A))
    (hPar : μ.store.readBlock par.1 par.2 3 = some [R0, eps, beta])
    (T : ℕ → ℕ) (hT : Monotone T) (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (w v : MatrixOp → List ℕ → ℕ) (prices : ∀ o ds, w o ds ≤ T (ds.foldr max 0))
    (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) {start finish : State K}
    (hmem : start.mem = μ) (ha : start.cur ≤ start.peak)
    (hr : Reference.instrumented I R τ (solve (node : StmtD))
      (Env.frame [n, L, fuel] [input, par, u, dv]) start = some finish) :
    (Dense.resources w v).work finish.cost ≤ (Dense.resources w v).work start.cost +
      1000000 * (L + 1) * (fuel + 1) * (n + 1) ^ 2 + (L + 1) * (2 * fuel + 11) * T n := by
  obtain ⟨inc, hi⟩ := exists_add_of_le (cost_le_of_exec hr)
  have scalar := solve_operationCount_le_of_exec M dec mm qr R0 eps beta A hS hL hC hMM hQR
    hQ hSample hLit hl hA hPar R hmem ha hr
  have matrix := solve_kernelWeight_le_instrumented M dec mm qr R0 eps beta A hS hL hC hMM
    hQR hQ hSample hLit hl hA hPar T hT hadd R hmem hr
  rw [hi, map_add, Nat.add_le_add_iff_left] at scalar
  rw [hi, map_add, map_add, Nat.add_le_add_iff_left] at matrix
  have priced := Dense.work_le_of_kernelWeight_le w v T prices (le_refl inc) matrix
  have scalar' : (Dense.resources (fun _ _ => 0) v).work inc ≤ _ := scalar
  rw [hi, map_add]
  omega

end NLAlib.SpectralBisection
