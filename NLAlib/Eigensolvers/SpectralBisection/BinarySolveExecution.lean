/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryScheduleAccuracy
public import NLAlib.Eigensolvers.SpectralBisection.Solve
public import NLAlib.Ops.ValueMap
public import NLAlib.Ops.Logic.PrimitiveRange

/-!
# Successful inner solves with checked word primitives

A checked word primitive and its total numerical reference agree whenever the checked
primitive returns. This local condition suffices to identify every returned eigenpair
block in the binary driver's frame.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.checkedSolve_liberal` identifies both outputs and
  the tape position from the actual linked solver's execution.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops

variable {K O : Type} [Inhabited K]

omit [Inhabited K] in
private theorem mapId (m : Mem K) : m.mapWords id = m := by
  cases m
  simp [Mem.mapWords]

/-- An inner solve with partial word primitives has the same stored result as its total
reference whenever it returns. Only successful primitive calls in the checked interpreter
must be simulated. The total dense contracts concern the separate reference interpreter. -/
theorem checkedSolve_liberal {I : Interp O ScalarIndex.Queries K}
    (lower : Table AutomaticOp O ScalarIndex.Queries) (J : Interp AutomaticOp ScalarIndex.Queries K)
    (sim : (I.link lower).MapsWords id J)
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hS : IsScalar M J) (hL : DimensionLiterals M J) (hC : IsCmp dec J)
    [Sign.HasCachedSquare mm J]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm J) (hQR : IsMatrixQR (EntryCodec.pair K) qr J)
    (hQ : IndexQueries dec J) (hSample : IsSample J)
    {R ε β : K} {n L fuel : ℕ} (B : Matrix (Fin n) (Fin n) (K × K)) {μ : Mem K} (τ : Tape K)
    {a par u dv : ℕ × ℕ} (lit : IsExactNatLit dec M (max n 4)) (live : μ.Live [a, par, u, dv])
    (cells : μ.store.readBlock a.1 a.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix B))
    (params : μ.store.readBlock par.1 par.2 3 = some [R, ε, β])
    (room : μ.Room [u, dv] [2 * (n * n), n])
    (disj : Fp.Disj (Store.inBlock u.1 u.2 (2 * (n * n))) (Store.inBlock dv.1 dv.2 n)) :
    let T := tapeMachine M dec mm qr n μ.pos τ
    let result := eigh T fuel L B R ε β (eighSlotTree T n fuel R β 0 0 ⟨n, B, R, ε, L⟩)
    Writes .liberal I τ ((bisectionProgram (Op := AutomaticOp)).body.link lower)
      (Env.frame [n, L, fuel] [a, par, u, dv]) (Fp.blocks [u, dv] [2 * (n * n), n])
      (fun ν => ν.pos = μ.pos + (L + 1) * levelSampleSize n ∧
        StoresResult n 0 0 u dv result ν.store) μ := by
  dsimp only
  apply Writes.link
  intro ν hv
  have eqv := sim.eval τ _ _ hv
  simp only [mapId, show τ.mapWords id = τ by rfl] at eqv
  have h := allocatedSolve_writes (Op := AutomaticOp) M dec mm qr R ε β B
    (τ := τ) (L := L) (fuel := fuel) hS hL hC hMM hQR hQ hSample lit live cells params room disj
  obtain ⟨ν', hv', fr, post⟩ := h
  rw [← body_bisectionProgram_eq_solve] at hv'
  rw [eqv] at hv'
  cases hv'
  exact ⟨fr, post⟩


/-- The binary inner solve returns both word outputs and preserves the caller frame when the
operands at each visited reference instruction satisfy its local arithmetic range guard. -/
theorem checkedSolve_writes {I : Interp O ScalarIndex.Queries K}
    (lower : Table AutomaticOp O ScalarIndex.Queries) (J : Interp AutomaticOp ScalarIndex.Queries K)
    (M : Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (hS : IsScalar M J) (hL : DimensionLiterals M J) (hC : IsCmp dec J)
    [Sign.HasCachedSquare mm J]
    (hMM : IsMatrixMul (EntryCodec.pair K) mm J) (hQR : IsMatrixQR (EntryCodec.pair K) qr J)
    (hQ : IndexQueries dec J) (hSample : IsSample J)
    {R ε β : K} {n L fuel : ℕ} (B : Matrix (Fin n) (Fin n) (K × K)) {μ : Mem K} (τ : Tape K)
    (guard : PrimitiveRange.Guard AutomaticOp K)
    (calls : ∀ o d xs ys a b, guard o d xs ys a → J.call o d xs ys τ a = some b →
      (I.link lower).call o d xs ys τ a = some b)
    (tests : (I.link lower).test = J.test) (indices : (I.link lower).index = J.index)
    {a par u dv : ℕ × ℕ} (lit : IsExactNatLit dec M (max n 4)) (live : μ.Live [a, par, u, dv])
    (cells : μ.store.readBlock a.1 a.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix B))
    (params : μ.store.readBlock par.1 par.2 3 = some [R, ε, β])
    (room : μ.Room [u, dv] [2 * (n * n), n])
    (disj : Fp.Disj (Store.inBlock u.1 u.2 (2 * (n * n))) (Store.inBlock dv.1 dv.2 n))
    (range : PrimitiveRange.Holds J τ guard (bisectionProgram (Op := AutomaticOp)).body
      (Env.frame [n, L, fuel] [a, par, u, dv]) μ) :
    let T := tapeMachine M dec mm qr n μ.pos τ
    let result := eigh T fuel L B R ε β (eighSlotTree T n fuel R β 0 0 ⟨n, B, R, ε, L⟩)
    Writes .total I τ ((bisectionProgram (Op := AutomaticOp)).body.link lower)
      (Env.frame [n, L, fuel] [a, par, u, dv]) (Fp.blocks [u, dv] [2 * (n * n), n])
      (fun ν => ν.pos = μ.pos + (L + 1) * levelSampleSize n ∧
        StoresResult n 0 0 u dv result ν.store) μ := by
  dsimp only
  apply Writes.link
  have h := allocatedSolve_writes (Op := AutomaticOp) M dec mm qr R ε β B
    (τ := τ) (L := L) (fuel := fuel) hS hL hC hMM hQR hQ hSample lit live cells params room disj
  obtain ⟨ν, hv, fr, post⟩ := h
  exact ⟨ν, PrimitiveRange.eval calls tests indices range hv, fr, post⟩

end NLAlib.SpectralBisection.BinaryPrograms
