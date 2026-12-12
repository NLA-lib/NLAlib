/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Sign.CachedSquare
public import NLAlib.Eigensolvers.SpectralSubdivision.PackedSquareVerified
public import NLAlib.Matrix.FinitePrecision.HermitianGram
public import NLAlib.Ops.Logic.MatrixPacked

/-!
# The Hermitian square of the linked scalar model

## Main results

* `NLAlib.SpectralSubdivision.linked_hasCachedSquare_of_isMatrixMul` supplies the square
  from the scalar interpretation and its ordinary product contract.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

private theorem square_eq_of_isMatrixMul {Op Tst : Type} [Has MatrixOp Op] {I : Interp Op Tst ℝ}
    {f g : MatMulMap (ℝ × ℝ)} (hf : IsMatrixMul (EntryCodec.pair ℝ) f I)
    (hg : IsMatrixMul (EntryCodec.pair ℝ) g I) {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℝ × ℝ)) :
    f A A = g A A := by
  let C := EntryCodec.pair ℝ
  let words := C.packFinMatrix A
  let m : Mem ℝ := ⟨[words.map some], 0⟩
  let p : ℕ × ℕ := (0, 0)
  let ρ := Env.frame [n] [p]
  let a : Operand := ⟨0, .const 0⟩
  let d : List IExp := [.var 0, .var 0, .var 0]
  let τ : Tape ℝ := fun _ _ => 0
  have read : m.store.readBlock 0 0 (n * n * C.width) = some words := by
    apply Store.readBlock_eq_some_iff.mpr
    refine ⟨C.length_packFinMatrix A, ?_⟩
    intro j hj
    simp [m, Store.get]
    cases words[j]? <;> rfl
  have live : m.Live [p, p, p] := by simp [m, p, Mem.Live]
  have room : p.2 + n * n * C.width ≤ m.store.len p.1 := by simp [m, p, Store.len, words]
  have contract (k : MatMulMap (ℝ × ℝ)) (hk : IsMatrixMul C k I) :=
    writes_matrixMul_packFinMatrix (md := .total) (m := m) (ρ := ρ) (τ := τ)
      (ds := d) (ins := [a, a]) (outs := [a]) C k hk A A rfl rfl rfl live read read room
  obtain ⟨s, hs, _, _, hsout⟩ := wp_total_iff.mp (contract f hf)
  obtain ⟨t, ht, _, _, htout⟩ := wp_total_iff.mp (contract g hg)
  obtain rfl := Option.some.inj (hs.symm.trans ht)
  have eq := Option.some.inj (hsout.symm.trans htout)
  simpa using congrArg (C.matrix n n) eq

/-- Select the real scalar instructions in the linked scalar, sample, and index vocabulary. -/
local instance cachedSquareScalarOps : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- Any multiplication map satisfying the linked table contract agrees on the upper
entries and real diagonal with the linked unary Hermitian square. -/
theorem linked_hasCachedSquare_of_isMatrixMul {M : Machine ℝ}
    {I : Interp ScalarOperation ScalarIndex.Queries ℝ} (hS : IsScalar M I)
    {u : ℝ} (hM : StdModel u id M) {mm : MatMulMap (ℝ × ℝ)}
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm (I.link scalarTable)) :
    Sign.HasCachedSquare mm (I.link scalarTable) := by
  refine ⟨packedSquareMap M, linked_isMatrixSquare hS hM, ?_⟩
  intro n A
  rw [square_eq_of_isMatrixMul hMM (linked_isMatrixMul hS) A]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [packedSquareMap, packedProductMap, completeGramUpper, hij]
  · simp [packedSquareMap, packedProductMap, completeGramUpper]

end NLAlib.SpectralSubdivision
