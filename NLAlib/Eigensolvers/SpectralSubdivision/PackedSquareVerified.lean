/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.PackedMultiplyVerified
public import NLAlib.Matrix.FinitePrecision.GramExecution

/-!
# Linked Hermitian square on scalar operations

The unary table entry stores the Hermitian completion of the rounded square. A
subsequent Hermitian shift depends only on its upper triangle and real diagonal.

## Main results

* `NLAlib.SpectralSubdivision.linked_isMatrixSquare` establishes the unary table contract.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops

/-- Select the real scalar instructions in the linked scalar, sample, and index vocabulary. -/
local instance packedSquareScalarOps : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- Word-level Hermitian square computed by the scalar table entry. -/
noncomputable def packedSquareMap (M : Machine ℝ) : MatrixSquare (ℝ × ℝ) := fun A =>
  let X := decodeMatrix id A
  (completeGramUpper (matMulWord M X X)).map (fun z => (z.re, z.im))

/-- Hermitian shifts use precisely the entries preserved by the square completion. -/
theorem hermShift_packedSquareMap {Su Sg : Type} (N : FloatMachine ℝ Su Sg) (M : Machine ℝ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (ℝ × ℝ)) (c : ℝ) :
    N.hermShift (packedSquareMap M A) c = N.hermShift (packedProductMap M A A) c := by
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, packedSquareMap, packedProductMap,
      completeGramUpper, hij]
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, packedSquareMap, packedProductMap,
      completeGramUpper]
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, packedSquareMap, packedProductMap,
      completeGramUpper, hji, hji.asymm]

/-- Every admitted linked square call computes the scalar routine's word-level result,
including when the output overlaps its input. -/
theorem linked_isMatrixSquare {M : Machine ℝ} {I : Interp ScalarOperation ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) {u : ℝ} (hM : StdModel u id M) :
    IsMatrixSquare (EntryCodec.pair ℝ) (packedSquareMap M) (I.link scalarTable) := by
  refine Interp.Satisfies.of_callS ?_
  rintro d ins outs τ μ ⟨hnd, -, hn⟩
  obtain ⟨live, ⟨xs, hxs, ys, hys, hlen⟩, room⟩ := hn rfl
  change d.length = 1 at hnd
  obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp hnd
  change μ.readBlocks ins [n * n * 2] = some xs at hxs
  obtain ⟨x, ws, rfl, read, rfl⟩ := Mem.readBlocks_one hxs
  change μ.Room outs [n * n * 2] at room
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp room.length_eq
  let C := EntryCodec.pair ℝ
  let A := C.matrix n n ws
  let X := decodeMatrix id A
  have words : matrixWords X = ws :=
    C.packFinMatrix_matrix n n ws (Store.length_of_readBlock read)
  have input : HoldsMatrix x X μ.store := by rw [HoldsMatrix, words, Nat.mul_comm 2]; exact read
  have raw := PairMatrix.eval_hermitianSquare (τ := τ) hS hM X input live (by
    simpa only [Nat.mul_comm 2] using room.1)
  have call := Interp.link_callS_inl I (T := scalarTable) (o := DenseOp.matrix .hermitianSquare)
    (E := ⟨1, 1, 1, PairMatrix.hermitianSquare.body⟩) rfl [n] [x] [g] τ μ
  simp only [live, if_true] at call
  have hy : ys = [matrixWords (completeGramUpper (matMulWord M X X))] := (Option.some.inj hys).symm
  subst ys
  refine ⟨_, call.trans raw, [ws], hxs, room, _, hlen, hys, ?_⟩
  rfl

end NLAlib.SpectralSubdivision
