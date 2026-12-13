/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Accuracy
public import NLAlib.Eigensolvers.SpectralSubdivision.Scalar

/-!
# The packed scalar Givens routine implements the word-level matrix QR operation

## Main results

* `NLAlib.SpectralSubdivision.FullQR.native_isMatrixQR`
  relates the linked QR call to its two stored output factors.
-/
@[expose] public section
namespace NLAlib.SpectralSubdivision.FullQR
open Ops GivensQR
/-- Embed scalar arithmetic in the sampled scalar and index instruction set. -/
local instance : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- The native frame equation, in caller addresses. The second final update gives the
primitive's specified behavior even when the output views overlap. -/
def NativeRuns (M : Machine ℝ) (I : Interp ScalarOperation ScalarIndex.Queries ℝ) : Prop :=
  ∀ (m n : ℕ) (a q r : ℕ × ℕ) (τ : Tape ℝ) (μ : Mem ℝ) (A : Matrix (Fin m) (Fin n) ℂ),
    μ.Live [a, q, r] → HoldsMatrix a A μ.store → μ.Room [q, r] [2 * (m * m), 2 * (n * m)] →
    let out := fold M ⟨1, A⟩
    eval I τ fullGivensQR (Env.frame [m, n] [a, q, r]) μ =
      some ((μ.updBlock q (matrixWords out.q)).updBlock r (matrixWords out.r))

/-- Valid calls of the linked QR primitive compute the two packed factors of the native fold. -/
theorem native_isMatrixQR {M : Machine ℝ} {I : Interp ScalarOperation ScalarIndex.Queries ℝ}
    (hRun : NativeRuns M I) :
    IsMatrixQR (EntryCodec.pair ℝ) (wordMap M) (I.link scalarTable) := by
  refine Interp.Satisfies.of_callS ?_
  rintro d ins outs τ μ ⟨hnd, -, hn⟩
  obtain ⟨live, ⟨xs, hxs, ys, hys, hlen⟩, room⟩ := hn rfl
  change d.length = 2 at hnd
  obtain ⟨m, n, rfl⟩ := List.length_eq_two.mp hnd
  change μ.readBlocks ins [n * m * 2] = some xs at hxs
  obtain ⟨a, ws, rfl, read, rfl⟩ := Mem.readBlocks_one hxs
  change μ.Room outs [m * m * 2, n * m * 2] at room
  obtain ⟨q, r, rfl⟩ := List.length_eq_two.mp room.length_eq
  let X := (EntryCodec.pair ℝ).matrix m n ws
  let A := decodeMatrix id X
  let F := fold M ⟨1, A⟩
  have inwords : matrixWords A = ws := by
    change (EntryCodec.pair ℝ).packFinMatrix X = ws
    exact (EntryCodec.pair ℝ).packFinMatrix_matrix m n ws (Store.length_of_readBlock read)
  have input : HoldsMatrix a A μ.store := by
    unfold HoldsMatrix
    rw [inwords, Nat.mul_comm 2]
    exact read
  have raw := hRun m n a q r τ μ A live input (by simpa only [Nat.mul_comm 2] using room)
  have call := Interp.link_callS_inl I (T := scalarTable) (o := DenseOp.matrix .qr)
    (E := ⟨2, 1, 2, fullGivensQR⟩) rfl [m, n] [a] [q, r] τ μ
  simp only [live, if_true] at call
  change (I.link scalarTable).callS (.matrix .qr) [m, n] [a] [q, r] τ μ = _ at call
  have words : ys = [matrixWords F.q, matrixWords F.r] := (Option.some.inj hys).symm
  subst ys
  refine ⟨_, call.trans raw, [ws], hxs, room, _, hlen, hys, ?_⟩
  simp [Mem.updBlocks, Mem.updBlock, Mem.advance, BlockFn.rel, matrixQRFn, F]

end NLAlib.SpectralSubdivision.FullQR
