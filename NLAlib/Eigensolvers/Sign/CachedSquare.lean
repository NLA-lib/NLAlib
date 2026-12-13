/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Sign.Test
public import NLAlib.Ops.Catalog.Dense

/-!
# The cached-square operation used by Hermitian bisection

A supplied square and a triangular scalar product can store different words below the
diagonal. The Newton–Schulz shifts read the strict upper triangle and the real diagonal.

## Main results

* `NLAlib.Sign.HasCachedSquare.contract` verifies the cache used by the stopping test.
* `NLAlib.Sign.dense_hasCachedSquare` supplies that cache for the dense model.
-/

@[expose] public section

namespace NLAlib.Sign

open Ops

variable {K Op Tst : Type} [Inhabited K] [Has MatrixOp Op]

/-- The cached-square operation agrees with the supplied product on every strict upper
entry and the real diagonal, on every square input. -/
class HasCachedSquare (mm : MatMulMap (K × K)) (I : Interp Op Tst K) : Prop where
  /-- A word map producing the observed entries and the operational evidence for that map. -/
  exists_square : ∃ square : MatrixSquare (K × K), IsMatrixSquare (EntryCodec.pair K) square I ∧
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)),
      (∀ i j : Fin n, i < j → square A i j = mm A A i j) ∧
      (∀ i : Fin n, (square A i i).1 = (mm A A i i).1)

/-- Upper-triangle agreement suffices for every shifted cached square in the sign iteration. -/
noncomputable def HasCachedSquare.contract {Su Sg : Type} (N : FloatMachine K Su Sg)
    (I : Interp Op Tst K) [h : HasCachedSquare N.mm I] : CachedSquareContract N I cachedSquare := by
  classical
  let square : MatrixSquare (K × K) := h.exists_square.choose
  obtain ⟨hq, hagree⟩ := h.exists_square.choose_spec
  refine CachedSquareContract.ofMatrixSquare N square hq ?_
  intro n A c
  apply Matrix.ext
  intro i j
  obtain ⟨hu, hd⟩ := hagree A
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, hij, hu i j hij, square]
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, hd i, square]
  · simp [FloatMachine.hermShift, FloatMachine.hermFrom, hji, hji.asymm, hu j i hji, square]

/-- When the square executes the ordinary product on two equal matrices, the cache agrees
on every entry. -/
abbrev HasCachedSquare.ofMul {mm : MatMulMap (K × K)} {I : Interp Op Tst K}
    (hq : IsMatrixSquare (EntryCodec.pair K) (fun {_} A => mm A A) I) : HasCachedSquare mm I :=
  ⟨⟨fun {_} A => mm A A, hq, fun _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩⟩⟩

/-- Supplying ordinary multiplication for the dense cached square satisfies the required
entry equalities on every input. -/
instance dense_hasCachedSquare (M : Ops.Machine K) (dec : K → ℝ) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) (solve : RightUpperSolve K (K × K)) :
    HasCachedSquare mm (denseInterp M dec (EntryCodec.pair K) mm qr solve) :=
  HasCachedSquare.ofMul (denseInterp_isMatrixSquare M dec _ mm qr solve _)

end NLAlib.Sign
