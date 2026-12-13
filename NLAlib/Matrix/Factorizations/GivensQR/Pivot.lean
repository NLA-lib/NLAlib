/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Elimination
public import NLAlib.Ops.Logic.Functional

/-!
# Clearing the eliminated pivot

The two scalar literal writes affect precisely the real and imaginary cells of the lower
pivot. Their combined effect is the triangular-factor update of the Givens sweep.

## Main results

* `NLAlib.GivensQR.clearPivot_writes` verifies the two scalar writes that clear a complex pivot.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops

/-- Clear both words at one pivot and recover the complete updated rectangular matrix. -/
theorem clearPivot_writes {O Q : Type} [Has ScalarOp O] {M : Machine ℝ} {I : Interp O Q ℝ}
    (hS : IsScalar M I) (hz : M.lit 0 = 0)
    {m n : ℕ} (i k : Fin m) (j : Fin n) (A : Matrix (Fin m) (Fin n) ℂ)
    {b : ℕ × ℕ} {ρ : Env} {re im : Operand} {τ : Tape ℝ} {μ : Mem ℝ}
    (hre : re.eval ρ = some (b.1, b.2 + 2 * (j * m + k)))
    (him : im.eval ρ = some (b.1, b.2 + 2 * (j * m + k) + 1))
    (hA : let cs := roundedGivensCoeffs M (A i j) (A k j)
      HoldsMatrix b (eliminationSweep M i k cs.1 cs.2 j A) μ.store) :
    Writes .total I τ
      (.seq (.call (Has.inj (ScalarOp.lit 0)) [] [] [re])
        (.call (Has.inj (ScalarOp.lit 0)) [] [] [im])) ρ
      (Store.inBlock b.1 (b.2 + 2 * (j * m + k)) 2)
      (fun ν => ν.pos = μ.pos ∧ HoldsMatrix b (eliminationRows M i k j A) ν.store) μ := by
  let x := b.2 + 2 * (j.val * m + k.val)
  have room : x + 1 < μ.store.len b.1 := Store.lt_len_of_get (hA.get_im k j)
  have one : Store.inBlock b.1 x 1 ≤ Store.inBlock b.1 x 2 := by
    rintro z a ⟨hb,hl,hh⟩
    exact ⟨hb,hl,by omega⟩
  have two : Store.inBlock b.1 (x + 1) 1 ≤ Store.inBlock b.1 x 2 := by
    rintro z a ⟨hb,hl,hh⟩
    exact ⟨hb,by omega,by omega⟩
  have writes : Writes .total I τ
      (.seq (.call (Has.inj (ScalarOp.lit 0)) [] [] [re])
        (.call (Has.inj (ScalarOp.lit 0)) [] [] [im])) ρ (Store.inBlock b.1 x 2)
      (fun ν => ν.pos = μ.pos ∧ ν.store.get b.1 x = some 0 ∧
        ν.store.get b.1 (x+1) = some 0) μ := by
    refine (writes_call_const (hS (.lit 0)) hre trivial
      (by change x < μ.store.len b.1; omega)).seq_le
      one fun μ' fr ⟨hp,hr⟩ => ?_
    have room' : x + 1 < μ'.store.len b.1 := by rw [fr.len_eq]; exact room
    refine (writes_call_const (hS (.lit 0)) him trivial room').mono two ?_
    rintro ν fr' ⟨hp',hi⟩
    have keep : ν.store.get b.1 x = μ'.store.get b.1 x := fr'.get_eq (by
      rintro ⟨_,hl,_⟩; change x + 1 ≤ x at hl; omega)
    exact ⟨hp'.trans hp, keep.trans (hz ▸ hr),hz ▸ hi⟩
  refine writes.mono le_rfl fun ν fr ⟨hp,hr,hi⟩ => ⟨hp,?_⟩
  have post := hA.of_entry_write k j (0 : ℂ) fr hr hi
  have eq :
      let cs := roundedGivensCoeffs M (A i j) (A k j)
      let swept := eliminationSweep M i k cs.1 cs.2 j A
      swept.updateRow k (Function.update (swept k) j 0) = eliminationRows M i k j A := by
    ext1 r c
    by_cases hr : r = k <;> by_cases hc : c = j <;>
      simp [eliminationRows, Matrix.updateRow_apply, hr, hc]
  simpa only [eq] using post

end NLAlib.GivensQR
