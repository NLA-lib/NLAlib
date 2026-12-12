/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.GivensQR.Sweep
public import NLAlib.Matrix.Factorizations.GivensQR.Pivot
public import NLAlib.Ops.Logic.ScalarOutput

/-!
# Execution of one adjacent elimination in packed scalar QR

## Main results

* `NLAlib.GivensQR.eliminates`
  verifies the two rotations and the pivot write in one elimination.
-/
@[expose] public section
namespace NLAlib.GivensQR
open Ops

variable {O Q : Type} [Has ScalarOp O] [Has CmpTst Q]

/-- The coefficient and rotation workspaces lie above the stored matrix and basis. -/
private theorem scratch_disj_inBlock {B b : ℕ} (o l : ℕ) (hb : b ≤ B) :
    Fp.Disj (Fp.blocks [(B + 3, 0), (B + 1, 0), (B + 2, 0)] [7, 2, 2])
      (Store.inBlock b o l) := by
  intro t a hf hg
  simp only [fpNF] at hf hg
  omega

/-- The exact two-rotation word trace, including the writes of literal zero at the pivot. -/
theorem eliminates {M : Machine ℝ} {I : Interp O Q ℝ}
    (hS : IsScalar M I) (hc : IsCmp id I) (hz : M.lit 0 = 0) : Eliminates M I := by
  intro m n B q τ μ j k next adj S qold hT hU hC hSn hW
  have hk : (k : ℕ) + 1 < m := by omega
  have eqn : (⟨k + 1, hk⟩ : Fin m) = next := Fin.ext adj.symm
  let z (r : Fin m) : ℕ × ℕ := (B, 2 * (j * m + r))
  let T : ℕ × ℕ := (B, 0)
  let C : ℕ × ℕ := (B + 1, 0)
  let D : ℕ × ℕ := (B + 2, 0)
  let W : ℕ × ℕ := (B + 3, 0)
  let ρ := Env.frame [m, n, j, k] [T, q, C, D, W]
  have alive : B + 3 < μ.store.length := Store.lt_length_of_lt_len (i := 0) (by omega)
  have co := coefficientsWithScratch_writes_word (τ := τ) (a := z k) (b := z next)
    (t := W) (c := C) (s := D) hS hc (by dsimp [W, z]; omega) (by dsimp [W, z]; omega)
    (by dsimp [W, C]; omega) (by dsimp [W, D]; omega)
    (Fp.disj_inBlock_of_ne (by dsimp [C, D]; omega))
    (by simpa [z] using hT.get_re k j) (by simpa [z] using hT.get_im k j)
    (by simpa [z] using hT.get_re next j) (by simpa [z] using hT.get_im next j) (by
      dsimp [W]; omega) hC hSn
  change Writes .total I τ (.seq _ _) ρ _ _ μ
  refine co.frame_seq_le rfl (by simp [ρ, Operand.evalList, Operand.eval, IExp.eval, Env.frame,
    z, T, C, D, W, adj, Nat.add_assoc]) (by
      simpa [Mem.Live, z, C, D, W, and_assoc] using
        (show B < μ.store.length ∧ B + 3 < μ.store.length ∧ B + 1 < μ.store.length ∧
          B + 2 < μ.store.length by omega)) ?_ ?_
  · apply le_trans _ le_sup_right
    exact Fp.blocks_le_above (by simp [C, D, W])
  intro μ₁ f₁ ⟨pos₁, pair⟩
  have c₁ := (Mem.readBlocks_cons_iff.mp pair).1
  have d₁ := (Mem.readBlocks_cons_iff.mp (Mem.readBlocks_cons_iff.mp pair).2).1
  have T₁ := hT.of_eqOff f₁ (scratch_disj_inBlock _ _ le_rfl)
  have U₁ := hU.of_eqOff f₁ (scratch_disj_inBlock _ _ qold.le)
  have hW₁ : 10 ≤ μ₁.store.len W.1 := by rw [f₁.len_eq]; exact hW
  have alive₁ : B + 3 < μ₁.store.length := by rw [f₁.length_eq]; exact alive
  have row := rotateRowsOn_writes_word (τ := τ) (t := W) (a := T) (c := C) (s := D)
    (j0 := j) (nc := n - j) hS hk (by omega) T₁ c₁ d₁
    (Fp.disj_inBlock_of_ne (by dsimp [T, C]; omega))
    (Fp.disj_inBlock_of_ne (by dsimp [T, D]; omega))
    (by dsimp [W, T]; omega) (by dsimp [W, C]; omega) (by dsimp [W, D]; omega) hW₁
  refine row.frame_seq_le rfl (by simp [ρ, Operand.evalList, Operand.eval, IExp.eval, Env.frame,
    T, C, D, W]) (by simp [Mem.Live, T, C, D, W]; omega) ?_ ?_
  · exact sup_le (Fp.inBlock_le_sup_above le_rfl) (Fp.inBlock_le_sup_above (by dsimp [W]; omega))
  intro μ₂ f₂ ⟨pos₂, T₂⟩
  rw [eqn] at T₂
  have sep₂ (b o l : ℕ) (hb : b ≠ B) (hw : b ≠ W.1) :
      Fp.Disj (Store.inBlock T.1 T.2 (2 * (m * n)) ⊔ Store.inBlock W.1 W.2 10)
        (Store.inBlock b o l) :=
    Fp.disj_sup_left.mpr ⟨Fp.disj_inBlock_of_ne hb.symm, Fp.disj_inBlock_of_ne hw.symm⟩
  have U₂ := U₁.of_eqOff f₂ (sep₂ _ _ _ (by omega) (by dsimp [W]; omega))
  have c₂ := f₂.keep (Store.readsOnly_readBlock _ _ _ _)
    (sep₂ _ _ _ (by dsimp [C]; omega) (by dsimp [C, W]; omega)) c₁
  have d₂ := f₂.keep (Store.readsOnly_readBlock _ _ _ _)
    (sep₂ _ _ _ (by dsimp [D]; omega) (by dsimp [D, W]; omega)) d₁
  have hW₂ : 10 ≤ μ₂.store.len W.1 := by rw [f₂.len_eq]; exact hW₁
  have alive₂ : B + 3 < μ₂.store.length := by rw [f₂.length_eq]; exact alive₁
  apply Writes.seq_assoc_iff.mp
  refine (clearPivot_writes (b := T) (ρ := ρ) (τ := τ) hS hz k next j S.r ?_ ?_ T₂).seq_le ?_ ?_
  · simp [ρ, Operand.eval, IExp.eval, Env.frame, T, C, D, W, adj, Nat.add_assoc]
  · simp [ρ, Operand.eval, IExp.eval, Env.frame, T, C, D, W, adj, Nat.add_assoc]
  · exact Fp.inBlock_le_sup_above le_rfl
  intro μ₃ f₃ ⟨pos₃, T₃⟩
  have U₃ := U₂.of_eqOff f₃ (Fp.disj_inBlock_of_ne (by dsimp [T]; omega))
  have c₃ := f₃.keep (Store.readsOnly_readBlock _ _ _ _)
    (Fp.disj_inBlock_of_ne (by dsimp [T, C]; omega)) c₂
  have d₃ := f₃.keep (Store.readsOnly_readBlock _ _ _ _)
    (Fp.disj_inBlock_of_ne (by dsimp [T, D]; omega)) d₂
  have hW₃ : 10 ≤ μ₃.store.len W.1 := by rw [f₃.len_eq]; exact hW₂
  have alive₃ : B + 3 < μ₃.store.length := by rw [f₃.length_eq]; exact alive₂
  have col := rotateColumnsOn_writes_word (τ := τ) (t := W) (a := q) (c := C) (s := D)
    (i0 := 0) (nr := m) hS hk (by omega) U₃ c₃ d₃
    (Fp.disj_inBlock_of_ne (by dsimp [C]; omega))
    (Fp.disj_inBlock_of_ne (by dsimp [D]; omega))
    (by dsimp [W]; omega) (by dsimp [W, C]; omega) (by dsimp [W, D]; omega) hW₃
  apply (col.in_frame rfl (by
    simp [ρ, Operand.evalList, Operand.eval, IExp.eval, Env.frame, T, C, D, W])
    (by simp [Mem.Live, C, D, W]; omega)).mono
  · exact sup_le le_sup_left (Fp.inBlock_le_sup_above (by dsimp [W]; omega))
  intro μ₄ f₄ ⟨pos₄, U₄⟩
  rw [eqn] at U₄
  exact ⟨pos₄.trans (pos₃.trans (pos₂.trans pos₁)), T₃.of_eqOff f₄ (Fp.disj_sup_left.mpr
    ⟨Fp.disj_inBlock_of_ne (by dsimp [T]; omega), Fp.disj_inBlock_of_ne (by dsimp [T, W]; omega)⟩),
    U₄⟩

end NLAlib.GivensQR
