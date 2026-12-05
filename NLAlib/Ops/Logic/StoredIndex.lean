/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.IntegerMemory
public import NLAlib.Ops.Logic.IndexLiteral

/-!
# Writing one representable index literal

A backend can enforce its integer range at the instruction boundary.

## Main results

* `NLAlib.Ops.IntegerMemory.writesIndexWord` gives the exact unsigned value stored by a
  successful literal instruction, for every representable dimension.
-/

@[expose] public section

namespace NLAlib.Ops

variable {Op Tst K : Type}

/-- The instruction stores this particular dimension in one cell. A finite model can
provide this rule at every representable dimension while rejecting larger dimensions. -/
def WritesIndexWord [Has IndexOp Op] (I : Interp Op Tst K) (n : ℕ) (word : K) : Prop :=
  ∀ {τ : Tape K} {ρ : Env} {m : Mem K} {e : IExp} {out : Operand} {z : ℕ × ℕ},
    e.eval ρ.idx = some n → out.eval ρ = some z → z.2 < m.store.len z.1 →
      Writes .total I τ (.call (Has.inj IndexOp.lit) [e] [] [out]) ρ
        (Store.inBlock z.1 z.2 1) (fun m' => m'.pos = m.pos ∧ m'.store.get z.1 z.2 = some word) m

/-- Homogeneous mathematical models obtain a stored word from their literal contract. -/
theorem IsIndexLit.writesIndexWord [Has IndexOp Op] {I : Interp Op Tst K} {M : Machine K}
    (h : IsIndexLit M I) (n : ℕ) : WritesIndexWord I n (M.lit n) :=
  fun he ho hz => writes_indexLit h he ho hz

namespace IntegerMemory

/-- On a typed backend, storing a representable dimension produces its unsigned encoding
directly. The scalar operations and their precision are arbitrary. -/
theorem writesIndexWord {V : StorageFormat → Type} {w : ℕ}
    {R : ResourceModel Op Tst} (F : TypedMemory.Model V R)
    (u : V (indexFormat w) ≃ Fin (2 ^ w)) (C : DimensionCast V) (n : Fin (2 ^ w)) :
    WritesIndexWord (model F u C).machine.abstractInterp n.val ⟨indexFormat w, u.symm n⟩ := by
  let B := (model F u C).machine
  let lit : Op ⊕ IndexOp := .inr .lit
  have hc : B.abstractInterp.IsFn .total lit (B.operation lit) AnyOperands :=
    Interp.ofFns_isFn (Tst := Tst ⊕ IdxTst) B.operation .total lit AnyOperands
  intro τ ρ m e out z he ho hz
  have hf : (B.operation lit).fn [n.val] [] [] = some [[⟨indexFormat w, u.symm n⟩]] := by
    change ((store u n.val).bind (fun x => some ([x], ()))).bind
      (fun xs => some (TypedMemory.pack (fs := [indexFormat w]) xs)) = _
    rw [show store u n.val = some (u.symm n) from dif_pos n.isLt]
    rfl
  refine (writes_call_cell hc (d := [n.val]) (a := []) (k := 0)
    (by simp [IExp.evalList, he]) rfl (by simp [Operand.evalList, ho]) rfl rfl rfl
    trivial (fun _ => ?_)).mono le_rfl ?_
  · refine ⟨?_, ⟨[], rfl, [[⟨indexFormat w, u.symm n⟩]], hf, rfl⟩, hz⟩
    simpa using Store.lt_length_of_lt_len hz
  · rintro m' _ ⟨hp, xs, v, hx, hv, hrel⟩
    change some [] = some xs at hx
    cases hx
    change (B.operation lit).fn [n.val] [] [] = some [[v]] at hrel
    rw [hf] at hrel
    cases hrel
    exact ⟨by simpa using hp, hv⟩

end IntegerMemory

end NLAlib.Ops
