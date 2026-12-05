/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.LU.IntegerPivots
public import NLAlib.Matrix.Factorizations.LU.RoundedPartial
public import NLAlib.Ops.Logic.TypedRoutine
public import NLAlib.Ops.Profiles.DecodedScalarInteger

/-!
# Rounded partial-pivot LU with native unsigned histories

The reference machine interprets pivot words as exact natural numbers and numerical cells by the
scalar decoder. Only the scalar constants and arithmetic in the factorization need to agree with
the reference. No relation between the unsigned width and the scalar significand is required.

## Main results

* `NLAlib.LU.IntegerPivots.partial_rounded` gives the rounded factorization bound for actual
  scalar factors and the actual row permutation stored in native unsigned memory.
-/

@[expose] public section

namespace NLAlib.LU.IntegerPivots

open Ops

variable {V : StorageFormat → Type} {w : ℕ}

/-- Scalar instructions for partial pivoting, elimination, and copying the resulting factors. -/
def partialArithmetic : ScalarOp → Bool
  | .lit q => q == 0 || q == 1 || q == -1
  | .add | .mul | .div | .neg | .copy => true
  | _ => false

/-- Operations outside the partial-pivot factorization vocabulary. -/
def excludedPartial : ScalarIndex.Operation → Bool
  | .inl o => !partialArithmetic o
  | .inr .toScalar => true
  | .inr _ => false

/-- The actual factorization uses only its declared arithmetic and no index-to-scalar casts. -/
theorem partial_arithmetic_covers :
    PartialCertification.program.body.hasCall excludedPartial = false := by decide

/-- Numerical outputs and the unsigned pivot history satisfy the rounded partial-pivot LU
specification. All successful scalar operations and comparisons in this program have to agree
with the reference on their decoded operands. The real machine may implement rounded arithmetic. -/
theorem partial_rounded (P : ScalarInteger.Profile V w) (dec : V P.scalar → ℝ)
    (R : Machine ℝ) {u : ℝ} (std : StdModel u id R) (hu : 0 ≤ u)
    (ops : ∀ o, partialArithmetic o = true →
      (P.scalars.operation o).Refines dec ((ScalarInteger.realMachine R).fn o))
    (cmp : ∀ q xs v, P.scalars.compare q xs = some v → q.fn id (xs.map (List.map dec)) = v)
    {n : ℕ} {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {m : Mem (TypedMemory.Word V)}
    {out} {as : List (TypedMemory.Word V)}
    (ha : m.store.readBlock 0 0 (n * n) = some as)
    (room : n * n ≤ m.store.len 1 ∧ n * n ≤ m.store.len 2 ∧ n ≤ m.store.len 3)
    (hr : factor P .partialPivot L τ n m = .ok out) :
    ∃ ls us, ∃ p : Fin n → Fin n,
      out.mem.store.readBlock 1 0 (n * n) = some ls ∧
      out.mem.store.readBlock 2 0 (n * n) = some us ∧
      (∀ i : Fin n, ∃ x, out.mem.store.get 3 i.val = some ⟨IntegerMemory.indexFormat w, x⟩ ∧
        (P.unsigned x).val = (p i).val) ∧ (∀ i, i ≤ p i) ∧
      let matrix := fun xs => decodeMatrix id n n (xs.map (P.realValue dec))
      IsUnitLowerTriangular (matrix ls) ∧ (matrix us).IsUpperTriangular ∧
        (u < 1 → IsLUErr (Computation.roundingFactor (n + 4) u)
          ((matrix as).submatrix (luPivotPermutation p n) id) (matrix ls) (matrix us)) ∧
        ∀ i j : Fin n, |matrix ls i j| ≤ 1 + u := by
  obtain ⟨hd, run⟩ := P.typed_of_run (p := PartialCertification.program) hr
  have laws : P.NumericsOn excludedPartial dec R :=
    ⟨fun o h => ops o (by simpa [excludedPartial] using h), cmp, by intro h; contradiction⟩
  have maps := P.mapsRealOn dec R hd laws
  have he := maps.eval τ _ partial_arithmetic_covers _ (TypedMemory.eval_of_run run)
  obtain ⟨sc, lit, compare, idx⟩ := ScalarIndex.interp_contracts (ScalarInteger.realMachine R) id
  have nat : IsExactNatLit id (ScalarInteger.realMachine R) n := by
    intro k _
    simp [ScalarInteger.realMachine]
  have meets := Rounded.factorPartial_meets sc compare lit idx
    (ScalarInteger.stdModel_realMachine R hu std) hu nat
  have blocks : m.readBlocks [(0, 0)] [n * n] = some [as] :=
    Mem.readBlocks_of_cons ha (show m.readBlocks [] [] = some [] from rfl)
  have fit : m.Room [(1, 0), (2, 0), (3, 0)] [n * n, n * n, n] := by
    simpa [Mem.Room] using room
  obtain ⟨_, _, hb, post⟩ := meets.post_of_decodedEval ⟨rfl, rfl⟩ (by rfl) (by rfl) (by rfl)
    run he blocks (by exact le_rfl) fit
  obtain ⟨_, _, _, ls, us, hs, eq, hl, hU, hH, rfl⟩ := Mem.readBlocks_three hb
  cases eq
  obtain ⟨p, hp, active, lower, upper, residual, bound⟩ := post
  refine ⟨ls, us, p, hl, hU, ?_, active, lower, upper, residual, ?_⟩
  · have checked := (TypedMemory.checked_of_run run).2.1
    obtain ⟨len, get⟩ := Store.readBlock_eq_some_iff.mp hH
    intro i
    change hs.length = n at len
    have hi : i.val < hs.length := len.symm ▸ i.isLt
    have word : hs[i.val]? = some hs[i.val] := List.getElem?_eq_getElem hi
    have cell : out.mem.store.get 3 i.val = some hs[i.val] := by
      simpa [word] using get i.val i.isLt
    have tag := TypedMemory.format_of_get checked (3 : Fin 4) cell
    generalize hx : hs[i.val] = x at word cell tag
    rcases x with ⟨f, v⟩
    change f = IntegerMemory.indexFormat w at tag
    subst f
    refine ⟨v, cell, ?_⟩
    have hi' := hp i
    change (hs.map (P.realValue dec)).getD i.val default = ((p i).val : ℝ) at hi'
    simpa [List.getD_eq_getElem?_getD, word, P.realValue_index dec hd] using hi'
  · intro i j
    have hb := bound i j
    change |decodeMatrix id n n (ls.map (P.realValue dec)) i j| ≤ (1 + u) / 1 at hb
    simpa only [div_one] using hb

end NLAlib.LU.IntegerPivots
