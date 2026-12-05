/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.LU.IntegerPivots
public import NLAlib.Matrix.Factorizations.LU.ScaledRoutine
public import NLAlib.Ops.Logic.TypedRoutine

/-!
# Pivoted LU on typed scalar and integer memory

Successful typed factorizations meet the numerical specifications of their pivot policies.
The input matrix can contain zero pivots. Integer loads and copies retain the exact stored
partner, independently of scalar operation costs.

## Main results

* `NLAlib.LU.IntegerPivots.factor_post` proves the numerical specification of all five
  policies on the actual typed output blocks.
* `NLAlib.LU.IntegerPivots.history_of_factor` identifies each native unsigned pivot word
  with the corresponding swap in the factor identity.
-/

@[expose] public section

namespace NLAlib.LU.IntegerPivots

open Ops

variable {V : StorageFormat → Type} {w : ℕ}

/-- The numerical specification belonging to a pivot policy, including the canonical
factors, permutation histories and any bounds guaranteed by that policy. -/
def Policy.spec {K : Type} [Inhabited K] (dec : K → ℝ) : Policy → Routine.Spec K
  | .partialPivot => factorPartialSpec dec
  | .scaled => factorScaledSpec dec
  | .threshold t => factorThresholdSpec dec t
  | .complete => factorCompleteSpec dec
  | .rook => factorPivotedSpec dec 1 false

/-- The accepted threshold interval, required only for the threshold policy. -/
def Policy.valid : Policy → Prop
  | .threshold t => 0 < t ∧ t ≤ 1
  | _ => True

/-- The exact numerical LU theorem for each policy, on the native outputs of its finite run.
The only scalar input is the source matrix. The remaining buffers hold factors and indices. -/
theorem factor_post (P : ScalarInteger.Profile V w) [Inhabited (V P.scalar)]
    (policy : Policy) (valid : policy.valid)
    (M : Machine (V P.scalar)) (dec : V P.scalar → ℝ) (hM : ExactModel dec M)
    (hop : P.scalars.operation = M.fn)
    (hc : ∀ q xs, P.scalars.compare q xs = some (q.fn dec xs))
    {n : ℕ} {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {m : Mem (TypedMemory.Word V)}
    {out} {as : List (TypedMemory.Word V)} (ha : m.store.readBlock 0 0 (n * n) = some as)
    (room : m.Room (policy.routine.writeArgs (slots policy.buffers)) (policy.routine.writeLens [n]))
    (hr : factor P policy L τ n m = .ok out) :
    ∃ ys, out.mem.readBlocks (policy.routine.outArgs (slots policy.buffers))
        (policy.routine.outLens [n]) = some ys ∧
      (policy.spec dec).post [n] ((τ.mapWords (P.decode M)).shift m.pos)
        [as.map (P.decode M)] (ys.map (List.map (P.decode M))) := by
  obtain ⟨hd, run⟩ := P.typed_of_run (p := policy.routine.close 1 policy.buffers) hr
  have maps := P.mapsWords M dec hd hop hc (hM.isExactNatLit _)
  obtain ⟨hs, hl, hcmp, hi⟩ := ScalarIndex.interp_contracts M dec
  have copy : IsIndexCopy (ScalarIndex.interp M dec) :=
    Interp.ofFns_isFn (Tst := ScalarIndex.Queries) (ScalarIndex.functions M)
      .total (.inr .copy) AnyOperands
  have meets : policy.routine.Meets (ScalarIndex.interp M dec) (policy.spec dec) := by
    cases policy with
    | partialPivot => exact factorPartial_meets hs hcmp hl hi hM
    | scaled => exact factorScaled_meets hs hcmp hl hi hM
    | threshold t => exact factorThreshold_meets t valid.1 valid.2 hs hcmp hl copy hi hM
    | complete => exact factorComplete_meets hs hcmp hl copy hi hM
    | rook => exact factorRook_meets hs hcmp hl copy hi hM
  have input : m.readBlocks [(0, 0)] [n * n] = some [as] := Mem.readBlocks_of_cons ha rfl
  exact (meets.post_of_typedRun maps (by cases policy <;> exact ⟨rfl, rfl⟩)
    (by cases policy <;> rfl) (by cases policy <;> rfl) (by cases policy <;> rfl)
    run (by cases policy <;> exact input) (by cases policy <;> trivial) room).2

/-- The exact unsigned values in the output history are the swap partners of the
factorization. Their permutation gives the factor identity on the actual numerical output. -/
theorem history_of_factor (P : ScalarInteger.Profile V w) [Inhabited (V P.scalar)]
    (M : Machine (V P.scalar)) (dec : V P.scalar → ℝ) (hM : ExactModel dec M)
    (hop : P.scalars.operation = M.fn)
    (hc : ∀ q xs, P.scalars.compare q xs = some (q.fn dec xs))
    {n : ℕ} {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {m : Mem (TypedMemory.Word V)}
    {out} {as : List (TypedMemory.Word V)}
    (ha : m.store.readBlock 0 0 (n * n) = some as)
    (hroom : n * n ≤ m.store.len 1 ∧ n * n ≤ m.store.len 2 ∧ n ≤ m.store.len 3)
    (hr : factor P .partialPivot L τ n m = .ok out) :
    ∃ ls us, ∃ p : Fin n → Fin n,
      out.mem.store.readBlock 1 0 (n * n) = some ls ∧
      out.mem.store.readBlock 2 0 (n * n) = some us ∧
      (∀ i : Fin n, ∃ v, out.mem.store.get 3 i.val = some ⟨IntegerMemory.indexFormat w, v⟩ ∧
        (P.unsigned v).val = (p i).val) ∧ (∀ i, i ≤ p i) ∧
      let matrix := fun xs => decodeMatrix dec n n (xs.map (P.decode M))
      IsLU ((matrix as).submatrix (luPivotPermutation p n) id) (matrix ls) (matrix us) := by
  have room : m.Room [(1, 0), (2, 0), (3, 0)] [n * n, n * n, n] := by
    simpa [Mem.Room] using hroom
  obtain ⟨hb, hblocks, hspec⟩ := factor_post P .partialPivot trivial M dec hM hop hc ha room hr
  obtain ⟨_, _, _, ls, us, hs, he, hl, hu, hh, rfl⟩ := Mem.readBlocks_three hblocks
  cases he
  obtain ⟨p, hp, hactive, _, _, hlu, _⟩ := hspec
  refine ⟨ls, us, p, hl, hu, ?_, hactive, hlu⟩
  obtain ⟨hd, hrun⟩ := P.typed_of_run (p := PartialCertification.program) hr
  have hfit := (TypedMemory.checked_of_run hrun).2.1
  obtain ⟨hlen, hget⟩ := Store.readBlock_eq_some_iff.mp hh
  intro i
  have hi : i.val < hs.length := by simp [hlen]
  have hword : hs[i.val]? = some hs[i.val] := List.getElem?_eq_getElem hi
  have hcell : out.mem.store.get 3 i.val = some hs[i.val] := by
    simpa [hword] using hget i.val i.isLt
  have htag := TypedMemory.format_of_get hfit (3 : Fin 4) hcell
  generalize hz : hs[i.val] = x at hword hcell htag
  rcases x with ⟨f, v⟩
  change f = IntegerMemory.indexFormat w at htag
  subst f
  refine ⟨v, hcell, ?_⟩
  have hx := hp i
  change dec ((hs.map (P.decode M)).getD i.val default) = ((p i).val : ℝ) at hx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, hword, Option.map_some,
    Option.getD_some] at hx
  simpa [ScalarInteger.Profile.decode, hd, hM.lit] using hx

end NLAlib.LU.IntegerPivots
