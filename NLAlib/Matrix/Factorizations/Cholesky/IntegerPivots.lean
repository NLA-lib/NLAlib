/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.Cholesky.PivotedResources
public import NLAlib.Ops.Logic.TypedRoutine
public import NLAlib.Ops.Profiles.ScalarInteger

/-!
# Diagonally pivoted Cholesky with integer swap partners

The actual first-maximum diagonal selector records its choices in a bounded integer history.

## Main results

* `NLAlib.Cholesky.IntegerPivots.factor` runs the factorization on a scalar source and factor.
* `NLAlib.Cholesky.IntegerPivots.factor_post` identifies the Gram factor and row history.
-/

@[expose] public section

namespace NLAlib.Cholesky.IntegerPivots

open Ops

/-- Use the shared numerical pivot profile on scalar A, scalar L and the unsigned swap log. -/
def factor {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w) (L : KernelLimits)
    (τ : Tape (TypedMemory.Word V)) (n : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run PivotedCertification.program ![P.scalar, P.scalar, IntegerMemory.indexFormat w] L τ ![n] m

/-- On a positive semidefinite input, the native output blocks satisfy the diagonal pivot,
permutation and Gram factor identities of the numerical routine. -/
theorem factor_post {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w)
    [Inhabited (V P.scalar)] (M : Machine (V P.scalar)) (dec : V P.scalar → ℝ)
    (hM : ExactModel dec M) (hop : P.scalars.operation = M.fn)
    (hc : ∀ q xs, P.scalars.compare q xs = some (q.fn dec xs))
    {n : ℕ} {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {m : Mem (TypedMemory.Word V)}
    {out} {as : List (TypedMemory.Word V)} (ha : m.store.readBlock 0 0 (n * n) = some as)
    (hpsd : (decodeMatrix dec n n (as.map (P.decode M))).PosSemidef)
    (room : n * n ≤ m.store.len 1 ∧ n ≤ m.store.len 2) (hr : factor P L τ n m = .ok out) :
    ∃ ys, out.mem.readBlocks [(1, 0), (2, 0)] [n * n, n] = some ys ∧
      (pivotedRightLookingSpec M dec).post [n] ((τ.mapWords (P.decode M)).shift m.pos)
        [as.map (P.decode M)] (ys.map (List.map (P.decode M))) := by
  obtain ⟨hd, run⟩ := P.typed_of_run (p := PivotedCertification.program) hr
  have maps := P.mapsWords M dec hd hop hc (hM.isExactNatLit _)
  obtain ⟨hs, hl, hcmp, hi⟩ := ScalarIndex.interp_contracts M dec
  have meets := pivotedRightLooking_meets hs hl hcmp hi hM
  have inputs : m.readBlocks [(0, 0)] [n * n] = some [as] := Mem.readBlocks_of_cons ha rfl
  exact (meets.post_of_typedRun maps ⟨rfl, rfl⟩ rfl rfl rfl run inputs hpsd
    (show m.Room [(1, 0), (2, 0)] [n * n, n] from by simpa [Mem.Room] using room)).2

end NLAlib.Cholesky.IntegerPivots
