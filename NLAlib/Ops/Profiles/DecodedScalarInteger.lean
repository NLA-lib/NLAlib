/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.ScalarInteger

/-!
# Real interpretation of bounded integer and numerical words

Native unsigned words denote their mathematical natural numbers. The scalar decoder acts only on
scalar cells. Numerical operations need to refine the mathematical machine only if their symbols
occur in the source, including operations that convert dimensions to numerical scalars.

## Main results

* `NLAlib.Ops.ScalarInteger.Profile.mapsRealOn` transfers a checked execution to real values.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarInteger

open TypedMemory

variable {V : StorageFormat → Type} {w : ℕ}

/-- The real value of a numerical cell or native unsigned index. -/
noncomputable def Profile.realValue (P : Profile V w) (dec : V P.scalar → ℝ) (x : Word V) : ℝ :=
  if h : x.1 = P.scalar then dec (h ▸ x.2)
  else if h : x.1 = IntegerMemory.indexFormat w then ((P.unsigned (h ▸ x.2)).val : ℝ)
  else 0

/-- A scalar cell is interpreted by its numerical decoder. -/
theorem Profile.realValue_scalar (P : Profile V w) (dec : V P.scalar → ℝ) (x : V P.scalar) :
    P.realValue dec ⟨P.scalar, x⟩ = dec x := dif_pos rfl

/-- An unsigned cell is interpreted directly, regardless of the range of the scalar type. -/
theorem Profile.realValue_index (P : Profile V w) (dec : V P.scalar → ℝ)
    (hd : IntegerMemory.indexFormat w ≠ P.scalar) (x : V (IntegerMemory.indexFormat w)) :
    P.realValue dec ⟨IntegerMemory.indexFormat w, x⟩ = ((P.unsigned x).val : ℝ) := by
  simp [Profile.realValue, hd]

/-- A real reference uses exact natural literals for indices. Other literals and all arithmetic
retain the chosen numerical machine's rounding. -/
noncomputable def realMachine (R : Machine ℝ) : Machine ℝ :=
  { R with lit := fun q => if q.den = 1 ∧ 0 ≤ q then (q : ℝ) else R.lit q }

/-- Making the reference natural literals exact preserves the relative-error model. -/
theorem stdModel_realMachine (R : Machine ℝ) {u : ℝ} (hu : 0 ≤ u) (h : StdModel u id R) :
    StdModel u id (realMachine R) := by
  refine ⟨?_, h.add, h.sub, h.mul, h.div, h.neg, h.sqrt⟩
  intro q
  change abs ((if q.den = 1 ∧ 0 ≤ q then (q : ℝ) else R.lit q) - q) ≤ u * _
  split
  · simpa using mul_nonneg hu (abs_nonneg (q : ℝ))
  · exact h.lit q

/-- Numerical laws for a real interpretation with mathematical literals. -/
abbrev Profile.NumericsOn (P : Profile V w) (excluded : ScalarIndex.Operation → Bool)
    (dec : V P.scalar → ℝ) (R : Machine ℝ) :=
  P.PrimitivesOn excluded dec (realMachine R) id

/-- Simulation for a selected source vocabulary, using native integer values in the reference
memory independently of the representable numerical scalar literals. -/
theorem Profile.mapsRealOn (P : Profile V w) (dec : V P.scalar → ℝ) (R : Machine ℝ)
    (hd : IntegerMemory.indexFormat w ≠ P.scalar) {excluded} (laws : P.NumericsOn excluded dec R) :
    P.kernel.machine.abstractInterp.MapsWordsOn excluded
      (P.realValue dec) (ScalarIndex.interp (realMachine R) id) := by
  apply P.mapsDecoded _ id dec _ (P.realValue_scalar dec) _ _ laws
  · intro x
    simp [P.realValue_index dec hd, realMachine]
  · intro n _
    simp [realMachine]

end NLAlib.Ops.ScalarInteger
