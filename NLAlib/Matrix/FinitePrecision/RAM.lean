/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.BinaryFloatCarrier
public import NLAlib.Ops.RAM.Machine
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# RAM data arithmetic with a bounded binary exponent

The address file keeps its independent width. A scalar instruction computes its exact real
target, checks the domain and applies the finite-format quantizer, with gradual underflow.
A conversion from an index rounds the integer by the same rule. Comparisons use represented
values, and conversion back into an address is unavailable.

## Main results

* `boundedBinary` supplies the RAM arithmetic.
* `boundedBinary_binary_spec` gives its domain, range and decoded result.
* `boundedBinary_binary_error` gives mixed relative and absolute error on success.
-/

@[expose] public section

namespace NLAlib.RAM

open Computation

variable (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits) (r : ℝ → ℤ)
  (hr : ∀ x, AbsRelErr 0 (1 / 2) x (r x : ℝ))

/-- Data backend on the finite carrier of represented real values. Out-of-range exact
results, division by zero and square roots of negative values fault. -/
noncomputable def boundedBinary : Arithmetic (BinaryFloat fmt) where
  binary op a b := (realRAM.binary op a.val b.val).bind (binaryFloatQuantize fmt he r hr)
  sqrt a := (realRAM.sqrt a.val).bind (binaryFloatQuantize fmt he r hr)
  less a b := realRAM.less a.val b.val
  ofIndex n := binaryFloatQuantize fmt he r hr n
  toIndex _ := none

private theorem quantize_spec {x : ℝ} {z : BinaryFloat fmt} :
    binaryFloatQuantize fmt he r hr x = some z ↔
      |x| ≤ fmt.maxFinite ∧ z.val = binaryFloatRound fmt r x := by
  classical
  by_cases hx : |x| ≤ fmt.maxFinite
  · obtain ⟨v, hv⟩ := exists_binaryFloatQuantize_eq_some_of_abs_le fmt he r hr hx
    rw [hv, Option.some.injEq, ← val_eq_binaryFloatRound_of_binaryFloatQuantize hv]
    exact ⟨fun h => ⟨hx, h ▸ rfl⟩, fun h => Subtype.ext h.2.symm⟩
  · simp [binaryFloatQuantize, hx]

/-- Admission of a binary instruction exactly characterizes its defined exact target,
the format range, and the rounded word. -/
theorem boundedBinary_binary_spec (op : Binary) (a b z : BinaryFloat fmt) :
    (boundedBinary fmt he r hr).binary op a b = some z ↔
      ∃ x, realRAM.binary op a.val b.val = some x ∧ |x| ≤ fmt.maxFinite ∧
        z.val = binaryFloatRound fmt r x := by
  simp only [boundedBinary, Option.bind_eq_some_iff, quantize_spec]

/-- Square root uses the same range and rounding contract as binary arithmetic. -/
theorem boundedBinary_sqrt_spec (a z : BinaryFloat fmt) :
    (boundedBinary fmt he r hr).sqrt a = some z ↔
      ∃ x, realRAM.sqrt a.val = some x ∧ |x| ≤ fmt.maxFinite ∧
        z.val = binaryFloatRound fmt r x := by
  simp only [boundedBinary, Option.bind_eq_some_iff, quantize_spec]

/-- Successful arithmetic meets the finite-format error bound, including subnormal results. -/
theorem boundedBinary_binary_error {op : Binary} {a b z : BinaryFloat fmt}
    (h : (boundedBinary fmt he r hr).binary op a b = some z) :
    ∃ x, realRAM.binary op a.val b.val = some x ∧
      AbsRelErr ((2 : ℝ)⁻¹ ^ fmt.mantissaBits) ((2 : ℝ) ^ fmt.minExponent / 2) x z.val := by
  obtain ⟨x, target, _, rounded⟩ := (boundedBinary_binary_spec fmt he r hr op a b z).mp h
  exact ⟨x, target, rounded ▸ absRelErr_binaryFloatRound fmt hr x⟩

/-- A faithful one-word storage representation at any width with enough bit patterns.
Enumeration of the finite carrier supplies the encoding. A concrete layout and implementation
of arithmetic can supply their own encoding to the copy reduction. -/
noncomputable def wordEncoding (format : Float.Model.Format) (w : ℕ)
    (room : Nat.card (BinaryFloat format) ≤ 2 ^ w) : BinaryFloat format ↪ BitVec w := by
  let _ := finite_binaryFloat format
  let e := Finite.equivFin (BinaryFloat format)
  refine ⟨fun x => BitVec.ofFin ⟨(e x).val, (e x).isLt.trans_le room⟩, ?_⟩
  intro x y eqn
  have h := congrArg (@BitVec.toNat w) eqn
  exact e.injective (Fin.ext h)

end NLAlib.RAM
