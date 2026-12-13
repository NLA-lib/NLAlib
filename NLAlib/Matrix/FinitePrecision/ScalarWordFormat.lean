/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Data.Fintype.Lattice
public import NLAlib.Matrix.FinitePrecision.OpsBinaryFinite
public import NLAlib.Ops.Profiles.ScalarArithmetic

/-!
# Stored binary words for scalar arithmetic profiles

A bounded binary layout supplies the finite word carrier for the scalar profiles.
Nearest rounding is chosen once for the format. The usual error bound includes the
smallest subnormal spacing and holds independently of the tie choice.

## Main results

* `NLAlib.Ops.BinaryFinite.wordFormat` instantiates the scalar profiles on represented words.
* `NLAlib.Ops.BinaryFinite.nearest_error` bounds rounding error inside the format range.
-/

@[expose] public section

namespace NLAlib.Ops.BinaryFinite

open Computation ScalarArithmetic

/-- A bounded binary format has a word minimizing the absolute rounding error. -/
theorem exists_nearest (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits) (x : ℝ) :
    ∃ w : BinaryFloat fmt, ∀ y : BinaryFloat fmt, |w.val - x| ≤ |y.val - x| := by
  let := finite_binaryFloat fmt
  let : Nonempty (BinaryFloat fmt) := ⟨zero fmt he⟩
  exact Finite.exists_min (fun w : BinaryFloat fmt => |w.val - x|)

/-- Stored binary words of a specified layout, with a fixed nearest tie choice. -/
noncomputable def wordFormat (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits) :
    WordFormat (BinaryFloat fmt) where
  decode := Subtype.val
  finite := finite_binaryFloat fmt
  dyadic w := by
    obtain ⟨m, e, _, _, _, h⟩ := w.property
    exact ⟨m, e, h⟩
  zero := zero fmt he
  decode_zero := rfl
  neg w := ⟨-w.val, w.property.neg⟩
  decode_neg _ := rfl
  nearest x := (exists_nearest fmt he x).choose
  nearest_le x := (exists_nearest fmt he x).choose_spec

/-- A nearest represented word has at most the in-range error of binary quantization. -/
theorem nearest_error (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits)
    {x : ℝ} (hx : |x| ≤ fmt.maxFinite) :
    AbsRelErr ((2 : ℝ)⁻¹ ^ fmt.mantissaBits) ((2 : ℝ) ^ fmt.minExponent / 2)
      x ((wordFormat fmt he).nearest x).val := by
  let r : ℝ → ℤ := _root_.round
  have hr : ∀ x, AbsRelErr 0 (1 / 2) x (r x : ℝ) :=
    fun x => by simpa only [r, AbsRelErr, zero_mul, zero_add] using abs_sub_round x
  let y : BinaryFloat fmt := ⟨binaryFloatRound fmt r x, isBinaryRep_binaryFloatRound fmt he hr hx⟩
  have h := (wordFormat fmt he).nearest_le x y
  change |((wordFormat fmt he).nearest x).val - x| ≤ |binaryFloatRound fmt r x - x| at h
  rw [abs_sub_comm _ x, abs_sub_comm _ x] at h
  exact h.trans (absRelErr_binaryFloatRound fmt hr x)

end NLAlib.Ops.BinaryFinite
