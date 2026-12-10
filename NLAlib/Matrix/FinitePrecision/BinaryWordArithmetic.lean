/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.ScalarWordFormat
public import NLAlib.Ops.Profiles.NearestMachine

/-!
# Mixed accuracy of the stored binary scalar machine

The format supplies the nearest-word interpretation used in each scalar operation.
Its roundoff bound includes a half-subnormal absolute term.

## Main results

* `NLAlib.Ops.BinaryFinite.machine_mixed` certifies the scalar machine on the finite interval.
* `NLAlib.Ops.BinaryFinite.inRange_of_abs_le` proves that every value in that interval is admitted.
-/

@[expose] public section

namespace NLAlib.Ops.BinaryFinite

open ScalarArithmetic

/-- The actual nearest-value scalar word functions obey the finite layout's mixed
error bound on the declared interval. -/
theorem machine_mixed (fmt : Float.Model.Format) (he : 2 ≤ fmt.exponentBits) :
    let F := wordFormat fmt he
    MixedModel ((2 : ℝ)⁻¹ ^ fmt.mantissaBits) ((2 : ℝ) ^ fmt.minExponent / 2)
      F.decode F.machine (fun t => |t| ≤ fmt.maxFinite) := by
  dsimp only
  constructor
  · positivity
  · positivity
  · intro q h
    exact (abs_sub_comm _ _).trans_le (nearest_error fmt he h)
  · intro a b h
    exact (abs_sub_comm _ _).trans_le (nearest_error fmt he h)
  · intro a b h
    exact (abs_sub_comm _ _).trans_le (nearest_error fmt he h)
  · intro a b h
    exact (abs_sub_comm _ _).trans_le (nearest_error fmt he h)
  · intro a b _ h
    exact (abs_sub_comm _ _).trans_le (nearest_error fmt he h)
  · intro a
    rfl
  · intro a _ h
    let x := Real.sqrt a.val
    change |((wordFormat fmt he).nearest x).val - x| ≤ _ * x + _
    have hh := nearest_error fmt he (x := x) h
    change |x - _| ≤ _ * |x| + _ at hh
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    exact (abs_sub_comm _ _).trans_le hh

/-- Every target inside the finite layout's magnitude bound is accepted by the
checked scalar operations on its represented-value carrier. -/
theorem inRange_of_abs_le {fmt : Float.Model.Format} (he : 2 ≤ fmt.exponentBits) {t : ℝ}
    (ht : |t| ≤ fmt.maxFinite) : (wordFormat fmt he).inRange t := by
  let : Fact (2 ≤ fmt.exponentBits) := ⟨he⟩
  have hmax : Computation.IsBinaryRep fmt fmt.maxFinite := by
    refine ⟨(2 : ℤ) ^ fmt.mantissaBits - 1, fmt.maxExponentBound, ?_,
      fmt.minExponent_le_maxExponentBound, ?_, ?_⟩
    · have h₁ : (1 : ℤ) ≤ 2 ^ fmt.mantissaBits := by
        exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ fmt.mantissaBits)
      rw [abs_of_nonneg (by omega)]
      omega
    · simp [Float.Model.Format.maxExponentBound]
    · simp [Float.Model.Format.maxFinite]
  refine ⟨⟨_, hmax⟩, ?_⟩
  simpa only [wordFormat, abs_of_pos fmt.maxFinite_pos] using ht

end NLAlib.Ops.BinaryFinite
