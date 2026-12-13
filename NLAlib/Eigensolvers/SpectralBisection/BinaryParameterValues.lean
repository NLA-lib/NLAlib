/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryScheduleAccuracy

/-!
# Individual words emitted by Shah's parameter selection

A checked finite trace reveals the exact word operations contributing to the five public
setup outputs, including the tolerance clamp and conversion of the final iteration cap.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace.tolerance_eq_min` expresses the
  actual stored tolerance in the input request and the computed divisor.
* `NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace.cap_eq_ceil` gives the emitted cap
  as an exact integer ceiling of the stored, rounded budget.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace

open Ops ScalarArithmetic

variable {K : Type} {F : WordFormat K} {n : ℕ} {δ p : K}

private theorem member {ρ : Env} {sem : ParameterOp → List K → Option K}
    {word : ℕ × ℕ → K} {required allowed known : List (ℕ × ℕ)}
    {ops : List (ScalarIns ParameterOp)}
    (h : scheduleTraceChecks ρ sem word required allowed known ops)
    {ins : ScalarIns ParameterOp} (hi : ins ∈ ops) :
    sem ins.op (((Operand.evalList ρ ins.ins).getD []).map word) =
      some (word ((ins.out.eval ρ).getD (0, 0))) := by
  induction ops generalizing known with
  | nil => cases hi
  | cons i rest ih =>
    obtain rfl | hi := List.mem_cons.mp hi
    · exact h.2.2.2.2.1
    · exact ih h.2.2.2.2.2 hi

/-- The checked operand equation for any one of the fixed schedule instructions. -/
theorem instruction (s : ParameterTrace F n δ p) (i : Fin scheduleParameterInstructions.length) :
    let op := scheduleParameterInstructions[i]
    let ρ := (parameterFrame n).pushBuf 10
    parameterWord F op.op (((Operand.evalList ρ op.ins).getD []).map s.word) =
      some (s.word ((op.out.eval ρ).getD (0, 0))) :=
  member s.instructions (List.getElem_mem _)

private theorem nearest_of_round {x : ℝ} {w : K} (h : F.round x = some w) :
    w = F.nearest x := by
  unfold WordFormat.round at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

private theorem decode_nearest_of_rep (F : WordFormat K) {x : ℝ} (h : ∃ w, F.decode w = x) :
    F.decode (F.nearest x) = x := by
  obtain ⟨w, hw⟩ := h
  have h := F.nearest_le x w
  rwa [hw, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h

private theorem decode_of_integer {F : WordFormat K} {e : ℤ} {w : K}
    (h : F.integer e = some w) : F.decode w = e := by
  obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.mp h
  split at hv
  · cases hv; assumption
  · cases hv

private theorem decode_of_round {F : WordFormat K} {x : ℝ} {w : K}
    (h : F.round x = some w) (rep : ∃ a, F.decode a = x) : F.decode w = x := by
  rw [nearest_of_round h, decode_nearest_of_rep F rep]

/-- The exponent-plus-two instruction is exact when two and the integral sum have a
representation. Its actual exponent extraction and intermediate roundings are included. -/
theorem upperWord_eq {x y : K} (h : upperWord F x = some y) (pos : 0 < F.decode x)
    (two : ∃ a, F.decode a = 2) (sum : ∃ a, F.decode a = binaryLogUpper (F.decode x)) :
    F.decode y = binaryLogUpper (F.decode x) := by
  obtain ⟨e, hex, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨twoWord, htwo, add⟩ := Option.bind_eq_some_iff.mp rest
  have exponent : F.integer (Int.log 2 (F.decode x)) = some e := by
    simpa [binaryPrimitive, binary, applyWord, pos.ne', abs_of_pos pos] using hex
  change F.round (F.decode e + F.decode twoWord) = some y at add
  rw [decode_of_integer exponent, decode_of_round htwo two] at add
  exact decode_of_round add sum

/-- The emitted radius is one in any format containing a word representing one. -/
theorem unit_eq_one (s : ParameterTrace F n δ p) (one : ∃ w, F.decode w = 1) :
    F.decode (s.word (6, 0)) = 1 := by
  have h : F.round 1 = some (s.word (6, 0)) := by
    simpa only [parameterWord, basicWord, basic, applyWord, Rat.cast_one] using
      (show parameterWord F (.constant 1) [] = some (s.word (6, 0)) from
        s.instruction ⟨0, by decide⟩)
  rw [nearest_of_round h, decode_nearest_of_rep F one]

/-- Tolerance selection is the minimum of the two rounded values: the fixed cutoff
and the external request divided by the stored dimensional scaling factor. -/
theorem tolerance_eq_min (s : ParameterTrace F n δ p) :
    F.decode (s.word (6, 1)) = min (F.decode (F.nearest (1 / 32768)))
      (F.decode (F.nearest (F.decode δ / F.decode (s.word (10, 15))))) := by
  have cutoff : F.round ((1/32768 : ℚ) : ℝ) = some (s.word (10, 10)) :=
    s.instruction ⟨9, by decide⟩
  have quotient : (if F.decode (s.word (10, 15)) = 0 then none else
      F.round (F.decode (s.word (1, 0)) / F.decode (s.word (10, 15)))) =
      some (s.word (10, 16)) := s.instruction ⟨15, by decide⟩
  have choose : some (if F.decode (s.word (10, 10)) ≤ F.decode (s.word (10, 16))
      then s.word (10, 10) else s.word (10, 16)) = some (s.word (6, 1)) :=
    s.instruction ⟨16, by decide⟩
  split at quotient <;> try contradiction
  have hc := nearest_of_round cutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hc
  rw [s.delta] at quotient
  rw [← Option.some.inj choose, ← hc, ← nearest_of_round quotient]
  split
  · rename_i le; exact (min_eq_left le).symm
  · rename_i lt; exact (min_eq_right (le_of_not_ge lt)).symm

/-- The emitted integer depth is exactly the exponent-plus-two estimate and the five extra
levels when the small integer constants, extracted estimate and final sum can be represented. -/
theorem depth_eq (s : ParameterTrace F n δ p) (pos : 1 ≤ F.decode (s.word (10, 18)))
    (two : ∃ a, F.decode a = 2) (five : ∃ a, F.decode a = 5)
    (logRep : ∃ a, F.decode a = binaryLogUpper (F.decode (s.word (10, 18))))
    (sumRep : ∃ a, F.decode a = binaryLogUpper (F.decode (s.word (10, 18))) + 5) :
    F.decode (s.word (7, 0)) = binaryLogUpper (F.decode (s.word (10, 18))) + 5 := by
  have hu : upperWord F (s.word (10, 18)) = some (s.word (10, 19)) :=
    s.instruction ⟨18, by decide⟩
  have hc : F.integer ⌈F.decode (s.word (10, 19))⌉ = some (s.word (10, 20)) :=
    s.instruction ⟨19, by decide⟩
  have hf : F.round ((5 : ℚ) : ℝ) = some (s.word (10, 3)) := s.instruction ⟨2, by decide⟩
  have add : F.round (F.decode (s.word (10, 20)) + F.decode (s.word (10, 3))) =
      some (s.word (7, 0)) := s.instruction ⟨20, by decide⟩
  norm_num only [Rat.cast_ofNat] at hf
  have hex := upperWord_eq hu (by linarith) two logRep
  have hceil : (⌈binaryLogUpper (F.decode (s.word (10, 18)))⌉ : ℤ) =
      Int.log 2 (F.decode (s.word (10, 18))) + 2 := by
    unfold binaryLogUpper
    exact_mod_cast Int.ceil_intCast (Int.log 2 (F.decode (s.word (10, 18))) + 2)
  rw [decode_of_integer hc, hex, hceil, Int.cast_add, Int.cast_ofNat,
    decode_of_round hf five] at add
  exact decode_of_round add sumRep

/-- A successfully emitted cap is exactly the ceiling of the final stored budget. -/
theorem cap_eq_ceil (s : ParameterTrace F n δ p) :
    F.decode (s.word (7, 1)) = (⌈F.decode (s.word (10, 63))⌉ : ℤ) := by
  have h : F.integer ⌈F.decode (s.word (10, 63))⌉ = some (s.word (7, 1)) :=
    s.instruction ⟨63, by decide⟩
  exact decode_of_integer h

end NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace
