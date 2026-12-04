/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.RAM
public import NLAlib.Ops.RAM.BinaryAdd
public import Mathlib.Algebra.Order.Round

/-!
# Represented binary values and their wide-word addition

The signed coefficient counts units of the smallest subnormal. Its admissible values
have a significand within the precision and an exponent within the finite format range.
An unsigned word stores the coefficient with a bias. The rounding policy is nearest with
ties toward positive infinity.

## Main results

* `decode_encode` gives the executable codec round trip.
* `exists_word` covers every value of the mathematical finite carrier.
* `run_correct` relates register execution to the existing bounded-binary arithmetic.
-/

@[expose] public section

namespace NLAlib.RAM.BinaryAdd

open Computation

variable (fmt : Float.Model.Format)

/-- Number of exponent steps between the smallest and largest significand exponents. -/
def span := (fmt.maxExponentBound - fmt.minExponent).toNat

/-- Physical value of one coefficient unit. -/
noncomputable def unit := (2 : ℝ) ^ fmt.minExponent

private theorem unit_pos : 0 < unit fmt := zpow_pos two_pos _

private theorem span_eq (he : 2 ≤ fmt.exponentBits) :
    (span fmt : ℤ) = fmt.maxExponentBound - fmt.minExponent := by
  let : Fact (2 ≤ fmt.exponentBits) := ⟨he⟩
  exact Int.toNat_of_nonneg (sub_nonneg.mpr fmt.minExponent_le_maxExponentBound)

private theorem scale (k : ℕ) :
    (2 : ℝ) ^ (fmt.minExponent + (k : ℤ)) = (2 : ℝ) ^ k * unit fmt := by
  rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
  rfl

/-- A finite precision coefficient is a bounded significand shifted by a legal exponent. -/
def Valid (z : ℤ) : Prop :=
  ∃ k : Fin (span fmt + 1), z / 2 ^ k.val * 2 ^ k.val = z ∧
    |z / 2 ^ k.val| < 2 ^ fmt.mantissaBits

instance (z : ℤ) : Decidable (Valid fmt z) := by unfold Valid; infer_instance

/-- Executable carrier with one coefficient per represented real, including zero. -/
abbrev Word := {z : ℤ // Valid fmt z}

private theorem valid_parts {c : ℤ} {k : ℕ} (hk : k ≤ span fmt)
    (hc : |c| < 2 ^ fmt.mantissaBits) : Valid fmt (c * 2 ^ k) := by
  refine ⟨⟨k, by omega⟩, ?_⟩
  simp [Int.mul_ediv_cancel _ (by positivity : (2 : ℤ) ^ k ≠ 0), hc]

/-- The decoded coefficient is representable at the declared precision and exponent range. -/
theorem represented {z : ℤ} (he : 2 ≤ fmt.exponentBits) (valid : Valid fmt z) :
    IsBinaryRep fmt ((z : ℝ) * unit fmt) := by
  obtain ⟨⟨k, hk⟩, eqn, hc⟩ := valid
  have bound := span_eq fmt he
  refine ⟨z / 2 ^ k, fmt.minExponent + k, hc, by omega, ?_, ?_⟩
  · change fmt.minExponent + (k : ℤ) ≤ fmt.maxExponentBound
    omega
  · rw [scale, ← mul_assoc]
    congr 1
    exact_mod_cast eqn.symm

/-- Interpret a computational word in the existing finite carrier. -/
noncomputable def value (he : 2 ≤ fmt.exponentBits) (a : Word fmt) : BinaryFloat fmt :=
  ⟨(a.val : ℝ) * unit fmt, represented fmt he a.property⟩

/-- Every represented real, including every subnormal, has a coefficient. -/
theorem exists_word (he : 2 ≤ fmt.exponentBits) (x : BinaryFloat fmt) :
    ∃ a : Word fmt, value fmt he a = x := by
  obtain ⟨c, e, hc, hlo, hhi, eqn⟩ := x.property
  let k := (e - fmt.minExponent).toNat
  have ek : e = fmt.minExponent + (k : ℤ) := by dsimp [k]; omega
  have bound := span_eq fmt he
  change e ≤ fmt.maxExponentBound at hhi
  refine ⟨⟨c * 2 ^ k, valid_parts fmt (by omega) hc⟩, Subtype.ext ?_⟩
  change ((c * 2 ^ k : ℤ) : ℝ) * unit fmt = x.val
  rw [eqn, ek, scale]
  push_cast
  ring

private theorem max_value (he : 2 ≤ fmt.exponentBits) :
    fmt.maxFinite = (limit fmt.mantissaBits (span fmt) : ℝ) * unit fmt := by
  have e := span_eq fmt he
  rw [Float.Model.Format.maxFinite, show fmt.maxExponentBound =
    fmt.minExponent + (span fmt : ℤ) by omega, scale]
  simp [limit, Nat.cast_sub Nat.one_le_two_pow, mul_assoc]

private theorem bounds (he : 2 ≤ fmt.exponentBits) (a : Word fmt) :
    |a.val| ≤ (limit fmt.mantissaBits (span fmt) : ℤ) := by
  have h := (value fmt he a).property.abs_le
  change |(a.val : ℝ) * unit fmt| ≤ _ at h
  rw [max_value fmt he, abs_mul, abs_of_pos (unit_pos fmt)] at h
  exact_mod_cast (le_of_mul_le_mul_right h (unit_pos fmt))

/-- Unsigned biased code of a coefficient. -/
def raw (a : Word fmt) := (a.val + bias fmt.mantissaBits (span fmt)).toNat

private theorem raw_eq (he : 2 ≤ fmt.exponentBits) (a : Word fmt) :
    (raw fmt a : ℤ) = a.val + bias fmt.mantissaBits (span fmt) := by
  obtain ⟨lo, _⟩ := abs_le.mp (bounds fmt he a)
  have := limit_lt fmt.mantissaBits (span fmt)
  exact Int.toNat_of_nonneg (by omega)

private theorem raw_le (he : 2 ≤ fmt.exponentBits) (a : Word fmt) :
    raw fmt a ≤ 2 * bias fmt.mantissaBits (span fmt) := by
  have h := raw_eq fmt he a
  have := (abs_le.mp (bounds fmt he a)).2
  have := limit_lt fmt.mantissaBits (span fmt)
  omega

/-- Encode a computational coefficient in one machine word. `Fits` guarantees enough width. -/
def encode (w : ℕ) (a : Word fmt) := BitVec.ofNat w (raw fmt a)

/-- Decode a word, rejecting codes in the gaps between representable values. -/
def decodeWord {w : ℕ} (bits : BitVec w) : Option (Word fmt) :=
  let z := (bits.toNat : ℤ) - bias fmt.mantissaBits (span fmt)
  if h : Valid fmt z then some ⟨z, h⟩ else none

private theorem encode_nat {w : ℕ} (he : 2 ≤ fmt.exponentBits)
    (fit : Fits fmt.mantissaBits (span fmt) w) (a : Word fmt) :
    (encode fmt w a).toNat = raw fmt a := by
  have := raw_le fmt he a
  have := fit.2
  exact Nat.mod_eq_of_lt (by omega)

/-- Decoding an encoded finite value returns the original coefficient. -/
theorem decode_encode {w : ℕ} (he : 2 ≤ fmt.exponentBits)
    (fit : Fits fmt.mantissaBits (span fmt) w) (a : Word fmt) :
    decodeWord fmt (encode fmt w a) = some a := by
  simp [decodeWord, encode_nat fmt he fit, raw_eq fmt he, a.property]

private theorem log_units {m : ℕ} (hm : 0 < m) :
    Int.log 2 ((m : ℝ) * unit fmt) = (Nat.log 2 m : ℤ) + fmt.minExponent := by
  have pos : 0 < (m : ℝ) * unit fmt := mul_pos (by exact_mod_cast hm) (unit_pos fmt)
  have low := Nat.pow_log_le_self 2 hm.ne'
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have h₁ : (2 : ℝ) ^ ((Nat.log 2 m : ℤ) + fmt.minExponent) ≤ (m : ℝ) * unit fmt := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast low) (unit_pos fmt).le
  have h₂ : (m : ℝ) * unit fmt < (2 : ℝ) ^ (((Nat.log 2 m + 1 : ℕ) : ℤ) + fmt.minExponent) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast high) (unit_pos fmt)
  have := (Int.zpow_le_iff_le_log (by decide : 1 < 2) pos).mp h₁
  have := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) pos).mp h₂
  omega

private theorem target_exponent {c : ℤ} (hc : c ≠ 0) :
    fmt.targetExponent (Int.log 2 |(c : ℝ) * unit fmt| + 1) =
      fmt.minExponent + (shift fmt.mantissaBits c.natAbs : ℤ) := by
  have habs : |(c : ℝ)| = (c.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [abs_mul, abs_of_pos (unit_pos fmt), habs, log_units fmt (Int.natAbs_pos.mpr hc)]
  unfold Float.Model.Format.targetExponent shift
  omega

private theorem round_unsigned (v d : ℕ) (hd : 0 < d) :
    round ((v : ℝ) / d) = (((2 * v + d) / (2 * d) : ℕ) : ℤ) := by
  rw [round_eq]
  have eqn : (v : ℝ) / d + 1 / 2 =
      ((2 * v + d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [eqn, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

private theorem distance_eq {b v : ℕ} {c : ℤ} (h : (v : ℤ) = c + b) :
    distance b v = c.natAbs := by unfold distance; split <;> omega

private theorem round_scaled {v : ℕ} {c : ℤ} (h : (v : ℤ) = c + bias fmt.mantissaBits (span fmt))
    (bound : c.natAbs < bias fmt.mantissaBits (span fmt)) :
    let d := 2 ^ shift fmt.mantissaBits c.natAbs
    binaryFloatRound fmt round ((c : ℝ) * unit fmt) =
      ((roundWord v d : ℝ) - bias fmt.mantissaBits (span fmt)) * unit fmt := by
  intro d
  have hp := fmt.two_le_mantissaBits
  by_cases hz : c = 0
  · subst c
    have hv : v = bias fmt.mantissaBits (span fmt) := by omega
    have hs : shift fmt.mantissaBits 0 = 0 := by simp [shift]; omega
    have div (b : ℕ) : (2 * b + 1) / 2 = b := by omega
    simp [d, hs, roundWord, div, hv, binaryFloatRound_zero fmt (r := round)
      (fun x => by simpa [AbsRelErr] using abs_sub_round x)]
  · let k := shift fmt.mantissaBits c.natAbs
    have hk : k ≤ span fmt := shift_le (by omega) bound
    let q := 2 ^ fmt.mantissaBits * 2 ^ (span fmt - k)
    have eqB : bias fmt.mantissaBits (span fmt) = q * d := by
      change 2 ^ fmt.mantissaBits * 2 ^ span fmt =
        (2 ^ fmt.mantissaBits * 2 ^ (span fmt - k)) * 2 ^ k
      rw [Nat.mul_assoc, ← pow_add 2 (span fmt - k) k, Nat.sub_add_cancel hk]
    have rv : (c : ℝ) = (v : ℝ) - q * d := by
      have hr : (v : ℝ) = (c : ℝ) + ((q * d : ℕ) : ℝ) := by exact_mod_cast eqB ▸ h
      push_cast at hr
      linarith
    have hd : 0 < d := Nat.two_pow_pos _
    have hden : (d : ℝ) ≠ 0 := by positivity
    have scaled : (c : ℝ) * unit fmt / (d * unit fmt) = (v : ℝ) / d - q := by
      rw [rv]
      field_simp [ne_of_gt (unit_pos fmt)]
    unfold binaryFloatRound
    simp only [target_exponent fmt hz, scale]
    rw [show (2 : ℝ) ^ shift fmt.mantissaBits c.natAbs = (d : ℝ) by simp [d]]
    change (round ((c : ℝ) * unit fmt / ((d : ℝ) * unit fmt)) : ℝ) * ((d : ℝ) * unit fmt) = _
    rw [scaled, round_sub_natCast, round_unsigned _ _ hd, eqB]
    simp only [roundWord, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
    ring

/-- The existing bounded-binary RAM semantics specialized to nearest, ties upward. -/
noncomputable abbrev nearestArithmetic (he : 2 ≤ fmt.exponentBits) :=
  boundedBinary fmt he round (fun x => by simpa [AbsRelErr] using abs_sub_round x)

private theorem range_iff (he : 2 ≤ fmt.exponentBits) (a b : Word fmt) :
    |(a.val + b.val : ℤ) * unit fmt| ≤ fmt.maxFinite ↔
      ¬ (raw fmt a + raw fmt b <
          2 * bias fmt.mantissaBits (span fmt) - limit fmt.mantissaBits (span fmt) ∨
        2 * bias fmt.mantissaBits (span fmt) + limit fmt.mantissaBits (span fmt) <
          raw fmt a + raw fmt b) := by
  rw [max_value fmt he, abs_mul, abs_of_pos (unit_pos fmt), mul_le_mul_iff_left₀ (unit_pos fmt)]
  have ha := raw_eq fmt he a
  have hb := raw_eq fmt he b
  have := limit_lt fmt.mantissaBits (span fmt)
  rw [← Int.cast_abs]
  norm_cast
  rw [abs_le]
  omega

/-- The integer rounding algorithm and the existing guarded real-value semantics agree
on the result and on the exact overflow boundary. -/
theorem add_spec (he : 2 ≤ fmt.exponentBits) (a b : Word fmt) :
    let result := add fmt.mantissaBits (span fmt) (raw fmt a) (raw fmt b)
    match (nearestArithmetic fmt he).binary .add (value fmt he a) (value fmt he b) with
    | none => result = none
    | some y => ∃ c : Word fmt, value fmt he c = y ∧ result = some (raw fmt c) := by
  intro result
  let c := a.val + b.val
  let X := (c : ℝ) * unit fmt
  have sum : (value fmt he a).val + (value fmt he b).val = X := by
    change (a.val : ℝ) * unit fmt + (b.val : ℝ) * unit fmt = ((a.val + b.val : ℤ) : ℝ) * unit fmt
    rw [Int.cast_add, add_mul]
  let hr : ∀ x : ℝ, AbsRelErr 0 (1 / 2) x (round x : ℝ) :=
    fun x => by simpa [AbsRelErr] using abs_sub_round x
  change match binaryFloatQuantize fmt he round hr
      ((value fmt he a).val + (value fmt he b).val) with
    | none => result = none
    | some y => ∃ z : Word fmt, value fmt he z = y ∧ result = some (raw fmt z)
  rw [sum]
  by_cases safe : |X| ≤ fmt.maxFinite
  · have ok := (range_iff fmt he a b).mp safe
    obtain ⟨y, hy⟩ := exists_binaryFloatQuantize_eq_some_of_abs_le fmt he round hr safe
    rw [hy]
    obtain ⟨z, hz⟩ := exists_word fmt he y
    refine ⟨z, hz, ?_⟩
    have rounded := val_eq_binaryFloatRound_of_binaryFloatQuantize hy
    rw [← hz] at rounded
    let B := bias fmt.mantissaBits (span fmt)
    let v := raw fmt a + raw fmt b - B
    have ha := raw_eq fmt he a
    have hb := raw_eq fmt he b
    have hlim := limit_lt fmt.mantissaBits (span fmt)
    have heq : (v : ℤ) = c + B := by dsimp [v, c, B]; omega
    have hmag : c.natAbs < B := by dsimp [c, B]; omega
    have ar := round_scaled fmt heq hmag
    change (z.val : ℝ) * unit fmt = binaryFloatRound fmt round ((c : ℝ) * unit fmt) at rounded
    rw [ar] at rounded
    have hzval := mul_right_cancel₀ (ne_of_gt (unit_pos fmt)) rounded
    have hzint : z.val = (roundWord v (2 ^ shift fmt.mantissaBits c.natAbs) : ℤ) - B := by
      exact_mod_cast hzval
    have hrz := raw_eq fmt he z
    dsimp only [result, add]
    simp only [ok, if_false, pure, Option.some.injEq]
    change roundWord v (2 ^ shift fmt.mantissaBits (distance B v)) = raw fmt z
    rw [distance_eq heq]
    omega
  · have bad := mt (range_iff fmt he a b).mpr safe
    simp only [not_not] at bad
    rw [show binaryFloatQuantize fmt he round hr X = none by simp [binaryFloatQuantize, safe]]
    simp [result, add, bad]

/-- Register-to-register refinement of bounded floating addition. Success preserves the heap
and both operands and installs the encoding of the specified rounded value. Exact overflow
produces a machine fault within the instruction budget. -/
theorem run_correct (he : 2 ≤ fmt.exponentBits) {w : ℕ} (fit : Fits fmt.mantissaBits (span fmt) w)
    (a b : Word fmt) (s : MachineState w) (pc : s.pc = 0)
    (ha : s.data .lhs = encode fmt w a) (hb : s.data .rhs = encode fmt w b) :
    let out := runWord w (code fmt.mantissaBits (span fmt)) (instructions (span fmt)) s
    match (nearestArithmetic fmt he).binary .add (value fmt he a) (value fmt he b) with
    | none => out = .fault
    | some y => ∃ c : Word fmt, ∃ t, value fmt he c = y ∧ out = .done t ∧ t.heap = s.heap ∧
        t.data = Function.update s.data .result (encode fmt w c) := by
  intro out
  have ax := ha ▸ encode_nat fmt he fit a
  have bx := hb ▸ encode_nat fmt he fit b
  have run := run_add _ _ _ fit (by have := fmt.two_le_mantissaBits; omega) s pc
    (ax ▸ raw_le fmt he a) (bx ▸ raw_le fmt he b)
  rw [ha, hb, encode_nat fmt he fit, encode_nat fmt he fit] at run
  change Matches w s _ out at run
  have h := add_spec fmt he a b
  dsimp only at h
  cases eqn : (nearestArithmetic fmt he).binary .add (value fmt he a) (value fmt he b) with
  | none =>
    rw [eqn] at h
    rw [h] at run
    cases ret : out <;> rw [ret] at run <;> first | rfl | exact False.elim run
  | some y =>
    rw [eqn] at h
    obtain ⟨c, hc, hr⟩ := h
    rw [hr] at run
    cases ret : out <;> rw [ret] at run
    · exact ⟨c, _, hc, rfl, run.1, run.2⟩
    · exact False.elim run
    · exact False.elim run

/-- Launch state with both input codes in data registers and an empty heap. -/
def entry {w : ℕ} (a b : BitVec w) : MachineState w where
  pc := 0
  addr := fun _ => ⟨0, Nat.two_pow_pos _⟩
  data := fun | .lhs => a | .rhs => b | .result => 0
  heap := fun _ => none

/-- Add two externally supplied bit patterns. Admission checks both codes and the word width
before launching the register program. Its instruction theorem starts after admission. -/
def addEncoded {w : ℕ} (a b : BitVec w) : Option (BitVec w) := do
  if 2 ≤ fmt.exponentBits ∧ Fits fmt.mantissaBits (span fmt) w then
    let _ ← decodeWord fmt a
    let _ ← decodeWord fmt b
    match runWord w (code fmt.mantissaBits (span fmt)) (instructions (span fmt)) (entry a b) with
    | .done t => some (t.data .result)
    | .fault | .exhausted _ => none
  else none

/-- The checked entry returns the encoded rounded sum, or rejects exactly when the finite
addition overflows, on encoded inputs at sufficient width. -/
theorem addEncoded_spec (he : 2 ≤ fmt.exponentBits) {w : ℕ}
    (fit : Fits fmt.mantissaBits (span fmt) w)
    (a b : Word fmt) :
    let res := addEncoded fmt (encode fmt w a) (encode fmt w b)
    match (nearestArithmetic fmt he).binary .add (value fmt he a) (value fmt he b) with
    | none => res = none
    | some y => ∃ z, value fmt he z = y ∧ res = some (encode fmt w z) := by
  intro res
  let s := entry (encode fmt w a) (encode fmt w b)
  have h := run_correct fmt he fit a b s rfl rfl rfl
  dsimp only at h
  have launch : res = (match runWord w (code fmt.mantissaBits (span fmt))
      (instructions (span fmt)) s with
    | .done t => some (t.data .result)
    | .fault | .exhausted _ => none) := by
    simp [res, addEncoded, s, he, fit, decode_encode fmt he fit]
  cases hs : (nearestArithmetic fmt he).binary .add (value fmt he a) (value fmt he b) with
  | none => rw [hs] at h; rw [launch, h]
  | some y =>
    rw [hs] at h
    obtain ⟨z, t, hz, halt, _, data⟩ := h
    exact ⟨z, hz, by simp [launch, halt, data]⟩

/-- When the exact sum fits in a significand at the minimum exponent, including every
subnormal sum, addition returns it exactly. This includes cancellation of normal inputs. -/
theorem addEncoded_exact_small (he : 2 ≤ fmt.exponentBits) {w : ℕ}
    (fit : Fits fmt.mantissaBits (span fmt) w) (a b : Word fmt)
    (small : |a.val + b.val| < 2 ^ fmt.mantissaBits) :
    ∃ z : Word fmt, z.val = a.val + b.val ∧
      addEncoded fmt (encode fmt w a) (encode fmt w b) = some (encode fmt w z) := by
  have valid : Valid fmt (a.val + b.val) := by
    simpa using valid_parts fmt (k := 0) (Nat.zero_le _) small
  let c : Word fmt := ⟨a.val + b.val, valid⟩
  have sum : (value fmt he a).val + (value fmt he b).val = (value fmt he c).val := by
    change _ = ((a.val + b.val : ℤ) : ℝ) * unit fmt
    rw [Int.cast_add, add_mul]
    rfl
  have rounded : (nearestArithmetic fmt he).binary .add (value fmt he a) (value fmt he b) =
      some (value fmt he c) := by
    apply (boundedBinary_binary_spec ..).mpr
    refine ⟨_, rfl, sum ▸ (value fmt he c).property.abs_le, ?_⟩
    rw [sum, binaryFloatRound_eq_self fmt (fun x => by simpa [AbsRelErr] using abs_sub_round x)
      (value fmt he c).property]
  have h := addEncoded_spec fmt he fit a b
  dsimp only at h
  rw [rounded] at h
  obtain ⟨z, same, hz⟩ := h
  have eqn := congrArg Subtype.val same
  change (z.val : ℝ) * unit fmt = ((a.val + b.val : ℤ) : ℝ) * unit fmt at eqn
  exact ⟨z, by exact_mod_cast mul_right_cancel₀ (ne_of_gt (unit_pos fmt)) eqn, hz⟩

end NLAlib.RAM.BinaryAdd
