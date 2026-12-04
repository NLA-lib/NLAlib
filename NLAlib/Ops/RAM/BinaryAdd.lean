/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.RAM.Machine
public import Mathlib.Data.Nat.Log

/-!
# Bounded binary addition on unsigned machine words

An input occupies one wide word. Subtracting the format bias gives its signed coefficient
in units of the least subnormal. Addition checks the exact range before rounding. Successive
unsigned halvings determine the spacing at the sum. Ties go toward positive infinity.
The inputs and result occupy data registers. All working registers have the same width,
and the program requires no heap or lookup tables.

## Main results

* `run_add` verifies the word program and its instruction budget.
-/

@[expose] public section

namespace NLAlib.RAM.BinaryAdd

/-- Offset for encoding a signed coefficient, given precision and exponent span. -/
def bias (p span : ℕ) := 2 ^ p * 2 ^ span

/-- Largest finite magnitude in units of the least subnormal. -/
def limit (p span : ℕ) := (2 ^ p - 1) * 2 ^ span

/-- Number of low bits removed from an exact magnitude to retain precision `p`. -/
def shift (p mag : ℕ) := Nat.log 2 mag + 1 - p

/-- Unsigned magnitude of the displacement from the given origin. -/
def distance (origin v : ℕ) := if v < origin then origin - v else v - origin

/-- Round an offset word to the nearest multiple of the spacing, with ties upward. -/
def roundWord (v d : ℕ) := (2 * v + d) / (2 * d) * d

/-- Arithmetic specification in least-subnormal units. The range test precedes rounding. -/
def add (p span a b : ℕ) : Option ℕ := do
  let origin := bias p span
  let total := a + b
  if total < 2 * origin - limit p span ∨ 2 * origin + limit p span < total then none
  else
    let z := total - origin
    return roundWord z (2 ^ shift p (distance origin z))

/-- Address registers holding checked unsigned intermediates. -/
inductive Reg where
  /-- Converted left word. -/
  | a
  /-- Converted right word, later the rounding denominator. -/
  | b
  /-- Sum translated to the output bias. -/
  | z
  /-- Zero code. -/
  | base
  /-- Magnitude being normalized. -/
  | mag
  /-- Radix. -/
  | two
  /-- First magnitude requiring a shift. -/
  | cutoff
  /-- Current rounding spacing. -/
  | spacing
  /-- Range checks and rounded result. -/
  | tmp
  deriving DecidableEq, Repr

/-- Data registers of the register-to-register addition. -/
inductive Data where
  /-- Encoded left operand. -/
  | lhs
  /-- Encoded right operand. -/
  | rhs
  /-- Encoded rounded sum. -/
  | result
  deriving DecidableEq, Repr

open Reg

/-- A fixed instruction sequence with format-specific immediates. PC 27 faults through
an invalid successor on exact overflow. The normalization loop starts at PC 16. -/
def code (p span : ℕ) : List (Instr Reg Data) :=
  [.toIndex a .lhs, .toIndex b .rhs, .index .add z a b,
   .imm tmp (2 * bias p span - limit p span), .branchLT z tmp 27,
   .imm tmp (2 * bias p span + limit p span), .branchLT tmp z 27,
   .imm base (bias p span), .index .sub z z base,
   .branchLT z base 12, .index .sub mag z base, .jump 13, .index .sub mag base z,
   .imm two 2, .imm cutoff (2 ^ p), .imm spacing 1,
   .branchLT mag cutoff 20, .index .div mag mag two, .index .add spacing spacing spacing,
   .jump 16, .index .add tmp z z, .index .add tmp tmp spacing,
   .index .add b spacing spacing, .index .div tmp tmp b, .index .mul tmp tmp spacing,
   .fromIndex .result tmp, .halt, .jump 28]

/-- Sufficient room for the code, the exact sum and every rounding intermediate. -/
def Fits (p span w : ℕ) : Prop := 28 ≤ 2 ^ w ∧ 5 * bias p span < 2 ^ w

instance (p span w : ℕ) : Decidable (Fits p span w) := by unfold Fits; infer_instance

/-- Five code-address bits and three guard bits beyond the precision and exponent span
suffice for the wide accumulator implementation. -/
theorem fits_of_width {p span w : ℕ} (width : max 5 (p + span + 3) ≤ w) : Fits p span w := by
  obtain ⟨codeRoom, dataRoom⟩ := max_le_iff.mp width
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) codeRoom
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) dataRoom
  rw [pow_add, pow_add] at h₂
  change 2 ^ p * 2 ^ span * 8 ≤ 2 ^ w at h₂
  refine ⟨(by decide : 28 ≤ 2 ^ 5).trans h₁, ?_⟩
  have pos := Nat.mul_pos (Nat.two_pow_pos p) (Nat.two_pow_pos span)
  unfold bias
  omega

/-- Worst-case instruction budget, including conversions, branches and halt. -/
def instructions (span : ℕ) := 24 + 4 * span

/-- Every finite magnitude lies below the bias. -/
theorem limit_lt (p span : ℕ) : limit p span < bias p span := by
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos p; omega) (Nat.two_pow_pos _)

/-- An in-range magnitude needs at most one alignment bit per exponent step. -/
theorem shift_le {p span v : ℕ} (hp : 0 < p) (hv : v < bias p span) :
    shift p v ≤ span := by
  by_cases h : v = 0
  · simp [shift, h]; omega
  · rw [bias, ← pow_add] at hv
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h).2 hv
    unfold shift
    omega

private theorem shift_step {p mag : ℕ} (hp : 0 < p) (h : 2 ^ p ≤ mag) :
    shift p mag = shift p (mag / 2) + 1 := by
  have ht : 2 ≤ 2 ^ p := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hlog : p ≤ Nat.log 2 mag :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h
  unfold shift
  rw [Nat.log_div_base]
  omega

/-- State with one common word width for addresses and data. -/
abbrev MachineState (w : ℕ) := State Reg Data (BitVec w) (2 ^ w)

variable {p span w : ℕ}

private abbrev Prefix (s t : MachineState w) (n : ℕ) :=
  Steps (wordRAM w) (code p span) n s t

private theorem normalize {s : MachineState w} {m d : ℕ} (fit : Fits p span w)
    (hp : 0 < p) (pc : s.pc = 16) (two : (s.addr .two).val = 2)
    (cut : (s.addr .cutoff).val = 2 ^ p) (hm : (s.addr .mag).val = m)
    (hd : (s.addr .spacing).val = d) (room : d * 2 ^ shift p m < 2 ^ w) :
    ∃ t, Prefix (p := p) (span := span) s t (4 * shift p m + 1) ∧ t.pc = 20 ∧
      (t.addr .spacing).val = d * 2 ^ shift p m ∧ t.addr .z = s.addr .z ∧
      t.heap = s.heap ∧ t.data = s.data := by
  have hc := fit.1
  by_cases small : m < 2 ^ p
  · have hs : shift p m = 0 := by
      by_cases hz : m = 0
      · simp [shift, hz]; omega
      · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hz).2 small
        unfold shift
        omega
    rw [hs]
    apply Exists.intro
    constructor
    · apply steps_of_advance
      simp [advance, step, decode, code, pc, hc, Fin.lt_def, hm, cut, small]
      rfl
    · exact ⟨rfl, by simpa using hd, rfl, rfl, rfl⟩
  · have more := shift_step hp (Nat.le_of_not_gt small)
    have twice : d + d < 2 ^ w := by
      rw [more, pow_succ, ← Nat.mul_assoc] at room
      have := Nat.le_mul_of_pos_right d (Nat.two_pow_pos (shift p (m / 2)))
      omega
    have half : m / 2 < 2 ^ w := (Nat.div_le_self _ _).trans_lt (hm ▸ (s.addr .mag).isLt)
    have next : ∃ t, Prefix (p := p) (span := span) s t 4 ∧ t.pc = 16 ∧
        (t.addr .two).val = 2 ∧ (t.addr .cutoff).val = 2 ^ p ∧
        (t.addr .mag).val = m / 2 ∧ (t.addr .spacing).val = d + d ∧
        t.addr .z = s.addr .z ∧ t.heap = s.heap ∧ t.data = s.data := by
      apply Exists.intro
      constructor
      · apply steps_of_advance
        simp [advance, step, decode, code, State.setAddr, pc, hc, Fin.lt_def, hm, hd, cut, two,
          small, half, twice, Function.update]
        rfl
      · exact ⟨rfl, two, cut, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, ht, pc', tw', cut', hm', hd', z', heap', data'⟩ := next
    have mul : (d + d) * 2 ^ shift p (m / 2) = d * 2 ^ shift p m := by
      rw [more, pow_succ]; ring
    obtain ⟨u, hu, last, result, z'', heap'', data''⟩ :=
      normalize fit hp pc' tw' cut' hm' hd' (mul ▸ room)
    exact ⟨u, (by convert ht.append hu using 1; omega), last, result.trans mul,
      z''.trans z', heap''.trans heap', data''.trans data'⟩
termination_by m
decreasing_by exact Nat.div_lt_self (by have := Nat.two_pow_pos p; omega) (by decide)

/-- A successful register addition changes only the result data register and working address
registers. On exact overflow the machine faults within the same instruction budget. -/
def Matches (w : ℕ) (s : MachineState w) (expected : Option ℕ) (out : Outcome (MachineState w)) :
    Prop :=
  match expected, out with
  | some v, .done t => t.heap = s.heap ∧ t.data = Function.update s.data .result (BitVec.ofNat w v)
  | none, .fault => True
  | _, _ => False

private theorem finish {s : MachineState w} {v d : ℕ} (fit : Fits p span w)
    (pc : s.pc = 20) (hv : (s.addr .z).val = v) (hd : (s.addr .spacing).val = d)
    (pos : 0 < d) (room : 2 * v + d < 2 ^ w) (den : 2 * d < 2 ^ w) (extra : ℕ) :
    Matches w s (some (roundWord v d)) (runWord w (code p span) (extra + 7) s) := by
  have hc := fit.1
  have s₁ : v + v < 2 ^ w := by omega
  have s₂ : v + v + d < 2 ^ w := by omega
  have s₃ : d + d < 2 ^ w := by omega
  have s₄ : (v + v + d) / (d + d) < 2 ^ w := (Nat.div_le_self _ _).trans_lt s₂
  have s₅ : (v + v + d) / (d + d) * d < 2 ^ w := by
    apply lt_of_le_of_lt _ s₂
    exact (Nat.mul_le_mul_left _ (by omega : d ≤ d + d)).trans (Nat.div_mul_le_self _ _)
  have hn : d ≠ 0 := Nat.ne_of_gt pos
  rw [show extra + 7 = extra + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
  simp [Matches, roundWord, runWord, run, step, decode, code, wordRAM, State.setAddr,
    State.setData, pc, hc, hv, hd, s₁, s₂, s₃, s₄, s₅, hn, Function.update, two_mul]

private theorem start {s : MachineState w} (fit : Fits p span w) (pc : s.pc = 0)
    {x y : ℕ} (hx : (s.data .lhs).toNat = x) (hy : (s.data .rhs).toNat = y)
    (total : x + y < 2 ^ w) :
    ∃ t, Prefix (p := p) (span := span) s t 4 ∧ t.pc = 4 ∧
      (t.addr .z).val = x + y ∧ (t.addr .tmp).val = 2 * bias p span - limit p span ∧
      t.heap = s.heap ∧ t.data = s.data := by
  have hc := fit.1
  have room := fit.2
  have ax : x < 2 ^ w := by omega
  have by' : y < 2 ^ w := by omega
  have lo : 2 * bias p span - limit p span < 2 ^ w := by omega
  apply Exists.intro
  constructor
  · apply steps_of_advance
    simp [advance, step, decode, code, wordRAM, State.setAddr, pc, hc, hx, hy, total, ax,
      by', lo, Function.update]
    rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem prepare {s : MachineState w} (fit : Fits p span w) (pc : s.pc = 4)
    {v : ℕ} (hz : (s.addr .z).val = v) (ht : (s.addr .tmp).val = 2 * bias p span - limit p span)
    (low : ¬ v < 2 * bias p span - limit p span) (high : ¬ 2 * bias p span + limit p span < v) :
    ∃ k ≤ 11, ∃ t, Prefix (p := p) (span := span) s t k ∧ t.pc = 16 ∧
      (t.addr .two).val = 2 ∧ (t.addr .cutoff).val = 2 ^ p ∧
      (t.addr .mag).val = distance (bias p span) (v - bias p span) ∧
      (t.addr .spacing).val = 1 ∧ (t.addr .z).val = v - bias p span ∧
      t.heap = s.heap ∧ t.data = s.data := by
  have hc := fit.1
  have room := fit.2
  have below := limit_lt p span
  have cap₁ : 2 * bias p span + limit p span < 2 ^ w := by omega
  have cap₂ : bias p span < 2 ^ w := by omega
  have sub : bias p span ≤ v := by omega
  have cap₃ : v - bias p span < 2 ^ w := by omega
  have cap₄ : 2 ^ p < 2 ^ w :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos span)).trans_lt cap₂
  have one : 1 < 2 ^ w := by omega
  have two : 2 < 2 ^ w := by omega
  by_cases neg : v - bias p span < bias p span
  · have le := Nat.le_of_lt neg
    have magFit : bias p span - (v - bias p span) < 2 ^ w := by omega
    refine ⟨10, by decide, ?_⟩
    apply Exists.intro
    constructor
    · apply steps_of_advance
      simp [advance, step, decode, code, State.setAddr, pc, hc, hz, ht, low, high, Fin.lt_def,
        cap₁, cap₂, sub, cap₃, cap₄, neg, le, magFit, one, two, Function.update]
      rfl
    · exact ⟨rfl, rfl, rfl, (if_pos neg).symm, rfl, rfl, rfl, rfl⟩
  · have le := Nat.le_of_not_gt neg
    have magFit : v - bias p span - bias p span < 2 ^ w := by omega
    refine ⟨11, le_rfl, ?_⟩
    apply Exists.intro
    constructor
    · apply steps_of_advance
      simp [advance, step, decode, code, State.setAddr, pc, hc, hz, ht, low, high, Fin.lt_def,
        cap₁, cap₂, sub, cap₃, cap₄, neg, le, magFit, one, two, Function.update]
      rfl
    · exact ⟨rfl, rfl, rfl, (if_neg neg).symm, rfl, rfl, rfl, rfl⟩

private theorem reject {s : MachineState w} (fit : Fits p span w) (pc : s.pc = 4)
    {v : ℕ} (hz : (s.addr .z).val = v) (ht : (s.addr .tmp).val = 2 * bias p span - limit p span)
    (bad : v < 2 * bias p span - limit p span ∨ 2 * bias p span + limit p span < v) (extra : ℕ) :
    runWord w (code p span) (extra + 4) s = .fault := by
  have hc := fit.1
  have room := fit.2
  have below := limit_lt p span
  have cap₁ : 2 * bias p span + limit p span < 2 ^ w := by omega
  rw [show extra + 4 = extra + 1 + 1 + 1 + 1 by rfl]
  rcases bad with low | high
  · simp [runWord, run, step, decode, code, pc, hc, Fin.lt_def, hz, ht, low]
  · have low : ¬ v < 2 * bias p span - limit p span := by omega
    simp [runWord, run, step, decode, code, State.setAddr, pc, hc, Fin.lt_def, hz, ht,
      low, cap₁, high, Function.update]

/-- At a sufficient common word width, two input codes in the signed finite interval
execute in at most `24 + 4 * span` instructions. The bound includes the final halt or fault. -/
theorem run_add (p span w : ℕ) (fit : Fits p span w) (hp : 0 < p) (s : MachineState w)
    (pc : s.pc = 0) (lhs : (s.data .lhs).toNat ≤ 2 * bias p span)
    (rhs : (s.data .rhs).toNat ≤ 2 * bias p span) :
    Matches w s (add p span (s.data .lhs).toNat (s.data .rhs).toNat)
      (runWord w (code p span) (instructions span) s) := by
  let v := (s.data .lhs).toNat + (s.data .rhs).toNat
  have room := fit.2
  have below := limit_lt p span
  obtain ⟨t, pre, pc', hz, ht, heap, data⟩ := start fit pc rfl rfl (by omega)
  change Matches w s (if v < _ ∨ _ < v then none else some _) _
  split_ifs with bad
  · have fault := reject fit pc' hz ht bad (instructions span - 8)
    unfold runWord at fault ⊢
    rw [show instructions span = 4 + (instructions span - 8 + 4) by unfold instructions; omega,
      pre.run_add, fault]
    trivial
  · obtain ⟨low, high⟩ := not_or.mp bad
    obtain ⟨k, hk, u, prepared, pc'', two, cut, mag, spacing, z, heap', data'⟩ :=
      prepare fit pc' hz ht low high
    let m := distance (bias p span) (v - bias p span)
    have hm : m < bias p span := by dsimp only [m, distance]; split <;> omega
    have hs := shift_le hp hm
    have hd : 2 ^ shift p m ≤ bias p span :=
      (Nat.pow_le_pow_right (by decide) hs).trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p))
    have hd' : 1 * 2 ^ shift p m < 2 ^ w := by omega
    obtain ⟨last, norm, pcLast, dLast, zLast, heap'', data''⟩ :=
      normalize fit hp pc'' two cut mag spacing hd'
    let used := 4 + k + (4 * shift p m + 1)
    have budget : used + 7 ≤ instructions span := by unfold used instructions; omega
    have fv : (last.addr .z).val = v - bias p span := (congrArg Fin.val zLast).trans z
    have fd : (last.addr .spacing).val = 2 ^ shift p m := by simpa using dLast
    have hfin := finish fit pcLast fv fd (Nat.two_pow_pos _) (by omega) (by omega)
      (instructions span - (used + 7))
    unfold runWord
    rw [show instructions span = used + (instructions span - (used + 7) + 7) by omega,
      (pre.append (prepared) |>.append norm).run_add]
    change Matches w s (some (roundWord _ _))
      (runWord w (code p span) (instructions span - (used + 7) + 7) last)
    cases ret : runWord w (code p span) (instructions span - (used + 7) + 7) last <;>
      rw [ret] at hfin
    · exact ⟨hfin.1.trans (heap''.trans (heap'.trans heap)), by
        rw [hfin.2, data'', data', data]⟩
    · exact hfin.elim
    · exact hfin.elim

end NLAlib.RAM.BinaryAdd
