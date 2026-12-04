/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic

/-!
# Addressed word and real register machines

A program is a list of instructions with explicit branches, jumps and halt. Address registers
hold unsigned words. Arithmetic on addresses rejects overflow and underflow. Data arithmetic is
selected separately. Memory is flat and initially may contain unreadable cells. One successful
instruction, including halt, costs one step. The code segment and data segment are separate.

The word instance uses modular unsigned data arithmetic. The real instance has exact real
data, word addresses and real comparisons. Its square root is an explicit unit-cost instruction.
See the word model in MIT 6.006 lecture 1 and the separate real and word registers in Erickson,
van der Hoog and Miltzow, *Smoothing the gap between NP and ER*.

## Main results

* `NLAlib.RAM.step` interprets one instruction.
* `NLAlib.RAM.run` distinguishes halt, fault and budget exhaustion.
-/

@[expose] public section

namespace NLAlib.RAM

/-- Binary arithmetic instructions. -/
inductive Binary where
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division. -/
  | div
  deriving DecidableEq, Repr

/-- Data instruction set. Partial operations reject unsupported or out-of-domain operands. -/
structure Arithmetic (K : Type) where
  /-- Binary scalar operations. -/
  binary : Binary → K → K → Option K
  /-- Square root. -/
  sqrt : K → Option K
  /-- Data comparison for a conditional branch. -/
  less : K → K → Bool
  /-- Convert a nonnegative address-register value to a data value. -/
  ofIndex : ℕ → Option K
  /-- Optional exact data-to-index conversion. The machine also checks the width. -/
  toIndex : K → Option ℕ

/-- Unsigned word data with modular add, subtract and multiply and rejecting zero division. -/
def wordRAM (w : ℕ) : Arithmetic (BitVec w) where
  binary
    | .add, a, b => some (a + b)
    | .sub, a, b => some (a - b)
    | .mul, a, b => some (a * b)
    | .div, a, b => if b.toNat = 0 then none else some (a / b)
  sqrt _ := none
  less a b := a.toNat < b.toNat
  ofIndex n := if n < 2 ^ w then some (BitVec.ofNat w n) else none
  toIndex a := some a.toNat

/-- Exact real data with partial division and square root. Real values can steer comparisons;
the instruction set supplies no real-to-integer floor oracle. -/
noncomputable def realRAM : Arithmetic ℝ where
  binary
    | .add, a, b => some (a + b)
    | .sub, a, b => some (a - b)
    | .mul, a, b => some (a * b)
    | .div, a, b => if b = 0 then none else some (a / b)
  sqrt a := if 0 ≤ a then some (Real.sqrt a) else none
  less a b := a < b
  ofIndex n := some n
  toIndex _ := none

/-- Assembly instruction. Register names belong to the two finite register files of the
program. Nonbranching instructions fall through to the next code address. -/
inductive Instr (A D : Type) where
  /-- Set an address register to a checked immediate. -/
  | imm (dst : A) (value : ℕ)
  /-- Checked unsigned address arithmetic. -/
  | index (op : Binary) (dst x y : A)
  /-- Load a data word through an address register. -/
  | load (dst : D) (addr : A)
  /-- Store a data word through an address register. -/
  | store (addr : A) (src : D)
  /-- Apply a model's binary arithmetic operation. -/
  | binary (op : Binary) (dst x y : D)
  /-- Take a square root in the data model. -/
  | sqrt (dst src : D)
  /-- Convert an address word into a data register. -/
  | fromIndex (dst : D) (src : A)
  /-- Convert a data register to a checked unsigned word. -/
  | toIndex (dst : A) (src : D)
  /-- Jump if the first unsigned word is less than the second; otherwise fall through. -/
  | branchLT (x y : A) (target : ℕ)
  /-- Jump on a data comparison. -/
  | branchDataLT (x y : D) (target : ℕ)
  /-- Unconditional jump. -/
  | jump (target : ℕ)
  /-- Stop successfully. -/
  | halt
  deriving DecidableEq, Repr

/-- A machine configuration with `cap` address values. For a width `w`, use `cap = 2^w`.
Data cells with no value fault on a load and can be initialized by a store. -/
structure State (A D K : Type) (cap : ℕ) where
  /-- Instruction address. Fetch checks the code bounds. -/
  pc : ℕ
  /-- Address register file. -/
  addr : A → Fin cap
  /-- Data register file. -/
  data : D → K
  /-- Flat data segment. -/
  heap : ℕ → Option K

/-- One instruction continues, halts, or faults. -/
inductive Tick (S : Type) where
  /-- Next configuration. -/
  | next (state : S)
  /-- Halted configuration. -/
  | halt (state : S)
  /-- Invalid instruction, arithmetic or memory read. -/
  | fault

variable {A D K : Type} {cap : ℕ} [DecidableEq A] [DecidableEq D]

/-- Install a checked address result and advance by one instruction. -/
def State.setAddr (s : State A D K cap) (dst : A) (v : ℕ) : Tick (State A D K cap) :=
  if h : v < cap then
    .next { s with pc := s.pc + 1, addr := Function.update s.addr dst ⟨v, h⟩ }
  else .fault

/-- Install a successful scalar result and propagate a rejected arithmetic operation. -/
def State.setData (s : State A D K cap) (dst : D) : Option K → Tick (State A D K cap)
  | none => .fault
  | some v => .next { s with pc := s.pc + 1, data := Function.update s.data dst v }

/-- Interpret the fetched opcode before checking the successor program counter. -/
def decode (M : Arithmetic K) (code : List (Instr A D)) (s : State A D K cap) :
    Tick (State A D K cap) :=
  if code.length ≤ cap then
    match code[s.pc]? with
    | none => .fault
    | some .halt => .halt s
    | some (.imm dst v) => s.setAddr dst v
    | some (.index op dst x y) =>
      let a := (s.addr x).val
      let b := (s.addr y).val
      match op with
      | .add => s.setAddr dst (a + b)
      | .sub => if b ≤ a then s.setAddr dst (a - b) else .fault
      | .mul => s.setAddr dst (a * b)
      | .div => if b = 0 then .fault else s.setAddr dst (a / b)
    | some (.load dst a) => s.setData dst (s.heap (s.addr a))
    | some (.store a v) =>
      .next { s with
        pc := s.pc + 1
        heap := Function.update s.heap (s.addr a).val (some (s.data v)) }
    | some (.binary op dst x y) => s.setData dst (M.binary op (s.data x) (s.data y))
    | some (.sqrt dst x) => s.setData dst (M.sqrt (s.data x))
    | some (.fromIndex dst x) => s.setData dst (M.ofIndex (s.addr x))
    | some (.toIndex dst x) =>
      match M.toIndex (s.data x) with | none => .fault | some v => s.setAddr dst v
    | some (.branchLT x y target) =>
      .next { s with pc := if s.addr x < s.addr y then target else s.pc + 1 }
    | some (.branchDataLT x y target) =>
      .next { s with pc := if M.less (s.data x) (s.data y) then target else s.pc + 1 }
    | some (.jump target) => .next { s with pc := target }
  else .fault

/-- Fetch an instruction and validate its successor address in the same step. An oversized
code segment, an invalid jump or falling off the end of the code faults. -/
def step (M : Arithmetic K) (code : List (Instr A D)) (s : State A D K cap) :
    Tick (State A D K cap) :=
  match decode M code s with
  | .next t => if t.pc < code.length then .next t else .fault
  | .halt t => .halt t
  | .fault => .fault

/-- A bounded run distinguishes exhausting the instruction budget from a machine fault. -/
inductive Outcome (S : Type) where
  /-- Halt reached. -/
  | done (state : S)
  /-- A fault occurred. -/
  | fault
  /-- The next instruction was not executed because the budget was exhausted. -/
  | exhausted (state : S)

/-- Execute at most the supplied number of instructions. -/
def run (M : Arithmetic K) (code : List (Instr A D)) :
    ℕ → State A D K cap → Outcome (State A D K cap)
  | 0, s => .exhausted s
  | n + 1, s =>
    match step M code s with
    | .next t => run M code n t
    | .halt t => .done t
    | .fault => .fault

/-- Launch a word RAM with the same width for address and data registers. -/
def runWord (w : ℕ) (code : List (Instr A D)) (budget : ℕ) (s : State A D (BitVec w) (2 ^ w)) :=
  run (wordRAM w) code budget s

/-- Launch a real RAM with exact data and `w`-bit address registers. -/
noncomputable def runReal (w : ℕ) (code : List (Instr A D)) (budget : ℕ)
    (s : State A D ℝ (2 ^ w)) := run realRAM code budget s

/-- Execute a prefix of continuing instructions. A halt or a fault ends the prefix early. -/
def advance (M : Arithmetic K) (code : List (Instr A D)) :
    ℕ → State A D K cap → Option (State A D K cap)
  | 0, s => some s
  | n + 1, s =>
    match step M code s with
    | .next t => advance M code n t
    | _ => none

/-- Exactly `n` continuing instructions, before executing the next instruction. -/
inductive Steps (M : Arithmetic K) (code : List (Instr A D)) :
    ℕ → State A D K cap → State A D K cap → Prop where
  /-- Empty prefix. -/
  | nil (s) : Steps M code 0 s s
  /-- Execute one continuing instruction then the rest of the prefix. -/
  | cons {s t u n} (h : step M code s = .next t) (rest : Steps M code n t u) :
      Steps M code (n + 1) s u

/-- Prefix evaluation constructs exactly the instruction prefixes in the step relation. -/
theorem steps_of_advance {M : Arithmetic K} {code : List (Instr A D)} {s t : State A D K cap}
    {n : ℕ} (h : advance M code n s = some t) : Steps M code n s t := by
  induction n generalizing s with
  | zero => cases h; exact .nil _
  | succ n ih =>
    unfold advance at h
    split at h <;> try contradiction
    exact .cons (by assumption) (ih h)

/-- Compose two instruction prefixes and add their actual counts. -/
theorem Steps.append {M : Arithmetic K} {code : List (Instr A D)} {s t u : State A D K cap}
    {n k : ℕ} (h : Steps M code n s t) (g : Steps M code k t u) :
    Steps M code (n + k) s u := by
  induction h with
  | nil => simpa using g
  | cons he _ ih => simpa only [Nat.succ_add] using Steps.cons he (ih g)

/-- A certified prefix leaves exactly the residual budget for its continuation. -/
theorem Steps.run_add {M : Arithmetic K} {code : List (Instr A D)} {s t : State A D K cap}
    {n : ℕ} (h : Steps M code n s t) (k : ℕ) : run M code (n + k) s = run M code k t := by
  induction h with
  | nil => simp
  | cons he _ ih => simpa only [Nat.succ_add, run, he] using ih

end NLAlib.RAM
