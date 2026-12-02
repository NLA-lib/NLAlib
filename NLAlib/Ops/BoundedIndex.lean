/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Syntax

/-!
# Unsigned index safety for counted kernels

A proof inspects the existing program tree, including expressions evaluated before entering
a frame. The exclusive limit describes the cardinality of the unsigned index type.
The default subtraction profile requires ordered operands. Division requires a positive divisor.

## Main results

* `NLAlib.Ops.IExp.FitsUnsigned` checks the value of every subexpression.
* `NLAlib.Ops.Stmt.CountedIndicesFit` checks the indices and handles of a counted kernel.
-/

@[expose] public section

namespace NLAlib.Ops

/-- How the finite index machine implements natural subtraction. Both models reject addition
and multiplication overflow, unbound variables and zero divisors. -/
inductive IndexSubtraction where
  /-- Reject an unsigned subtraction whose mathematical result is negative. -/
  | checked
  /-- Implement natural subtraction by returning zero on underflow. -/
  | saturating
  deriving DecidableEq, Repr

/-- All evaluated subexpressions fit the unsigned index type. The operand side conditions
make subtraction and division defined in that type. -/
def IExp.FitsUnsigned (limit : ℕ) (idx : List ℕ) (e : IExp)
    (subtraction : IndexSubtraction := .checked) : Prop :=
  (∃ n, e.eval idx = some n ∧ n < limit) ∧
  match e with
  | .const _ | .var _ => True
  | .add a b | .mul a b =>
      a.FitsUnsigned limit idx subtraction ∧ b.FitsUnsigned limit idx subtraction
  | .sub a b => a.FitsUnsigned limit idx subtraction ∧ b.FitsUnsigned limit idx subtraction ∧
      (subtraction = .saturating ∨ (b.eval idx).getD 0 ≤ (a.eval idx).getD 0)
  | .div a b => a.FitsUnsigned limit idx subtraction ∧ b.FitsUnsigned limit idx subtraction ∧
      0 < (b.eval idx).getD 0

/-- Evaluate unsigned arithmetic once from the leaves upward. An undefined operation or an
unrepresentable intermediate fails immediately, even when the final result would fit. -/
def IExp.evalUnsigned (limit : ℕ) (idx : List ℕ) (e : IExp)
    (subtraction : IndexSubtraction := .checked) : Option ℕ :=
  match e with
  | .const n => if n < limit then some n else none
  | .var i => idx[i]?.filter (· < limit)
  | .add a b => do
      let x ← a.evalUnsigned limit idx subtraction
      let y ← b.evalUnsigned limit idx subtraction
      if x + y < limit then some (x + y) else none
  | .mul a b => do
      let x ← a.evalUnsigned limit idx subtraction
      let y ← b.evalUnsigned limit idx subtraction
      if x * y < limit then some (x * y) else none
  | .sub a b => do
      let x ← a.evalUnsigned limit idx subtraction
      let y ← b.evalUnsigned limit idx subtraction
      if subtraction = .saturating ∨ y ≤ x then some (x - y) else none
  | .div a b => do
      let x ← a.evalUnsigned limit idx subtraction
      let y ← b.evalUnsigned limit idx subtraction
      if 0 < y then some (x / y) else none

/-- Checked evaluation returns the ordinary result precisely when the full expression tree
satisfies unsigned arithmetic safety. -/
theorem IExp.evalUnsigned_eq_some_iff (limit : ℕ) (idx : List ℕ) (e : IExp) (n : ℕ)
    (subtraction : IndexSubtraction := .checked) :
    e.evalUnsigned limit idx subtraction = some n ↔
      e.FitsUnsigned limit idx subtraction ∧ e.eval idx = some n := by
  have lt_of_value {c : IExp} {v : ℕ} (hf : c.FitsUnsigned limit idx subtraction)
      (hv : c.eval idx = some v) : v < limit := by
    unfold FitsUnsigned at hf
    obtain ⟨u, hu, hlt⟩ := hf.1
    exact (Option.some.inj (hu.symm.trans hv)) ▸ hlt
  induction e generalizing n with
  | const c =>
    simp [evalUnsigned, FitsUnsigned, eval]
  | var i =>
    cases h : idx[i]? <;> simp [evalUnsigned, FitsUnsigned, eval, h, Option.filter]
  | add a b ia ib | mul a b ia ib | sub a b ia ib | div a b ia ib =>
    cases ha : a.eval idx <;> cases hb : b.eval idx <;>
      first
      | solve | simp [evalUnsigned, FitsUnsigned, eval, Option.bind_eq_some_iff, ia, ib, ha, hb]
      | rename_i x y
        have hx := fun (hf : a.FitsUnsigned limit idx subtraction) => lt_of_value hf ha
        have hdiv := Nat.div_le_self x y
        simp only [evalUnsigned, Option.bind_eq_bind, Option.bind_eq_some_iff, ia, ha,
          Option.some.injEq, ib, hb, Option.ite_none_right_eq_some, ↓existsAndEq, and_true,
          FitsUnsigned, eval, exists_eq_left']
        try simp only [Option.getD_some]
        grind

/-- The handle and the entire offset calculation fit the caller's index type. -/
def Operand.FitsUnsigned (limit : ℕ) (ρ : Env) (a : Operand) : Prop :=
  (∃ b, ρ.buf[a.buf]? = some b ∧ b < limit) ∧ a.off.FitsUnsigned limit ρ.idx

/-- Index safety for the allocation-free language of scalar calls, counted loops and frames.
Every visited loop body is checked at its actual index. Other control forms are outside this
fragment. Primitive payloads and memory capacities are obligations of the kernel contract. -/
def Stmt.CountedIndicesFit {Op Tst : Type} (limit : ℕ) : Stmt Op Tst → Env → Prop
  | .skip, _ => True
  | .seq s t, ρ => s.CountedIndicesFit limit ρ ∧ t.CountedIndicesFit limit ρ
  | .call _ ds xs ys, ρ => (∀ e ∈ ds, e.FitsUnsigned limit ρ.idx) ∧
      ∀ a ∈ xs ++ ys, a.FitsUnsigned limit ρ
  | .loop n body, ρ => n.FitsUnsigned limit ρ.idx ∧
      ∀ i < (n.eval ρ.idx).getD 0, body.CountedIndicesFit limit (ρ.pushIdx i)
  | .frame ds xs body, ρ => (∀ e ∈ ds, e.FitsUnsigned limit ρ.idx) ∧
      (∀ a ∈ xs, a.FitsUnsigned limit ρ) ∧
      ∃ d args, IExp.evalList ρ.idx ds = some d ∧ Operand.evalList ρ xs = some args ∧
        body.CountedIndicesFit limit (Env.frame d args)
  | .note _ body, ρ => body.CountedIndicesFit limit ρ
  | _, _ => False

end NLAlib.Ops
