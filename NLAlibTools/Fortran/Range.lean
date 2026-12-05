/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuControl

/-!
# Execution of signed Fortran counted loops

Bounds and increment are captured before the first iteration. Both forward and backward
loops use the same native bounded loop. Normal completion writes the post-loop index.
-/

@[expose] public section
namespace NLAlib.Fortran

open Ops Lu.Control

/-- The finite descriptor supplied to the Ops index binder, after checking its operands. -/
def packedRange (n : Nat) (a s : Int) : Nat :=
  (n * doRadix + (a + 2147483648).toNat) * doRadix + (s + 2147483648).toNat

private theorem digit_lt {x : Int} (h : x ≤ 2147483647) :
    (x + 2147483648).toNat < doRadix := by unfold doRadix; omega

theorem packedRange_count (n : Nat) {a s : Int} (ha : a ≤ 2147483647) (hs : s ≤ 2147483647) :
    packedRange n a s / (doRadix * doRadix) = n := by
  have ha' := digit_lt ha
  have hs' := digit_lt hs
  unfold packedRange doRadix at *
  omega

theorem packedRange_value (n k : Nat) {a s : Int} (ha : -2147483648 ≤ a ∧ a ≤ 2147483647)
    (hs : -2147483648 ≤ s ∧ s ≤ 2147483647) :
    rangeValue (packedRange n a s) k = a + k * s := by
  have ha' := digit_lt ha.2
  have hs' := digit_lt hs.2
  have hd : 0 < doRadix := by decide
  have hi : packedRange n a s / doRadix % doRadix = (a + 2147483648).toNat := by
    simp [packedRange, Nat.add_comm (_ * doRadix), Nat.add_mul_div_right, hd,
      Nat.div_eq_of_lt hs', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha']
  have lo : packedRange n a s % doRadix = (s + 2147483648).toNat := by
    simp [packedRange, Nat.add_comm (_ * doRadix), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hs']
  simp only [rangeValue, hi, lo, Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg (show 0 ≤ a + 2147483648 by omega),
    Int.toNat_of_nonneg (show 0 ≤ s + 2147483648 by omega)]
  simp

theorem packedRange_le (n : Nat) {a s : Int} (ha : a ≤ 2147483647) (hs : s ≤ 2147483647)
    (hn : n ≤ doRadix) : packedRange n a s ≤ maxRange := by
  have ha' := digit_lt ha
  have hs' := digit_lt hs
  unfold packedRange maxRange doRadix at *
  omega

/-- Native setter for the current signed control variable. -/
def rangeSetter (abi : Interface) (name : String) (d : Nat) : Tree :=
  .call (.rangeIndex name) [.var d, .var (d+1)] [] [abi.operand name]

/-- Compose a strided loop from its captured range, its individual body steps and
its exit setter. No condition on subsequent values of the source bound variables is needed. -/
theorem run_range {abi : Interface} {I : Interp Op Test Value} {τ : Tape Value} {ρ : Env}
    {d : Nat} (name : String) (a z s : Expr) (code : Code) (desc n : Nat)
    (state : Nat → Mem Value) (out : Mem Value) (hd : ρ.idx.length = d)
    (hmax : desc ≤ maxRange) (hn : desc / (doRadix * doRadix) = n)
    (count : ∃ args, Operand.evalList ρ (abi.inputs [a, z, s]) = some args ∧
      I.index (.range a z s) args (state 0) = some desc)
    (live : ∀ j ≤ n, I.testAt .running [] [abi.flag] (loopEnv ρ desc j) (state j) = some true)
    (step : ∀ j < n, eval I τ (.seq (rangeSetter abi name d) (code.lower abi (d + 2)))
      (loopEnv ρ desc j) (state j) = some (state (j + 1)))
    (finish : eval I τ (rangeSetter abi name d) (loopEnv ρ desc n) (state n) = some out) :
    eval I τ ((Code.range name a z s code).lower abi d) ρ (state 0) = some out := by
  obtain ⟨args, ha, hc⟩ := count
  change (Operand.evalList ρ (abi.inputs [a, z, s])).bind _ = _
  rw [ha]
  simp only [Option.bind_some, IExp.eval_const, hc, if_pos hmax]
  change ((IExp.div (.var d) (.const (doRadix * doRadix))).eval (ρ.pushIdx desc).idx).bind _ = _
  have hv : (IExp.var d).eval (ρ.pushIdx desc).idx = some desc := by simp [← hd]
  have hdiv : (IExp.div (.var d) (.const (doRadix * doRadix))).eval (ρ.pushIdx desc).idx =
      some n := by
    rw [IExp.eval, hv, IExp.eval_const]
    exact congrArg some hn
  rw [hdiv, Option.bind_some]
  let test := fun j mem => (I.testAt .running [] [abi.flag] (loopEnv ρ desc j) mem).map (·, mem)
  let body := fun j => eval I τ (.seq (rangeSetter abi name d) (code.lower abi (d + 2)))
      (loopEnv ρ desc j)
  have hw := while_all test body state n (fun j hj => by simp [test, live j hj.le]) step n 0
    (by omega)
  change (whileIter test body n 0 (state 0)).bind _ = _
  rw [hw, Option.bind_some]
  change eval I τ (.ite .running [] [abi.flag] (rangeSetter abi name d) .skip)
    (loopEnv ρ desc n) (state n) = _
  rw [guard_run _ _ true (live n le_rfl)]
  exact finish

end NLAlib.Fortran
