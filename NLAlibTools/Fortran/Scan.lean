/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Execution

/-!
# First zero in the imported diagonal scan

The scan writes the one-based loop index before reading the diagonal. At the first zero
it clears the return flag. Its continuation then leaves the loop index in place.

## Main results

* `dtrtrs_contains_scan` identifies the loop in the parsed source.
* `diagonal_scan_first_zero` computes its final memory for any first zero within the bound,
  given the evaluations of the primitive reads, tests and writes on the visited cells.
-/

@[expose] public section

namespace NLAlib.Fortran

open Ops

/-- Equality tested by DTRTRS before its early return inside the counted loop. -/
def diagonalZero : Expr := .app ".EQ." [.app "A" [.var "INFO", .var "INFO"], .var "ZERO"]

/-- Counted statement found in the nonunit-diagonal branch of DTRTRS. -/
def diagonalScan : Code := .count "INFO" (.var "N") (.branch diagonalZero .ret .skip)

/-- The sixth source statement of DTRTRS guards this exact scan by NOUNIT. -/
theorem dtrtrs_contains_scan : match dtrtrs.body with
    | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq s _))))) =>
      s = .branch (.var "NOUNIT") diagonalScan .skip
    | _ => False := by rfl

/-- The index write in each iteration of the lowered scan. -/
def scanIndex : Tree :=
  .call (.index "INFO") [.add (.var (dtrtrs.depth + 1)) (.const 1)] [] [dtrtrs.operand "INFO"]

/-- Once a test fails, a bounded iteration stops without inspecting any later state.
If the final entered round exhausted the fuel, the result is the same. -/
private theorem whileIter_first_stop {σ : Type} (test : Nat → σ → Option (Bool × σ))
    (body : Nat → σ → Option σ) (state : Nat → σ) (k : Nat)
    (hyes : ∀ j < k, test j (state j) = some (true, state j))
    (hstep : ∀ j < k, body j (state j) = some (state (j + 1)))
    (hno : test k (state k) = some (false, state k)) (fuel i : Nat)
    (hi : i ≤ k) (hcap : k ≤ i + fuel) :
    whileIter test body fuel i (state i) = some (k, state k) := by
  induction fuel generalizing i with
  | zero =>
    have : i = k := by omega
    subst i
    rfl
  | succ fuel ih =>
    by_cases heq : i = k
    · subst i
      simp [whileIter, hno]
    · have hlt : i < k := by omega
      simpa [whileIter, hyes i hlt, hstep i hlt] using
        ih (i + 1) (by omega) (by omega)

/-- Starting with the frame of the source loop, enter the counted binder and its jth iteration. -/
def scanEnv (ρ : Env) (n j : Nat) : Env := (ρ.pushIdx n).pushIdx j

/-- State before zero-based round j. The entry state can have an unset INFO.
After the returning round k, the internal running flag is false. -/
def scanMemory (m : Mem Value) (info flag : Address) (k j : Nat) : Mem Value :=
  if j = k then (m.upd info (.int k)).upd flag (.logical false)
  else if j = 0 then m else m.upd info (.int j)

private theorem eval_branch {I : Interp Op Test Value} {τ : Tape Value} {ρ : Env}
    {m : Mem Value} {q : Test} {ins : List Operand} {v : Bool} (yes no : Tree)
    (h : I.testAt q [] ins ρ m = some v) :
    eval I τ (.ite q [] ins yes no) ρ m =
      if v then eval I τ yes ρ m else eval I τ no ρ m := by
  calc
    _ = (I.testAt q [] ins ρ m).bind (fun b =>
      if b then eval I τ yes ρ m else eval I τ no ρ m) := by
        simp only [eval, Interp.testAt, Option.bind_assoc]
    _ = _ := by rw [h]; rfl

/-- For any one-based first zero k, execute the actual lowered DTRTRS scan under local
primitive obligations. These specify reading N, the running flag and the diagonal, and writing
the index and flag. On return all other memory is preserved, regardless of the later diagonal.
The bound includes the zero in the last iteration. -/
theorem diagonal_scan_first_zero (I : Interp Op Test Value) (τ : Tape Value) (ρ : Env)
    (m : Mem Value) (info flag : Address) (n k : Nat) (hk : 0 < k) (hkn : k ≤ n)
    (hbound : n ≤ maxInteger) (hd : ρ.idx.length = dtrtrs.depth)
    (a : List Address) (haddr : Operand.evalList ρ (dtrtrs.inputs [.var "N"]) = some a)
    (hcount : I.index (.count (.var "N")) a m = some n)
    (hrun : ∀ j < k, I.testAt .running [] [dtrtrs.flag] (scanEnv ρ n j)
      (scanMemory m info flag k j) = some true)
    (hwrite : ∀ j < k, eval I τ scanIndex (scanEnv ρ n j) (scanMemory m info flag k j) =
      some (m.upd info (.int (j + 1))))
    (hzero : ∀ j < k, I.testAt (.condition diagonalZero) [] (dtrtrs.inputs [diagonalZero])
      (scanEnv ρ n j) (m.upd info (.int (j + 1))) = some (decide (j + 1 = k)))
    (hreturn : ∀ j, j + 1 = k → eval I τ (.call (.running false) [] [] [dtrtrs.flag])
      (scanEnv ρ n j) (m.upd info (.int (j + 1))) =
      some ((m.upd info (.int k)).upd flag (.logical false)))
    (hstop : I.testAt .running [] [dtrtrs.flag] (scanEnv ρ n k)
      ((m.upd info (.int k)).upd flag (.logical false)) = some false) :
    eval I τ (diagonalScan.lower dtrtrs.toInterface dtrtrs.depth) ρ m =
      some ((m.upd info (.int k)).upd flag (.logical false)) := by
  let test := fun j s => (I.testAt .running [] [dtrtrs.flag] (scanEnv ρ n j) s).map (·, s)
  let body := fun j => eval I τ (.seq scanIndex (.ite (.condition diagonalZero) []
    (dtrtrs.inputs [diagonalZero]) (.call (.running false) [] [] [dtrtrs.flag]) .skip))
    (scanEnv ρ n j)
  have hstep (j : Nat) (hj : j < k) : body j (scanMemory m info flag k j) =
      some (scanMemory m info flag k (j + 1)) := by
    change (eval I τ scanIndex _ _).bind _ = _
    rw [hwrite j hj, Option.bind_some]
    rw [eval_branch _ _ (hzero j hj)]
    by_cases h : j + 1 = k
    · simpa [h, scanMemory] using hreturn j h
    · simp [eval, h, scanMemory]
  have hw := whileIter_first_stop test body (scanMemory m info flag k) k
    (fun j hj => by simp [test, hrun j hj]) hstep (by simpa [test, scanMemory] using hstop)
    n 0 (by omega) (by omega)
  have hf : (IExp.var dtrtrs.depth).eval (ρ.pushIdx n).idx = some n := by
    simp [← hd]
  have hstart : scanMemory m info flag k 0 = m := by simp [scanMemory, Nat.ne_of_lt hk]
  simp only [hstart] at hw
  change (Operand.evalList ρ (dtrtrs.inputs [.var "N"])).bind _ = _
  rw [haddr]
  simp only [Option.bind_some, IExp.eval_const, hcount, if_pos hbound]
  change ((IExp.var dtrtrs.depth).eval (ρ.pushIdx n).idx).bind _ = _
  rw [hf]
  change (whileIter test body n 0 m).bind _ = _
  rw [hw]
  simp only [Option.bind_some, scanMemory, if_true]
  exact (eval_branch (τ := τ) scanIndex .skip hstop).trans (by rfl)

end NLAlib.Fortran
