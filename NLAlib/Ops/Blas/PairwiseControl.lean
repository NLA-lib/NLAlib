/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Control.Procedures
public import NLAlib.Ops.Profiles.BlasCert

/-!
# Executing pairwise summation by named recursive calls

Both the recursive program and the certified BLAS linking table instantiate the same
reduction body. Each subcall uses the smaller half or the remaining half. The caller
supplies a length and two buffer views. The unfolding height follows from the length.

## Main results

* `NLAlib.Ops.Blas.pairwiseRun_eq` identifies the result with the certified linked execution.
* `NLAlib.Ops.Blas.pairwiseRun_returns` gives the numerical and memory postcondition.
* `NLAlib.Ops.Blas.pairwiseRun_profile` gives the matching scalar operation count.
-/

@[expose] public section

namespace NLAlib.Ops.Blas

variable {Op Tst K : Type} [Has ScalarOp Op]

/-- A single named procedure for every input length. Compare the size before subtracting or
accessing the input. Both calls finish before the rounded addition. -/
def sumPairwiseProcedure : Procedure Unit Op Unit :=
  ⟨1, 2, sumPairwiseBody
    (fun empty one split => .branch () [.var 0, .const 1] [] empty
      (.branch () [.var 0, .const 2] [] one split))
    .seq (.allocAs .cell) (fun a xs ys => .core (.call (Has.inj a) [] xs ys))
    (fun ds xs ys => .invoke () ds (xs ++ ys))⟩

/-- The single procedure in the table invokes itself on each half. -/
def pairwiseDefs (_ : Unit) : Option (Procedure Unit Op Unit) := some sumPairwiseProcedure

/-- Entry in the routine frame with one dimension and two operand views. -/
def pairwiseCall : Control Unit Op Unit := .invoke () [.var 0] [⟨0, .var 1⟩, ⟨1, .var 2⟩]

/-- Execute the named procedure at its size-derived unfolding height. -/
def pairwiseRun (I : Interp Op Tst K) (τ : Tape K) (n : ℕ) (x z : ℕ × ℕ) (m : Mem K) :=
  Control.run pairwiseDefs I.withDimensionLT τ (7 * (Nat.clog 2 n + 1) + 1)
    pairwiseCall (Env.frame [n] [x, z]) m

variable [Has Blas1Op Op] [Apart Blas1Op ScalarOp Op]

private def splitRun (J : Interp Op Tst K) (τ : Tape K) (n : ℕ) (x z : ℕ × ℕ)
    (m : Mem K) : Option (Mem K) := do
  let b := m.store.length
  let left ← J.callS (Has.inj Blas1Op.sum) [n / 2] [x] [(b, 0)] τ ⟨m.store.push 2, m.pos⟩
  let right ← J.callS (Has.inj Blas1Op.sum) [n - n / 2] [(x.1, x.2 + n / 2)] [(b, 1)] τ left
  let result ← J.callS (Has.inj ScalarOp.add) [] [(b, 0), (b, 1)] [z] τ right
  return ⟨result.store.pop, result.pos⟩

omit [Apart Blas1Op ScalarOp Op] in
private theorem eval_body (J : Interp Op Tst K) (τ : Tape K) (n : ℕ) (x z : ℕ × ℕ)
    (m : Mem K) :
    eval J τ (Ops.sumPairwise (Op := Op) (Tst := Tst)) (Env.frame [n] [x, z]) m =
      if n = 0 then J.callS (Has.inj (ScalarOp.lit 0)) [] [] [z] τ m
      else if n = 1 then J.callS (Has.inj ScalarOp.copy) [] [x] [z] τ m
      else splitRun J τ n x z m := by
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  all_goals simp [Ops.sumPairwise, sumPairwiseBody, Stmt.ifZero, Stmt.ifPos, eval, IExp.eval,
    Env.frame, Env.pushIdx, Env.pushBuf, Operand.eval, Operand.evalList, IExp.evalList, iter,
    splitRun, show ∀ n : ℕ, 2 ≤ n → 1 - n = 0 by omega,
    show ∀ n : ℕ, 2 ≤ n → 1 - (n - 1) = 0 by omega,
    show ∀ n : ℕ, 2 ≤ n → 1 - (1 - n / 2) = 1 by omega, *]
  simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega), Option.map_eq_bind]
  rfl

private abbrev linked (I : Interp Op Tst K) (k : ℕ) :=
  I.link ((sumPairwiseTable (Op := Op) (Tst := Tst)).iter k)

private theorem linked_scalar (I : Interp Op Tst K) (k : ℕ) (a : ScalarOp) :
    (linked I k).callS (Has.inj a) = I.callS (Has.inj a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext d xs ys τ m
    rw [linked, Table.iter, ← Interp.link_comp, Interp.link_callS_inr]
    · exact congrFun (congrFun (congrFun (congrFun (congrFun ih d) xs) ys) τ) m
    · simp [sumPairwiseTable]

private theorem linked_sum (I : Interp Op Tst K) (k n : ℕ) (x z : ℕ × ℕ) (τ : Tape K)
    (m : Mem K) :
    (linked I (k + 1)).callS (Has.inj Blas1Op.sum) [n] [x] [z] τ m =
      if m.Live [x, z] then
        if n = 0 then I.callS (Has.inj (ScalarOp.lit 0)) [] [] [z] τ m
        else if n = 1 then I.callS (Has.inj ScalarOp.copy) [] [x] [z] τ m
        else splitRun (linked I k) τ n x z m
      else none := by
  have ht : (sumPairwiseTable (Tst := Tst) (Op := Op)) (Has.inj Blas1Op.sum) =
      .inl sumPairwiseRoutine.impl := by simp [sumPairwiseTable]
  rw [linked, Table.iter, ← Interp.link_comp, Interp.link_callS_inl _ ht]
  have fit : (sumPairwiseRoutine (Op := Op) (Tst := Tst)).impl.Fits 1 1 1 := ⟨rfl, rfl, rfl⟩
  change (if m.Live [x, z] then if (sumPairwiseRoutine (Op := Op) (Tst := Tst)).impl.Fits 1 1 1 then
    eval (linked I k) τ Ops.sumPairwise
    (Env.frame [n] [x, z]) m else none else none) = _
  rw [if_pos fit, eval_body, linked_scalar, linked_scalar]

private def activateSum (I : Interp Op Tst K) (τ : Tape K) (h n : ℕ) (x z : ℕ × ℕ) (m : Mem K) :=
  match (if m.Live [x, z] then some (Env.frame [n] [x, z]) else none) with
  | some env => Control.run pairwiseDefs I.withDimensionLT τ h sumPairwiseProcedure.body env m
  | none => Control.Result.fault

omit [Has Blas1Op Op] [Apart Blas1Op ScalarOp Op] in
private theorem run_call_frame (I : Interp Op Tst K) (τ : Tape K) (ρ : Env) (m : Mem K)
    (h : ℕ) {d : IExp} {a b : Operand} {n : ℕ} {x z : ℕ × ℕ} (hd : d.eval ρ.idx = some n)
    (ha : a.eval ρ = some x) (hb : b.eval ρ = some z) :
    Control.run pairwiseDefs I.withDimensionLT τ (h + 1) (.invoke () [d] [a, b]) ρ m =
      activateSum I τ h n x z m := by
  by_cases live : m.Live [x, z] <;>
    simp [Control.run, Control.resolve, pairwiseDefs, Control.inFrame, IExp.evalList,
      Operand.evalList, hd, ha, hb, live, activateSum, sumPairwiseProcedure]

/-- In a split, the two calls use the same scratch buffer. The bit of extra unfolding height
for the first call comes from its position in the right-associated sequence. -/
private def splitControl (I : Interp Op Tst K) (τ : Tape K) (h n : ℕ) (x z : ℕ × ℕ)
    (m : Mem K) : Control.Result K :=
  let b := m.store.length
  Control.andThen
    (Control.andThen (activateSum I τ (h + 2) (n / 2) x (b, 0) ⟨m.store.push 2, m.pos⟩) fun mid =>
      Control.andThen (activateSum I τ (h + 1) (n - n / 2) (x.1, x.2 + n / 2) (b, 1) mid)
        fun last =>
        Control.fromOption (I.callS (Has.inj ScalarOp.add) [] [(b, 0), (b, 1)] [z] τ last))
    (fun out => .returned ⟨out.store.pop, out.pos⟩)

omit [Has Blas1Op Op] [Apart Blas1Op ScalarOp Op] in
private theorem enter_step (I : Interp Op Tst K) (τ : Tape K) (h n : ℕ) (x z : ℕ × ℕ)
    (m : Mem K) :
    activateSum I τ (h + 7) n x z m =
      if m.Live [x, z] then
        if n < 1 then Control.fromOption (I.callS (Has.inj (ScalarOp.lit 0)) [] [] [z] τ m)
        else if n < 2 then Control.fromOption (I.callS (Has.inj ScalarOp.copy) [] [x] [z] τ m)
        else splitControl I τ h n x z m
      else .fault := by
  let env := Env.frame [n] [x, z]
  let inner := env.pushBuf m.store.length
  let mem : Mem K := ⟨m.store.push 2, m.pos⟩
  have test (v : ℕ) : I.withDimensionLT.testAt () [.var 0, .const v] [] env m =
      some (n < v : Bool) := rfl
  have branch (d : ℕ) (v : ℕ) (yes no : Control Unit Op Unit) :
      Control.run pairwiseDefs I.withDimensionLT τ (d + 1)
        (.branch () [.var 0, .const v] [] yes no) env m =
        Control.run pairwiseDefs I.withDimensionLT τ d (if (n < v : Bool) then yes else no)
          env m := by rw [Control.run, test]
  unfold activateSum
  split_ifs with hl ha hb
  all_goals first | rfl | skip
  all_goals change Control.run pairwiseDefs I.withDimensionLT τ (h + 7) _ env m = _
  all_goals simp only [sumPairwiseProcedure, sumPairwiseBody, *, decide_true, decide_false,
    Bool.false_eq_true, if_true, if_false]
  all_goals first | rfl | skip
  let half := IExp.var 0 / .const 2
  have left := run_call_frame I τ inner mem (h + 2) (d := half) (a := ⟨0, .var 1⟩)
    (b := ⟨2, .const 0⟩) (n := n / 2) (x := x) (z := (m.store.length, 0)) rfl rfl rfl
  have right (mid : Mem K) := run_call_frame I τ inner mid (h + 1) (d := .var 0 - half)
    (a := ⟨0, .var 1 + half⟩) (b := ⟨2, .const 1⟩) (n := n - n / 2)
    (x := (x.1, x.2 + n / 2)) (z := (m.store.length, 1)) rfl rfl rfl
  unfold splitControl
  dsimp only [mem] at left
  dsimp only
  rw [← left]
  simp only [← right]
  rfl

private theorem enter_eq (I : Interp Op Tst K) (τ : Tape K) (k n h : ℕ)
    (depth : Nat.clog 2 n < k) (height : 7 * k ≤ h) (x z : ℕ × ℕ) (m : Mem K) :
    activateSum I τ h n x z m =
      Control.fromOption ((linked I k).callS (Has.inj Blas1Op.sum) [n] [x] [z] τ m) := by
  induction k generalizing n h x z m with
  | zero => omega
  | succ k ih =>
    obtain ⟨d, rfl⟩ : ∃ d, h = d + 7 := ⟨h - 7, by omega⟩
    rw [enter_step, linked_sum]
    by_cases live : m.Live [x, z]
    · simp only [live, if_true]
      obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
      · rfl
      · rfl
      · rw [if_neg (by omega : ¬n < 1), if_neg (by omega : ¬n < 2),
          if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1)]
        obtain ⟨left, right⟩ := clog_halves_lt hn depth
        simp only [splitControl, splitRun, ih _ (d + 2) left (by omega),
          ih _ (d + 1) right (by omega), linked_scalar]
        cases (linked I k).callS (Has.inj Blas1Op.sum) [n / 2] [x] [(m.store.length, 0)] τ
          ⟨m.store.push 2, m.pos⟩ with
        | none => rfl
        | some mid =>
          simp only [Control.fromOption, Control.andThen, bind, Option.bind_some]
          cases (linked I k).callS (Has.inj Blas1Op.sum) [n - n / 2] [(x.1, x.2 + n / 2)]
            [(m.store.length, 1)] τ mid with
          | none => rfl
          | some last =>
            simp only [Option.bind_some]
            cases I.callS (Has.inj ScalarOp.add) [] [(m.store.length, 0), (m.store.length, 1)]
              [z] τ last <;> rfl
    · simp [live, Control.fromOption]

/-- Named recursion and the linked sum return the same full memory or the same fault on
every input. The logarithmic size bound guarantees the named runner never exhausts. -/
theorem pairwiseRun_eq (I : Interp Op Tst K) (τ : Tape K) (n : ℕ) (x z : ℕ × ℕ) (m : Mem K) :
    pairwiseRun I τ n x z m = Control.fromOption
      ((I.link (sumPairwiseTable.iter (Nat.clog 2 n + 1))).callS
        (Has.inj Blas1Op.sum) [n] [x] [z] τ m) := by
  rw [← enter_eq I τ _ n _ (Nat.lt_succ_self _) le_rfl x z m]
  exact run_call_frame I τ (Env.frame [n] [x, z]) m _ rfl rfl rfl

/-- On initialized, separated operands, named recursion returns the pairwise error bound.
Only the output cell changes, including when the input is empty. -/
theorem pairwiseRun_returns [Inhabited K] {M : Machine K} {I : Interp Op Tst K}
    (hI : IsScalar M I) {u : ℝ} {dec : K → ℝ} (hM : StdModel u dec M) (hu : 0 ≤ u)
    (τ : Tape K) (n : ℕ) (x z : ℕ × ℕ) (m : Mem K) (xs : List K)
    (live : m.Live [x, z]) (apart : x.1 ≠ z.1) (read : m.store.readBlock x.1 x.2 n = some xs)
    (room : z.2 < m.store.len z.1) :
    ∃ v, pairwiseRun I τ n x z m = .returned (m.updBlock z [v]) ∧
      IsSumErr dec (pairSumErr u n) n (vec xs) v := by
  let k := Nat.clog 2 n + 1
  let C := (sumRel dec (pairSumErr u)).spec (OutApart fun j => Nat.clog 2 j < k)
  have cert := (sumPairwise_iter_certifies hM hu k).satisfies I hI
  rw [Profile.iter_table] at cert
  have pre : (C.on .total [n] [x] [z] τ m).pre m := by
    refine ⟨rfl, ⟨Nat.lt_succ_self _, ?_⟩, fun _ => ⟨live, ⟨[xs], ?_, trivial⟩, ?_⟩⟩
    · simpa only [List.mem_singleton, forall_eq] using apart
    · simp [Mem.readBlocks, read, sumRel]
    · exact ⟨room, trivial⟩
  obtain ⟨hl, out, hc, shape, post⟩ := Interp.satisfies_total_iff.mp cert.2 [n] [x] [z] τ m pre
  have ok := Interp.callS_eq_some_iff.mpr ⟨hl, hc, shape⟩
  obtain ⟨inputs, data, _, outputs, lens, rel, hout⟩ := post
  change m.readBlocks [x] [n] = some inputs at data
  have he : [xs] = inputs := by simpa [Mem.readBlocks, read] using data
  subst inputs
  obtain ⟨ys, rfl⟩ := List.length_eq_one_iff.mp (show outputs.length = 1 by
    simpa using congrArg List.length lens)
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (List.cons.inj lens).1
  refine ⟨v, ?_, rel⟩
  rw [pairwiseRun_eq]
  change (linked I k).callS (Has.inj Blas1Op.sum) [n] [x] [z] τ m = some out at ok
  rw [ok, hout]
  rfl

/-- The standard profile realizing the named program counts one copy per nonempty leaf
and one addition per internal node, or a single zero literal for an empty input. -/
theorem pairwiseRun_profile (I : Interp Op Tst K) (τ : Tape K) (n : ℕ) (x z : ℕ × ℕ) (m : Mem K) :
    let profile := (sumPairwise (Op := Op) (Tst := Tst)).iter (Nat.clog 2 n + 1)
    pairwiseRun I τ n x z m = Control.fromOption
      ((I.link profile.table).callS (Has.inj Blas1Op.sum) [n] [x] [z] τ m) ∧
    profile.cost (Has.inj Blas1Op.sum) [n] = pairCount n := by
  dsimp only
  rw [Profile.iter_table]
  exact ⟨pairwiseRun_eq I τ n x z m, sumPairwise_iter_cost_sum _ _ (Nat.lt_succ_self _)⟩

end NLAlib.Ops.Blas
