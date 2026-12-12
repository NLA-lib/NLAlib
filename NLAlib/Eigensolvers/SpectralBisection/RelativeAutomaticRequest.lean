/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticLog
public import NLAlib.Ops.Logic.Allocation

/-!
# Numerical evaluation of the automatic request schedule

The straight-line calculation and its five bounded searches use only the order,
the two request words and the machine. Its compilation is checked against the actual Ops body.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.Request.row_writes`
  relates evaluation of a request instruction to its register write.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops
namespace Request

/-- A request port, a parameter port, or one of the 65 scoped temporary cells. -/
inductive Reg where
  /-- Stored relative tolerance. -/
  | delta
  /-- Stored failure request. -/
  | prob
  /-- Inner radius word. -/
  | radius
  /-- Inner tolerance word. -/
  | eps
  /-- Sign stopping threshold. -/
  | beta
  /-- Depth before index conversion. -/
  | depth
  /-- Step budget before index conversion. -/
  | steps
  /-- Scoped temporary register. -/
  | tmp (i : Fin 65)
  deriving DecidableEq

/-- One single-result arithmetic expression. -/
inductive Expr where
  /-- Load a machine literal. -/
  | lit (q : ℚ)
  /-- Compute a machine square root. -/
  | sqrt (x : Reg)
  /-- Run the bounded doubling search. -/
  | log (x : Reg)
  /-- Select the smaller stored word. -/
  | minimum (x y : Reg)
  /-- Add the operands. -/
  | add (x y : Reg)
  /-- Subtract the second operand. -/
  | sub (x y : Reg)
  /-- Multiply the operands. -/
  | mul (x y : Reg)
  /-- Divide by the second operand. -/
  | div (x y : Reg)

/-- Write the computed expression to its destination. -/
structure Row where
  /-- Register receiving the result. -/
  dest : Reg
  /-- Expression evaluated before the write. -/
  expr : Expr

/-- Instruction list in execution order. -/
def rows : List Row := [
  ⟨.radius, .lit 1⟩,
  ⟨.tmp 2, .lit 2⟩,
  ⟨.tmp 3, .lit 5⟩,
  ⟨.tmp 4, .lit 64⟩,
  ⟨.tmp 5, .lit 52⟩,
  ⟨.tmp 6, .lit 96⟩,
  ⟨.tmp 7, .lit 12⟩,
  ⟨.tmp 8, .lit 16⟩,
  ⟨.tmp 9, .lit (3/4)⟩,
  ⟨.tmp 10, .lit (1/65536)⟩,
  ⟨.tmp 11, .lit (5/2)⟩,
  ⟨.tmp 12, .sqrt (.tmp 0)⟩,
  ⟨.tmp 14, .add (.tmp 12) (.radius)⟩,
  ⟨.tmp 15, .mul (.tmp 4) (.tmp 14)⟩,
  ⟨.tmp 16, .div (.delta) (.tmp 15)⟩,
  ⟨.eps, .minimum (.tmp 10) (.tmp 16)⟩,
  ⟨.tmp 18, .div (.radius) (.eps)⟩,
  ⟨.tmp 19, .log (.tmp 18)⟩,
  ⟨.depth, .add (.tmp 19) (.tmp 3)⟩,
  ⟨.tmp 22, .add (.depth) (.radius)⟩,
  ⟨.tmp 23, .minimum (.tmp 0) (.tmp 22)⟩,
  ⟨.tmp 24, .mul (.tmp 0) (.tmp 23)⟩,
  ⟨.tmp 25, .lit 3⟩,
  ⟨.tmp 26, .minimum (.tmp 0) (.tmp 25)⟩,
  ⟨.tmp 27, .mul (.tmp 24) (.tmp 26)⟩,
  ⟨.tmp 28, .sqrt (.tmp 27)⟩,
  ⟨.tmp 29, .mul (.tmp 6) (.tmp 24)⟩,
  ⟨.tmp 30, .div (.tmp 29) (.prob)⟩,
  ⟨.tmp 31, .log (.tmp 30)⟩,
  ⟨.tmp 32, .sqrt (.tmp 31)⟩,
  ⟨.tmp 33, .sqrt (.tmp 2)⟩,
  ⟨.tmp 34, .mul (.tmp 2) (.tmp 33)⟩,
  ⟨.tmp 35, .mul (.tmp 34) (.tmp 12)⟩,
  ⟨.tmp 36, .add (.tmp 35) (.tmp 32)⟩,
  ⟨.tmp 37, .mul (.depth) (.depth)⟩,
  ⟨.tmp 38, .mul (.tmp 5) (.tmp 37)⟩,
  ⟨.tmp 39, .mul (.tmp 2) (.depth)⟩,
  ⟨.tmp 40, .sub (.tmp 39) (.radius)⟩,
  ⟨.tmp 41, .mul (.tmp 38) (.tmp 40)⟩,
  ⟨.tmp 42, .mul (.tmp 41) (.tmp 28)⟩,
  ⟨.tmp 43, .mul (.tmp 42) (.tmp 36)⟩,
  ⟨.tmp 44, .sub (.depth) (.radius)⟩,
  ⟨.tmp 45, .mul (.tmp 44) (.tmp 44)⟩,
  ⟨.tmp 46, .mul (.tmp 45) (.eps)⟩,
  ⟨.tmp 47, .sqrt (.prob)⟩,
  ⟨.tmp 48, .mul (.tmp 46) (.tmp 47)⟩,
  ⟨.tmp 49, .div (.tmp 48) (.tmp 43)⟩,
  ⟨.beta, .mul (.tmp 9) (.tmp 49)⟩,
  ⟨.tmp 52, .mul (.tmp 7) (.tmp 0)⟩,
  ⟨.tmp 53, .mul (.tmp 52) (.depth)⟩,
  ⟨.tmp 54, .mul (.tmp 53) (.tmp 22)⟩,
  ⟨.tmp 55, .div (.tmp 54) (.prob)⟩,
  ⟨.tmp 56, .log (.tmp 55)⟩,
  ⟨.tmp 57, .mul (.tmp 2) (.tmp 56)⟩,
  ⟨.tmp 58, .mul (.tmp 8) (.tmp 0)⟩,
  ⟨.tmp 59, .div (.tmp 58) (.beta)⟩,
  ⟨.tmp 60, .log (.tmp 59)⟩,
  ⟨.tmp 61, .log (.tmp 60)⟩,
  ⟨.tmp 62, .add (.tmp 11) (.tmp 57)⟩,
  ⟨.tmp 63, .add (.tmp 62) (.tmp 61)⟩,
  ⟨.steps, .add (.tmp 63) (.tmp 2)⟩]

/-- Addresses in the schedule's actual caller. -/
def Reg.addr : Reg → ℕ × ℕ
  | .delta => (1,0) | .prob => (2,0) | .radius => (8,0) | .eps => (8,1)
  | .beta => (8,2) | .depth => (9,0) | .steps => (9,1) | .tmp i => (10,i)

/-- Operand expression inside the schedule after allocation. -/
def Reg.operand : Reg → Operand
  | .delta => ⟨0,.var 2⟩ | .prob => ⟨1,.var 3⟩ | .radius => ⟨2,.var 4⟩
  | .eps => ⟨2,.var 4 + .const 1⟩ | .beta => ⟨2,.var 4 + .const 2⟩
  | .depth => ⟨3,.var 5⟩ | .steps => ⟨4,.var 6⟩ | .tmp i => ⟨5,.const i⟩

/-- Destination layouts for the allocated schedule. -/
def frame (n fuel : ℕ) := Env.frame [n,fuel] [(1,0),(2,0),(8,0),(9,0),(9,1)]

@[simp] theorem operand_eval (r : Reg) (n fuel : ℕ) :
    r.operand.eval ((frame n fuel).pushBuf 10) = some r.addr := by cases r <;> rfl

/-- Compile the scalar rows, including framed minimum and doubling searches. -/
def Row.code (row : Row) : Stmt DenseOp ScalarIndex.Queries :=
  let z := row.dest.operand
  match row.expr with
  | .lit q => .call (.scalar (.lit q)) [] [] [z]
  | .sqrt x => .call (.scalar .sqrt) [] [x.operand] [z]
  | .log x => .frame [.var 1] [x.operand,z] logBudget
  | .minimum x y => .frame [] [x.operand,y.operand,z] minimum
  | .add x y => .call (.scalar .add) [] [x.operand,y.operand] [z]
  | .sub x y => .call (.scalar .sub) [] [x.operand,y.operand] [z]
  | .mul x y => .call (.scalar .mul) [] [x.operand,y.operand] [z]
  | .div x y => .call (.scalar .div) [] [x.operand,y.operand] [z]

/-- Right-associated instruction sequence, as built by the program notation. -/
def code : List Row → Stmt DenseOp ScalarIndex.Queries
  | [] => .skip
  | [x] => x.code
  | x :: y :: ys => x.code.seq (code (y :: ys))

theorem schedule_eq_code : schedule = .alloc (.const 65)
    ((Stmt.call (.index .toScalar) [.var 0] [] [⟨5,.const 0⟩]).seq (code rows)) := by rfl

/-- A definite value exists only for initialized registers. -/
abbrev Words := Reg → Option ℝ

/-- Scalar evaluation for the fixed adversarial arithmetic functions. -/
noncomputable def Expr.value (M : Machine ℝ) (fuel : ℕ) (w : Words) : Expr → Option ℝ
  | .lit q => some (M.lit q)
  | .sqrt x => M.sqrt <$> w x
  | .log x => (w x).bind (logValue M fuel)
  | .minimum x y => do return min (← w x) (← w y)
  | .add x y => do return M.add (← w x) (← w y)
  | .sub x y => do return M.sub (← w x) (← w y)
  | .mul x y => do return M.mul (← w x) (← w y)
  | .div x y => do return M.div (← w x) (← w y)

/-- Run the request-only schedule on numerical values. -/
noncomputable def evalRows (M : Machine ℝ) (fuel : ℕ) : List Row → Words → Option Words
  | [], w => some w
  | r :: rs, w => do
    let v ← r.expr.value M fuel w
    evalRows M fuel rs (Function.update w r.dest (some v))

/-- The input registers immediately after the dimension literal. -/
def initial (M : Machine ℝ) (n : ℕ) (δ p : ℝ) : Words
  | .delta => some δ | .prob => some p
  | .tmp i => if i.val = 0 then some (M.lit (n : ℚ)) else none
  | _ => none

/-- Evaluate only the request arithmetic, without a matrix, tape, multiplication or QR. -/
noncomputable def compute (M : Machine ℝ) (n a b : ℕ) (δ p : ℝ) : Option Words :=
  evalRows M (32 * (n+a+b+16)) rows (initial M n δ p)

/-- The live registers of the request evaluator agree with an Ops memory. -/
def Reads (w : Words) (m : Mem ℝ) : Prop :=
  ∀ r v, w r = some v → m.store.get r.addr.1 r.addr.2 = some v

private theorem minimum_writes {I : Interp DenseOp ScalarIndex.Queries ℝ} {M : Machine ℝ}
    (hs : IsScalar M I) (hc : IsCmp id I) {τ : Tape ℝ} {m : Mem ℝ} {x y z : ℕ × ℕ}
    {vx vy : ℝ} (hx : m.store.get x.1 x.2 = some vx) (hy : m.store.get y.1 y.2 = some vy)
    (hz : z.2 < m.store.len z.1) :
    Writes .total I τ minimum (Env.frame [] [x,y,z]) (Store.inBlock z.1 z.2 1)
      (fun t => t.pos = m.pos ∧ t.store.get z.1 z.2 = some (min vx vy)) m := by
  unfold minimum
  apply writes_ite rfl rfl (hc.test_le (d := []) hx hy)
  by_cases h : vx ≤ vy
  · simp only [id_eq, h, decide_true, ↓reduceIte, min_eq_left h]
    exact writes_call_un (hs .copy) (x := x) rfl rfl trivial hx rfl hz
  · simp only [id_eq, h, decide_false, Bool.false_eq_true, ↓reduceIte,
      min_eq_right (le_of_not_ge h)]
    exact writes_call_un (hs .copy) (x := y) rfl rfl trivial hy rfl hz

/-- Running one request instruction stores its numerical value in its destination. -/
theorem row_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) (hI : IsIndexLit M I)
    {n fuel : ℕ} {m : Mem ℝ} {w : Words} (read : Reads w m) {τ : Tape ℝ}
    (row : Row) {v : ℝ} (hv : row.expr.value M fuel w = some v)
    (room : row.dest.addr.2 < m.store.len row.dest.addr.1) :
    Writes .total I τ row.code ((frame n fuel).pushBuf 10)
      (Store.inBlock row.dest.addr.1 row.dest.addr.2 1)
      (fun t => t.pos = m.pos ∧ t.store.get row.dest.addr.1 row.dest.addr.2 = some v) m := by
  classical
  rcases row with ⟨z, e⟩
  cases e with
  | lit q =>
    have eq : M.lit q = v := Option.some.inj hv
    subst v
    exact writes_call_const (hS (.lit q)) (operand_eval _ _ _) trivial room
  | sqrt x =>
    obtain ⟨a, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact writes_call_un (hS .sqrt) (by simp [Operand.evalList]) (by simp [Operand.evalList])
      trivial (read x a hx) rfl room
  | log x =>
    obtain ⟨a, hx, ha⟩ := Option.bind_eq_some_iff.mp hv
    have h := logBudget_writes_of_value hS hC hI (read x a hx) ha room (τ := τ)
    exact h.in_frame rfl (by simp [Operand.evalList]) (by
      have := Store.lt_length_of_get (read x a hx)
      have := Store.lt_length_of_lt_len room
      simp [Mem.Live, *])
  | minimum x y =>
    cases hx : w x with
    | none => simp [Expr.value, hx] at hv
    | some a =>
      cases hy : w y with
      | none => simp [Expr.value, hx, hy] at hv
      | some b =>
        have eq : min a b = v := by simpa [Expr.value, hx, hy] using hv
        subst v
        have h := minimum_writes hS hC (read x a hx) (read y b hy) room (τ := τ)
        exact h.in_frame rfl (by simp [Operand.evalList]) (by
          have := Store.lt_length_of_get (read x a hx)
          have := Store.lt_length_of_get (read y b hy)
          have := Store.lt_length_of_lt_len room
          simp [Mem.Live, *])
  | add x y | sub x y | mul x y | div x y =>
    cases hx : w x <;> cases hy : w y <;>
      simp only [Expr.value, hx, hy, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
        Option.pure_def, reduceCtorEq, Option.some.injEq] at hv
    all_goals
      subst v
      have hroom : m.Live [x.addr, y.addr, z.addr] ∧ z.addr.2 < m.store.len z.addr.1 := by
        have hx' := Store.lt_length_of_get (read x _ hx)
        have hy' := Store.lt_length_of_get (read y _ hy)
        have hz' := Store.lt_length_of_lt_len room
        exact ⟨by simpa [Mem.Live] using And.intro hx' (And.intro hy' hz'), room⟩
      first
      | exact writes_call_bin (hS .add) (by simp [Operand.evalList]) (by simp [Operand.evalList])
          trivial (read x _ hx) (read y _ hy) rfl (fun _ => hroom)
      | exact writes_call_bin (hS .sub) (by simp [Operand.evalList]) (by simp [Operand.evalList])
          trivial (read x _ hx) (read y _ hy) rfl (fun _ => hroom)
      | exact writes_call_bin (hS .mul) (by simp [Operand.evalList]) (by simp [Operand.evalList])
          trivial (read x _ hx) (read y _ hy) rfl (fun _ => hroom)
      | exact writes_call_bin (hS .div) (by simp [Operand.evalList]) (by simp [Operand.evalList])
          trivial (read x _ hx) (read y _ hy) rfl (fun _ => hroom)

end Request
end NLAlib.SpectralBisection.RelativeAutomatic
