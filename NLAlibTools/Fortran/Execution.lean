/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dtrtrs

/-!
# Execution of the triangular-solve import

The control-flow model represents finite double values by rationals for comparison.
Integer arithmetic is checked against the default signed 32-bit range. The only
double literals interpreted here are the two constants of the pinned source.
Subroutine calls have a supplied interpretation; the singular trial works for every
such interpretation.

## Main results

A singular padded matrix with two earlier nonzero diagonal entries returns its third
diagonal index, leaving the right-hand-side buffer unchanged even with zero columns.
-/

@[expose] public section

namespace NLAlib.Fortran

open Ops

/-- Scalar values of the trial, kept distinct across source types. -/
inductive Value where
  /-- A signed default integer. -/
  | int (n : Int)
  /-- A logical value. -/
  | logical (b : Bool)
  /-- A character value. -/
  | chr (s : String)
  /-- A finite scalar represented exactly for comparisons. -/
  | real (r : Rat)
  deriving DecidableEq, Repr

/-- A buffer handle and base offset. -/
abbrev Address := Nat × Nat

/-- Enforce the selected default integer range. -/
def checkedInteger (n : Int) : Option Value :=
  if -2147483648 ≤ n ∧ n ≤ 2147483647 then some (.int n) else none

/-- Evaluate supported pure operators. Character comparisons use the ASCII LSAME profile. -/
def applyOperator : String → List Value → Option Value
  | "LSAME", [.chr a, .chr b] =>
    return .logical (a.toList.head?.map Char.toUpper == b.toList.head?.map Char.toUpper)
  | "+", [.int a, .int b] => checkedInteger (a + b)
  | "*", [.int a, .int b] => checkedInteger (a * b)
  | "/", [.int a, .int b] => if b = 0 then none else checkedInteger (a.tdiv b)
  | ".GT.", [.int a, .int b] => return .logical (b < a)
  | "-", [.int a, .int b] => checkedInteger (a - b)
  | "-", [.real a] => return .real (-a)
  | "/", [.real a, .real b] => if b = 0 then none else some (.real (a / b))
  | "ABS", [.real a] => return .real (if a < 0 then -a else a)
  | ".GE.", [.real a, .real b] => return .logical (b ≤ a)
  | ".GE.", [.int a, .int b] => return .logical (b ≤ a)
  | ".OR.", [.logical a, .logical b] => return .logical (a || b)
  | "MIN", [.int a, .int b] => return .int (min a b)
  | "MAX", [.int a, .int b] => return .int (max a b)
  | "-", [.int a] => checkedInteger (-a)
  | ".NOT.", [.logical a] => return .logical (!a)
  | ".AND.", [.logical a, .logical b] => return .logical (a && b)
  | ".EQ.", [.int a, .int b] => return .logical (a == b)
  | ".EQ.", [.real a, .real b] => return .logical (a == b)
  | ".NE.", [.int a, .int b] => return .logical (a != b)
  | ".NE.", [.real a, .real b] => return .logical (a != b)
  | ".LT.", [.int a, .int b] => return .logical (a < b)
  | ".LT.", [.real a, .real b] => return .logical (a < b)
  | _, _ => none

/-- Read an element in a default lower-bound-one, column-major assumed-size matrix. -/
def readMatrix (m : Mem Value) (a ld : Address) (values : List Value) : Option Value := do
  let [.int row, .int col] := values | none
  let .int stride ← m.store.get ld.1 ld.2 | none
  guard (1 ≤ row && row ≤ stride && 1 ≤ col)
  m.store.get a.1 (a.2 + ((col - 1) * stride + row - 1).toNat)

/-- Evaluate a typed source expression at its supplied addresses. -/
def readExpr (i : Interface) (addr : String → Option Address) (m : Mem Value) :
    Expr → Option Value
  | .var n => do
    let a ← addr n
    m.store.get a.1 a.2
  | .int n => checkedInteger n
  | .real "0.0D+0" => return .real 0
  | .real "1.0D+0" => return .real 1
  | .real _ => none
  | .chr s => return .chr s
  | .app n es => do
    let vs ← es.mapM (readExpr i addr m)
    match (i.find? n).map Decl.shape with
    | some ["*"] => do
      let [.int k] := vs | none
      guard (1 ≤ k)
      let a ← addr n
      m.store.get a.1 (a.2 + (k - 1).toNat)
    | some [ld, "*"] => readMatrix m (← addr n) (← addr ld) vs
    | _ => applyOperator n vs

/-- Evaluator for source expressions at named base addresses. -/
abbrev Reader := (String → Option Address) → Mem Value → Expr → Option Value

/-- Resolve expression names against the ordered inputs of a generated call or test. -/
def readAt (i : Interface) (es : List Expr) (ins : List Address) (m : Mem Value) (e : Expr)
    (reader : Reader := readExpr i) : Option Value :=
  let names := (es.flatMap (Expr.refs i)).eraseDups
  reader (fun n => (names.zip ins).lookup n) m e

/-- Locate an indexed destination relative to its actual base, without reading its old value. -/
def elementAddress (i : Interface) (n : String) (addr : String → Option Address)
    (base : Address) (vs : List Value) (m : Mem Value) : Option Address := do
  match (← i.find? n).shape, vs with
  | ["*"], [.int k] =>
    guard (1 ≤ k)
    return (base.1, base.2 + (k - 1).toNat)
  | [ld, "*"], [.int r, .int c] =>
    let stride ← addr ld
    let .int s ← m.store.get stride.1 stride.2 | none
    guard (1 ≤ r && r ≤ s && 1 ≤ c)
    return (base.1, base.2 + ((c - 1) * s + r - 1).toNat)
  | _, _ => none

/-- Interpretation of the external subroutine calls, with the resolved input/output
addresses and the original actual expressions. -/
abbrev Externals :=
  String → List Expr → List Address → List Address → Mem Value → Option (Mem Value)

/-- Fortran's signed inclusive iteration count. Division is exact integer truncation
towards zero. A zero increment is invalid even when the body would be empty. -/
def tripCount (a z s : Int) : Option Nat :=
  if s = 0 then none
  else if 0 < s then some (if a ≤ z then (z-a).toNat / s.toNat + 1 else 0)
  else some (if z ≤ a then (a-z).toNat / (-s).toNat + 1 else 0)

/-- The descriptor captures the first value and step without reevaluating source expressions. -/
def rangeDescriptor (a z s : Int) : Option Nat := do
  guard (-2147483648 ≤ a ∧ a ≤ 2147483647)
  guard (-2147483648 ≤ s ∧ s ≤ 2147483647)
  let n ← tripCount a z s
  let bias : Int := 2147483648
  return (n * doRadix + (a+bias).toNat) * doRadix + (s+bias).toNat

/-- Decode a DO index including the final control-variable assignment on normal exit. -/
def rangeValue (descriptor k : Nat) : Int :=
  let bias : Int := 2147483648
  let start := (Int.ofNat ((descriptor / doRadix) % doRadix)) - bias
  let step := (Int.ofNat (descriptor % doRadix)) - bias
  start + k * step

/-- Interpret the pilot scalar primitives with the supplied external operation behavior. -/
def interpretation (i : Interface) (external : Externals)
    (reader : Reader := readExpr i) : Interp Op Test Value where
  call o ds ins outs _ m := do
    match o with
    | .invoke n es => external n es ins outs m
    | .assign _ e =>
      let [a] := outs | none
      m.write a [← readAt i [e] ins m e reader]
    | .store n ks e =>
      let [base] := outs | none
      let es := [Expr.app n ks, e]
      let addr := fun x => (((es.flatMap (Expr.refs i)).eraseDups).zip ins).lookup x
      let a ← elementAddress i n addr base (← ks.mapM (reader addr m)) m
      m.write a [← reader addr m e]
    | .index _ =>
      let [a] := outs | none
      let [n] := ds | none
      m.write a [← checkedInteger n]
    | .rangeIndex _ =>
      let [a] := outs | none
      let [desc, k] := ds | none
      m.write a [← checkedInteger (rangeValue desc k)]
    | .running b =>
      let [a] := outs | none
      m.write a [.logical b]
  test t _ ins m := do
    match t with
    | .running =>
      let [a] := ins | none
      let .logical b ← m.store.get a.1 a.2 | none
      return b
    | .condition e =>
      let .logical b ← readAt i [e] ins m e reader | none
      return b
    | .count _ | .range .. => none
  index t ins m := do
    match t with
    | .count e =>
      let .int n ← readAt i [e] ins m e reader | none
      return n.toNat
    | .range a z s =>
      let readInt := fun e => do
        let .int v ← readAt i [a,z,s] ins m e reader | none
        pure v
      rangeDescriptor (← readInt a) (← readInt z) (← readInt s)
    | _ => none

/-- Execute one concrete lowered call when its dimension and address lookups succeed,
its operands are live, and its primitive implementation preserves the store shape. -/
theorem eval_call_of {I : Interp Op Test Value} {t : Tape Value} {ρ : Env}
    {m result : Mem Value} {o : Op} {ds : List IExp} {ins outs : List Operand}
    {dims : List Nat} {a b : List Address} (hd : IExp.evalList ρ.idx ds = some dims)
    (hin : Operand.evalList ρ ins = some a) (hout : Operand.evalList ρ outs = some b)
    (hlive : m.Live (a ++ b)) (hshape : result.store.shape = m.store.shape)
    (hc : I.call o dims a b t m = some result) :
    eval I t (.call o ds ins outs) ρ m = some result := by
  simp only [eval, hd, hin, hout, Option.bind_some]
  exact Interp.callS_eq_some_iff.mpr ⟨hlive, hc, hshape⟩

/-- The three-by-three input has leading dimension four; padding and irrelevant cells
are uninitialized. A starts at offset one. B contains two sentinels and INFO starts unset. -/
def singularMemory : Mem Value :=
  let scalar := fun (v : Value) => [some v]
  let a : Buf Value := [none, some (.real 7), none, none, none, none, some (.real (-2)),
    none, none, none, none, some (.real 0)]
  ⟨[scalar (.chr "U"), scalar (.chr "N"), scalar (.chr "N"), scalar (.int 3),
     scalar (.int 0), a, scalar (.int 4), [some (.real 31), some (.real 47)],
     scalar (.int 3), [none]], 0⟩

/-- The array span dimensions precede the offsets of the ten dummy arguments. -/
def singularEnv : Env := Env.frame [11, 1]
  [(0,0), (1,0), (2,0), (3,0), (4,0), (5,1), (6,0), (7,1), (8,0), (9,0)]

-- Reducing the nested conditionals of the complete generated procedure needs a deeper stack.
set_option maxRecDepth 10000 in
/-- With a first zero at position three, including when there are no right-hand sides,
the actual generated tree changes just INFO. Universality in the external implementation
includes one that fails on every invocation. -/
theorem dtrtrs_singular_trial (external : Externals) :
    eval (interpretation dtrtrs.toInterface external) (fun _ _ => .int 0)
      dtrtrs.routine.body singularEnv singularMemory =
      some (singularMemory.upd (9, 0) (.int 3)) := by
  cbv

end NLAlib.Fortran
