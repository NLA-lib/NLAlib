/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.RoutineInterface

/-!
# A Fortran subset in the Ops statement language

## Main results

A procedure lowers to an Ops routine built from calls, tests, allocations and bounded loops.
Recovery checks both the control tree and the operand bindings of the supplied routine.
-/

@[expose] public section

namespace NLAlib.Fortran

open Ops

/-- The four explicitly declared scalar source types accepted by the pilot. -/
inductive FType where
  /-- Default signed integer. -/
  | integer
  /-- Logical truth value. -/
  | logical
  /-- Single-character dummy or local. -/
  | character
  /-- Double-precision scalar. -/
  | double
  deriving Repr, DecidableEq

/-- The declared or inferred use of an argument or local. -/
inductive Mode where
  /-- Read-only dummy argument. -/
  | input
  /-- Dummy defined on output. -/
  | output
  /-- Dummy updated in place. -/
  | inout
  /-- Local variable or parameter. -/
  | local
  deriving Repr, DecidableEq

/-- A source expression with case-normalized names and typed declarations. -/
inductive Expr where
  /-- Reference to a variable or named parameter. -/
  | var (name : String)
  /-- Signed integer literal. -/
  | int (val : Int)
  /-- Spelling of a double-precision constant. -/
  | real (token : String)
  /-- Character literal, retaining case and internal spaces. -/
  | chr (val : String)
  /-- Operator, intrinsic, external function or array subscript. -/
  | app (name : String) (args : List Expr)
  deriving Repr, BEq

mutual
  /-- Decide expression equality by recurring on application arguments. -/
  def Expr.decEqSc (a b : Expr) : Decidable (a = b) := by
    cases a <;> cases b <;> try exact isFalse (fun h => Expr.noConfusion h)
    all_goals simp only [Expr.var.injEq, Expr.int.injEq, Expr.real.injEq,
      Expr.chr.injEq, Expr.app.injEq]
    all_goals try infer_instance
    rename_i n xs m ys
    letI : Decidable (xs = ys) := Expr.decEqLs xs ys
    infer_instance
  termination_by sizeOf a
  decreasing_by simp_wf

  /-- Decide equality of argument lists mutually with expression equality. -/
  def Expr.decEqLs (a b : List Expr) : Decidable (a = b) := by
    cases a <;> cases b
    · exact isTrue rfl
    · exact isFalse (by intro h; cases h)
    · exact isFalse (by intro h; cases h)
    · simp only [List.cons.injEq]
      rename_i x xs y ys
      letI : Decidable (x = y) := Expr.decEqSc x y
      letI : Decidable (xs = ys) := Expr.decEqLs xs ys
      infer_instance
  termination_by sizeOf a
  decreasing_by all_goals simp_wf <;> omega
end
instance : DecidableEq Expr := Expr.decEqSc

/-- One scalar, parameter, or assumed-size array declaration. -/
structure Decl where
  /-- Case-normalized variable name. -/
  name : String
  /-- Scalar type, or element type for an array. -/
  ty : FType
  /-- Declared extents, including the final assumed size. -/
  shape : List String := []
  /-- Initializer of a named constant. -/
  value : Option Expr := none
  /-- Access mode or local storage. -/
  access : Mode := .local
  deriving Repr, BEq

/-- The Fortran ABI accompanying an Ops tree. -/
structure Interface where
  /-- Fortran subroutine name. -/
  name : String
  /-- Dummy argument names in calling order. -/
  args : List String
  /-- Declarations, including local constants and variables. -/
  vars : List Decl
  deriving Repr, BEq

/-- Structured executable statements in the accepted fixed-form subset. -/
inductive Code where
  /-- Empty statement or absent ELSE arm. -/
  | skip
  /-- Execute the second statement after normal completion of the first. -/
  | seq (a b : Code)
  /-- Scalar assignment. -/
  | assign (name : String) (val : Expr)
  /-- Write one element at the supplied one-based subscripts. -/
  | store (name : String) (indices : List Expr) (val : Expr)
  /-- Conditional with both alternatives explicit. -/
  | branch (cond : Expr) (yes no : Code)
  /-- Counted DO from one through the entry value of the upper bound. -/
  | count (index : String) (last : Expr) (body : Code)
  /-- Counted DO with initial value, final value and signed increment captured on entry. -/
  | range (index : String) (first last step : Expr) (body : Code)
  /-- An external subroutine invocation with ordered actual arguments. -/
  | invoke (name : String) (args : List Expr)
  /-- Return immediately from the procedure. -/
  | ret
  deriving Repr, BEq

/-- A complete subroutine in the parser’s typed intermediate form. -/
structure Procedure extends Interface where
  /-- Executable source body. -/
  body : Code

/-- Primitive effects used in generated Ops calls. -/
inductive Op where
  /-- Evaluate the given expression and write one output operand. -/
  | assign (name : String) (val : Expr)
  /-- Write one element at the supplied one-based subscripts. -/
  | store (name : String) (indices : List Expr) (val : Expr)
  /-- Call a named dependency with the original actual arguments. -/
  | invoke (name : String) (args : List Expr)
  /-- Write the current one-based DO control value. -/
  | index (name : String)
  /-- Write the signed DO value from the captured range and zero-based iteration. -/
  | rangeIndex (name : String)
  /-- Set the private running flag. -/
  | running (val : Bool)
  deriving Repr, BEq, DecidableEq

/-- Queries used by generated branches and loops. -/
inductive Test where
  /-- Evaluate a logical source expression. -/
  | condition (cond : Expr)
  /-- Evaluate the nonnegative iteration count once on entry. -/
  | count (last : Expr)
  /-- Evaluate all three DO parameters once and capture them for a strided loop. -/
  | range (first last step : Expr)
  /-- Read the private running flag. -/
  | running
  deriving Repr, BEq, DecidableEq

/-- An Ops statement using the Fortran primitive vocabulary. -/
abbrev Tree := Stmt Op Test

/-- Look up a declared variable by its normalized Fortran name. -/
def Interface.find? (i : Interface) (n : String) : Option Decl := i.vars.find? (·.name == n)

/-- Local declarations in allocation order. -/
def Interface.locals (i : Interface) := i.vars.filter (·.access == .local)

/-- Array arguments in the order of the Ops capacity dimensions. -/
def Interface.arrays (i : Interface) :=
  i.args.filter fun n => ((i.find? n).map (·.shape) |>.getD []).length > 0

/-- Frame dimensions are array capacities followed by one base offset per argument. -/
def Interface.depth (i : Interface) := i.arrays.length + i.args.length

/-- Names of the frame buffers before the additional return flag. -/
def Interface.slots (i : Interface) := i.args ++ (i.locals.map (·.name))

/-- Resolve an argument offset or local cell. Unknown names yield an unbound handle. -/
def Interface.operand (i : Interface) (n : String) : Operand :=
  if n ∈ i.args then ⟨i.args.idxOf n, .var (i.arrays.length + i.args.idxOf n)⟩
  else if n ∈ i.slots then ⟨i.slots.idxOf n, .const 0⟩
  else ⟨i.slots.length + 1, .const 0⟩

/-- Buffer holding the private flag that implements RETURN. -/
def Interface.flag (i : Interface) : Operand := ⟨i.slots.length, .const 0⟩

/-- Attach the dimensional and operand interface to a supplied Ops body. -/
def Interface.wrap (i : Interface) (body : Tree) : Routine Op Test where
  nd := i.arrays.length
  ports := i.args.map fun n =>
    let len := fun (d : List Nat) =>
      if n ∈ i.arrays then d[i.arrays.idxOf n]?.getD 0 else 1
    match (i.find? n).map (·.access) with
    | some Mode.output => Port.write len
    | some Mode.inout => Port.update len
    | _ => Port.read len
  body := body

/-- The column stride is read from a separate signed scalar when subscripting a matrix. -/
def Expr.refs (i : Interface) : Expr → List String
  | .var n => [n]
  | .app n xs =>
    let matrix := match i.find? n with
      | some d => n :: d.shape.filter (· != "*")
      | none => []
    matrix ++ xs.flatMap (fun e => e.refs i)
  | _ => []

/-- Supply each required base address once, in expression traversal order. -/
def Interface.inputs (i : Interface) (args : List Expr) :=
  ((args.flatMap (Expr.refs i)).eraseDups).map i.operand

/-- Name of an external array actual, either a whole array or its starting element. -/
def Expr.arrayBase? : Expr → Option String
  | .var n | .app n _ => some n
  | _ => none

/-- Backing buffers updated by a subroutine, in formal-argument order. Shared bases
are listed once. The actual arguments retain the separate subviews and increments. -/
def externalOutputs (name : String) (args : List Expr) : List String :=
  let positions : List Nat := match name with
    | "DTRSM" => [9]
    | "DLASWP" => [1]
    | "DSWAP" => [1, 3]
    | "DSCAL" => [2]
    | "DGER" => [7]
    | _ => []
  (positions.filterMap (fun j => args[j]?.bind Expr.arrayBase?)).eraseDups

/-- The pilot uses a 32-bit signed default integer. A completed loop also needs its
post-loop control value to fit this kind. -/
def maxInteger : Nat := 2147483647

/-- Radix for a biased signed 32-bit DO control word. A range query stores the trip
count in the high part and the initial value and increment in the two low digits. -/
def doRadix : Nat := 2 ^ 32

/-- Largest possible range descriptor, including a traversal of the full integer domain. -/
def maxRange : Nat := (doRadix + 1) * (doRadix * doRadix) - 1

/-- Lower structured control flow to an Ops tree at the current index-binder depth. -/
def Code.lower (i : Interface) (depth : Nat) : Code → Tree
  | .skip => .skip
  | .seq a b =>
    .seq (a.lower i depth) (.ite .running [] [i.flag] (b.lower i depth) .skip)
  | .assign n e => .call (.assign n e) [] (i.inputs [e]) [i.operand n]
  | .store n ks e =>
    .call (.store n ks e) [] (i.inputs [.app n ks, e]) [i.operand n]
  | .branch e a b =>
    .ite (.condition e) [] (i.inputs [e]) (a.lower i depth) (b.lower i depth)
  | .invoke n es =>
    .call (.invoke n es) [] (i.inputs es) ((externalOutputs n es).map i.operand)
  | .ret => .call (.running false) [] [] [i.flag]
  | .count n e b =>
    let setIndex := Stmt.call (Op.index n) [.add (.var (depth + 1)) (.const 1)] [] [i.operand n]
    .bindIdx (.count e) (i.inputs [e]) (.const maxInteger)
      (.whileFuel (.var depth) .running [] [i.flag]
        (.seq setIndex (b.lower i (depth + 2)))
        (.ite .running [] [i.flag] setIndex .skip))
  | .range n first last step b =>
    let descriptor := IExp.var depth
    let setIndex := Stmt.call (Op.rangeIndex n) [descriptor, .var (depth + 1)] [] [i.operand n]
    .bindIdx (.range first last step) (i.inputs [first, last, step]) (.const maxRange)
      (.whileFuel (.div descriptor (.const (doRadix * doRadix))) .running [] [i.flag]
        (.seq setIndex (b.lower i (depth + 2)))
        (.ite .running [] [i.flag] setIndex .skip))

/-- Abstract storage formats of the pilot integer, logical, character and double cells. -/
def FType.format : FType → StorageFormat
  | .integer => ⟨5, 3⟩
  | .logical => ⟨6, 3⟩
  | .character => ⟨7, 0⟩
  | .double => .fp64

/-- Allocate locals in their declared order; initialize parameters before source execution. -/
def Interface.scoped (i : Interface) (body : Tree) : Tree :=
  let withFlag := Stmt.allocAs FType.logical.format (.const 1)
    (.seq (.call (.running true) [] [] [i.flag]) body)
  i.locals.foldr (fun d t =>
    let initialized := match d.value with
      | some e => Stmt.seq (.call (.assign d.name e) [] (i.inputs [e]) [i.operand d.name]) t
      | none => t
    .allocAs d.ty.format (.const 1) initialized) withFlag

/-- Build a fixed Ops routine from the source interface and statement tree. -/
def Procedure.routine (p : Procedure) : Routine Op Test :=
  p.wrap (p.scoped (p.body.lower p.toInterface p.depth))

/-- Recover source control constructs from executable nodes. Addresses, bounds, guards
and initialization are independently checked by rebuilding the candidate below. -/
def candidate : Tree → Except String Code
  | .skip => .ok .skip
  | .call (.assign n e) _ _ _ => .ok (.assign n e)
  | .call (.store n ks e) _ _ _ => .ok (.store n ks e)
  | .call (.invoke n es) _ _ _ => .ok (.invoke n es)
  | .call (.running false) _ _ _ => .ok .ret
  | .seq a (.ite .running _ _ b .skip) => return .seq (← candidate a) (← candidate b)
  | .ite (.condition e) _ _ a b => return .branch e (← candidate a) (← candidate b)
  | .bindIdx (.count e) _ _ (.whileFuel _ .running _ _ (.seq (.call (.index n) _ _ _) b) _) =>
    return .count n e (← candidate b)
  | .bindIdx (.range a z s) _ _ 
      (.whileFuel _ .running _ _ (.seq (.call (.rangeIndex n) _ _ _) b) _) =>
    return .range n a z s (← candidate b)
  | _ => .error "statement outside the supported Fortran control-flow subset"

/-- Remove declared allocation scopes before recovering source control constructs. -/
def unscoped : List Decl → Tree → Except String Tree
  | [], .allocAs _ _ (.seq (.call (.running true) _ _ _) t) => .ok t
  | d :: ds, .allocAs _ _ t => match d.value, t with
    | some _, .seq _ k => unscoped ds k
    | none, k => unscoped ds k
    | _, _ => .error s!"missing initializer for {d.name}"
  | _, _ => .error "routine needs storage for its declared locals and return flag"

deriving instance DecidableEq for Stmt

/-- Inspect the supplied body and accept it only when regenerating every node, operand
and scope gives the very same tree. Port metadata is compared by the exporter's caller. -/
def recover (i : Interface) (r : Routine Op Test) : Except String Code := do
  let c ← candidate (← unscoped i.locals r.body)
  if i.scoped (c.lower i i.depth) = r.body then return c
  else throw "routine operands, control guards, or layout differ from the Fortran lowering"

/-- Every successful decode reconstructs the supplied Ops tree, including its operands. -/
theorem lower_of_recover (i : Interface) (r : Routine Op Test) (c : Code)
    (h : recover i r = .ok c) : i.scoped (c.lower i i.depth) = r.body := by
  unfold recover at h
  cases h₁ : unscoped i.locals r.body with
  | error e => simp [h₁, Bind.bind, Except.bind] at h
  | ok t =>
    cases h₂ : candidate t with
    | error e => simp [h₁, h₂, Bind.bind, Except.bind] at h
    | ok x =>
      simp only [h₁, h₂, Bind.bind, Except.bind] at h
      split at h
      · cases h
        assumption
      · cases h

end NLAlib.Fortran
