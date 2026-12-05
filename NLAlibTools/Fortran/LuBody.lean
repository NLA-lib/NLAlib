/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dgetf2
public import NLAlibTools.Fortran.Execution
public import NLAlibTools.Fortran.LuMatrix

/-!
# The native DGETF2 iteration and its storage

The names in `Source` expose the individual operations of the generated iteration.
The subtree check looks inside the actual Ops routine, including its allocation
scopes and counted-loop setter.

## Main results

* `generated_round` locates the entire body of the outer DO in the generated routine.
* `Layout.image` represents a mathematical step in physical column-major memory.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops

namespace Source

/-- Case-normalized source variable. -/
abbrev v := Expr.var
/-- Source operator or function application. -/
abbrev ap := Expr.app
/-- Binary source addition. -/
abbrev add (x y : Expr) := ap "+" [x,y]
/-- Binary source subtraction. -/
abbrev sub (x y : Expr) := ap "-" [x,y]
/-- Two-dimensional reference into A. -/
abbrev a (r c : Expr) := ap "A" [r,c]
/-- Outer DO control variable. -/
abbrev j := v "J"
/-- Selected one-based row scratch. -/
abbrev p := v "JP"
/-- Integer one. -/
abbrev one := Expr.int 1
/-- Pivot diagonal expression. -/
abbrev jj := a j j
/-- Remaining row count. -/
abbrev mLeft := sub (v "M") j
/-- Remaining column count. -/
abbrev nLeft := sub (v "N") j
/-- The index immediately after the current pivot. -/
abbrev next := add j one
/-- Number of outer DO iterations. -/
abbrev active := ap "MIN" [v "M",v "N"]

/-- The single scalar assignment that reads IDAMAX's one-based result. -/
def select : Code := .assign "JP" (add (sub j one) (ap "IDAMAX" [add mLeft one, jj, one]))
/-- Assignment of a single pivot-log entry. -/
def save : Code := .store "IPIV" [j] p
/-- Test of the selected pivot before the swap. -/
def nonzero : Expr := ap ".NE." [a p j, v "ZERO"]
/-- Test for a nonidentity row interchange. -/
def moved : Expr := ap ".NE." [p,j]
/-- Source row swap with the physical leading dimension as both increments. -/
def exchange : Code := .invoke "DSWAP" [v "N", a j one, v "LDA", a p one, v "LDA"]
/-- Test for rows strictly below the pivot. -/
def below : Expr := ap ".LT." [j,v "M"]
/-- Choose reciprocal scaling for pivots at or above the machine threshold. -/
def safe : Expr := ap ".GE." [ap "ABS" [jj],v "SFMIN"]
/-- Reciprocal scaling with unit stride down the column. -/
def scale : Code := .invoke "DSCAL" [mLeft, ap "/" [v "ONE",jj], a next j, one]
/-- Number of direct divisions needed for the small-pivot branch. -/
def divisions : Expr := mLeft
/-- A scalar read/divide/write at the current inner-loop row. -/
def divide : Code := .store "A" [add j (v "I"),j] (ap "/" [a (add j (v "I")) j,jj])
/-- First zero-pivot status test. -/
def unreported : Expr := ap ".EQ." [v "INFO", .int 0]
/-- Record the zero pivot's one-based position. -/
def report : Code := .assign "INFO" j
/-- Test for a nonempty trailing submatrix. -/
def trailing : Expr := ap ".LT." [j,active]
/-- Strided BLAS rank-one update on the trailing submatrix. -/
def update : Code := .invoke "DGER" [mLeft,nLeft,ap "-" [v "ONE"],a next j,one,
  a j next,v "LDA",a next next,v "LDA"]
/-- Source body of one positive-pivot branch. -/
def prepare : Code := .seq (.branch moved exchange .skip)
  (.branch below (.branch safe scale (.count "I" divisions divide)) .skip)
/-- Complete source body between the outer DO's index setter and terminal CONTINUE. -/
def body : Code := .seq select (.seq save (.seq
  (.branch nonzero prepare (.branch unreported report .skip))
  (.branch trailing update .skip)))

end Source

/-- Locate a named generated DO, following structured scopes and control-flow nodes. -/
def round? (name : String) : Tree → Option Tree
  | .bindIdx _ _ _ (.whileFuel _ _ _ _ (.seq (.call (.index k) ds ins outs) b) _) =>
    if k = name then some (.seq (.call (.index k) ds ins outs) b) else round? name b
  | .seq x y | .ite _ _ _ x y => (round? name x).orElse fun _ => round? name y
  | .allocAs _ _ x | .bindIdx _ _ _ x => round? name x
  | _ => none

/-- Binder depth for source statements after the outer J setter. -/
abbrev bodyDepth := dgetf2.depth + 2

/-- Native assignment performed by a lowered counted loop. -/
def setIndex (k : String) (depth : Nat) : Tree :=
  .call (.index k) [.add (.var (depth + 1)) (.const 1)] [] [dgetf2.operand k]

/-- The exact, generated outer loop body including its J setter. -/
def roundTree : Tree := .seq (setIndex "J" dgetf2.depth)
  (Source.body.lower dgetf2.toInterface bodyDepth)

/-- The first-iteration theorem uses a subtree of the supplied Ops program, including
all operands, strides, guarded statements and both safe-minimum branches. -/
theorem generated_round : round? "J" dgetf2.routine.body = some roundTree := by rfl

/-- Active matrix and scratch cells modified by the first iteration. Read-only scalars and
caller storage outside these cells are preserved by the physical representation. -/
structure State (m n : Nat) where
  /-- Complete active rectangular input/output matrix. -/
  a : Panel m n
  /-- One-based status code. -/
  info : Int
  /-- One-based first entry of IPIV, which may initially be unset. -/
  ipiv : Option Int
  /-- Outer index scratch. -/
  j : Option Nat := none
  /-- Selected pivot scratch, represented by a zero-based bounded row. -/
  jp : Option (Fin (m + 1)) := none
  /-- Inner index scratch in Fortran's one-based convention. -/
  i : Option Nat := none

/-- Caller physical storage at loop entry. Argument buffers are separate; the leading
dimension and array offsets permit padding and offset submatrices. The constants,
dimensions, SFMIN, running flag and unaffected buffers are retained from the base memory. -/
structure Layout where
  /-- Allocated frame after local storage and constants have been initialized. -/
  base : Mem Value
  /-- Positive physical column stride in words. -/
  lda : Nat
  /-- Base offset of A. -/
  offA : Nat := 0
  /-- Base offset of IPIV. -/
  offPiv : Nat := 0
  /-- Argument offset for INFO. -/
  offInfo : Nat := 0

/-- Read or replace the active matrix cell at a physical word offset in the A buffer. -/
def Layout.matrixWord {m n : Nat} (l : Layout) (a : Panel m n) (off : Nat)
    (old : Option Value) : Option Value :=
  if l.offA ≤ off then
    let q := off - l.offA
    if h : q % l.lda < m + 1 ∧ q / l.lda < n + 1 then
      some (.real (a ⟨_, h.1⟩ ⟨_, h.2⟩)) else old
  else old

/-- Single physical word belonging to an active matrix, writable scalar, or untouched storage. -/
def Layout.word {m n : Nat} (l : Layout) (s : State m n) (b off : Nat)
    (old : Option Value) : Option Value :=
  match b with
  | 2 => l.matrixWord s.a off old
  | 4 => if off = l.offPiv then s.ipiv.map Value.int else old
  | 5 => if off = l.offInfo then some (.int s.info) else old
  | 9 => if off = 0 then s.i.map (fun k => .int k) else old
  | 10 => if off = 0 then s.j.map (fun k => .int k) else old
  | 11 => if off = 0 then s.jp.map (fun k => .int (k.val + 1)) else old
  | _ => old

/-- Fill the physical active rectangle, single first pivot, status and three scratch cells
of the state. Every unaddressed word, capacity, tape position and nonparticipating buffer
comes from `base`, including matrix row padding and the rest of IPIV. -/
def Layout.image {m n : Nat} (l : Layout) (s : State m n) : Mem Value :=
  { l.base with store := l.base.store.mapIdx fun b buf => buf.mapIdx (l.word s b) }

/-- Active matrix address in ordinary LAPACK column-major coordinates. -/
theorem Layout.matrixWord_entry {m n : Nat} (l : Layout) (a : Panel m n) (hm : m + 1 ≤ l.lda)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (old : Option Value) :
    l.matrixWord a (l.offA + (i.val + l.lda * j.val)) old = some (.real (a i j)) := by
  have hlt : i.val < l.lda := lt_of_lt_of_le i.isLt hm
  have hpos : 0 < l.lda := by omega
  simp [matrixWord, Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.mod_eq_of_lt hlt,
    Nat.div_eq_of_lt hlt, hpos]

end NLAlib.Fortran.Lu
