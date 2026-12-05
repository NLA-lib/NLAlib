/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dgetrs
public import NLAlibTools.Fortran.LuRoundedFrame

/-!
# The physical caller and individual triangular passes of DGETRS

## Main results

* `Call.memory` orders the caller buffers as in the pinned Fortran ABI.
* `result` gives the three source calls in the order selected by TRANS.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops

/-- Separate argument buffers, arbitrary matrix and pivot offsets, and caller tape position. -/
structure Call (n r : Nat) where
  /-- ASCII transpose flag. -/
  trans : Char
  /-- Factor stride. -/
  lda : Nat
  /-- Right-hand-side stride. -/
  ldb : Nat
  /-- First factor offset. -/
  offA : Nat
  /-- First pivot offset. -/
  offP : Nat
  /-- First right-hand-side offset. -/
  offB : Nat
  /-- Physical packed factors. -/
  aStore : Buf Value
  /-- Physical pivot vector. -/
  pStore : Buf Value
  /-- Physical right-hand sides with caller padding. -/
  bStore : Buf Value
  /-- Tape position at entry. -/
  pos : Nat
  /-- Valid factor stride. -/
  hlda : max 1 n ≤ lda
  /-- Valid right-hand-side stride. -/
  hldb : max 1 n ≤ ldb
  /-- All right-hand-side entries fit. -/
  hb : ∀ i : Fin n, ∀ j : Fin r, offB + (j.val * ldb + i.val) < bStore.length

variable {n r : Nat}

/-- Canonical storage of the active right-hand sides with the caller's original padding. -/
def Call.rhs (x : Call n r) (b : Rect n r) : Buf Value :=
  List.ofFn fun off : Fin x.bStore.length =>
    let q := off.val - x.offB
    if h : x.offB ≤ off.val ∧ q % x.ldb < n ∧ q / x.ldb < r then
      some (.real (b ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else x.bStore[off.val]

/-- The actual nine DGETRS dummy argument buffers. -/
def Call.memory (x : Call n r) (b : Buf Value) (info : Option Value) : Mem Value :=
  ⟨[[some (.chr (String.singleton x.trans))], [some (.int n)], [some (.int r)],
    x.aStore, [some (.int x.lda)], x.pStore, b, [some (.int x.ldb)], [info]], x.pos⟩

/-- The generated routine's ABI frame, with all three array base offsets. -/
def Call.env (x : Call n r) : Env :=
  Env.frame [x.aStore.length - x.offA, x.pStore.length - x.offP, x.bStore.length - x.offB]
    [(0,0),(1,0),(2,0),(3,x.offA),(4,0),(5,x.offP),(6,x.offB),(7,0),(8,0)]

/-- ASCII comparison selected by the source's LSAME. -/
def Call.normal (x : Call n r) : Bool := x.trans.toUpper == 'N'

/-- The three valid ASCII flags for real-valued systems. -/
def Call.ValidFlag (x : Call n r) : Prop :=
  x.trans.toUpper = 'N' ∨ x.trans.toUpper = 'T' ∨ x.trans.toUpper = 'C'

/-- The four left-sided DTRSM specializations in the source. -/
inductive TriKind where
  /-- Unit lower triangular solve. -/
  | lower
  /-- Non-unit upper triangular solve. -/
  | upper
  /-- Transposed non-unit upper triangular solve. -/
  | upperTrans
  /-- Transposed unit lower triangular solve. -/
  | lowerTrans
  deriving DecidableEq

/-- Verbatim actual expressions at one of the four DTRSM call sites. -/
def TriKind.actuals (k : TriKind) : List Expr :=
  let (uplo, transFlag, diag) := match k with
    | .lower => ("Lower","No transpose","Unit")
    | .upper => ("Upper","No transpose","Non-unit")
    | .upperTrans => ("Upper","Transpose","Non-unit")
    | .lowerTrans => ("Lower","Transpose","Unit")
  [.chr "Left", .chr uplo, .chr transFlag, .chr diag, .var "N", .var "NRHS", .var "ONE",
    .var "A", .var "LDA", .var "B", .var "LDB"]

/-- Verbatim helper call site, including the signed increment. True selects forward order. -/
def swapArgs (forward : Bool) : List Expr :=
  [.var "NRHS", .var "B", .var "LDB", .int 1, .var "N", .var "IPIV",
    .int (if forward then 1 else -1)]

/-- The actual DGETRS locals ONE, NOTRAN and the return flag. -/
def Call.scope (x : Call n r) (b : Buf Value) (info : Option Value)
    (normal : Option Bool) (live : Bool) : Mem Value :=
  ⟨(x.memory b info).store ++ [[some (.real 1)], [normal.map Value.logical],
    [some (.logical live)]],
    x.pos⟩

/-- Source-level initialized scope between actual external calls. -/
abbrev Call.ready (x : Call n r) (b : Rect n r) :=
  x.scope (x.rhs b) (some (.int 0)) (some x.normal) true

/-- Ordered operands for DTRSM includes both matrix descriptors and the constant ONE. -/
def Call.triInputs (x : Call n r) : List Address :=
  [(1,0),(2,0),(9,0),(3,x.offA),(4,0),(6,x.offB),(7,0)]

/-- Ordered operands for the pivot helper. -/
def Call.swapInputs (x : Call n r) : List Address :=
  [(2,0),(6,x.offB),(7,0),(1,0),(5,x.offP)]

/-- A physical memory-action specification for each single primitive invocation. -/
structure Calls (x : Call n r) (ext : Externals) (tri : TriKind → Rect n r → Rect n r)
    (swaps : Bool → Rect n r → Rect n r) : Prop where
  /-- Exact call-site addresses, preserved factors and padding, and the output of one solve. -/
  triangle : ∀ k b, ext "DTRSM" k.actuals x.triInputs [(6,x.offB)] (x.ready b) =
    some (x.ready (tri k b))
  /-- Exact helper call in either signed direction. -/
  swap : n ≠ 0 → r ≠ 0 → ∀ fw b, ext "DLASWP" (swapArgs fw) x.swapInputs [(6,x.offB)] (x.ready b) =
    some (x.ready (swaps fw b))

/-- Ordered solve outputs for positive dimensions, and the source's two quick-return cases. -/
def result (normal : Bool) (tri : TriKind → Rect n r → Rect n r)
    (swaps : Bool → Rect n r → Rect n r) (b : Rect n r) : Rect n r :=
  if n = 0 ∨ r = 0 then b else
  if normal then tri .upper (tri .lower (swaps true b)) else
    swaps false (tri .lowerTrans (tri .upperTrans b))

end NLAlib.Fortran.Lu.Solve
