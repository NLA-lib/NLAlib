/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapGeometry

/-!
# DLASWP strip control

Both the full thirty-two-column loop and the trailing strip contain the same
pivot traversal and three scalar assignments, with different column limits.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps

namespace Source

/-- The three source moves that exchange two words using a temporary. -/
def cells : Code :=
  .seq (.assign "TEMP" (.app "A" [.var "I", .var "K"]))
    (.seq (.store "A" [.var "I", .var "K"] (.app "A" [.var "IP", .var "K"]))
      (.store "A" [.var "IP", .var "K"] (.var "TEMP")))

/-- One candidate row with the selected lower and upper column bounds. -/
def candidate (a z : Expr) : Code :=
  .seq (.assign "IP" (.app "IPIV" [.var "IX"]))
    (.seq (.branch (.app ".NE." [.var "IP", .var "I"]) (.range "K" a z (.int 1) cells) .skip)
      (.assign "IX" (.app "+" [.var "IX", .var "INCX"])))

/-- Reset the pivot-vector cursor and visit the candidate rows for one strip. -/
def strip (a z : Expr) : Code :=
  .seq (.assign "IX" (.var "IX0"))
    (.range "I" (.var "I1") (.var "I2") (.var "INC") (candidate a z))

end Source

variable {m n : Nat}

/-- First signed candidate row. -/
def Call.firstRow (x : Call m n) : Int := if x.rev then x.lo + x.len else x.lo + 1

/-- Last signed candidate row. -/
def Call.lastRow (x : Call m n) : Int := if x.rev then x.lo + 1 else x.lo + x.len

/-- Step between successive rows (independent of the pivot-vector stride). -/
def Call.direction (x : Call m n) : Int := if x.rev then -1 else 1

/-- One-based starting pivot-vector subscript. -/
def Call.firstIx (x : Call m n) : Int :=
  if x.rev then (x.lo : Int) + 1 + (x.len-1 : Nat)*x.stride else x.lo + 1

/-- The five scratch values that configure every independent pivot pass. -/
structure Ready (x : Call m n) (s : State m n) : Prop where
  /-- First actual row. -/
  first : s.reg 1 = some (.int x.firstRow)
  /-- Last actual row. -/
  last : s.reg 2 = some (.int x.lastRow)
  /-- Signed row increment. -/
  dir : s.reg 3 = some (.int x.direction)
  /-- First one-based pivot array subscript. -/
  ix0 : s.reg 6 = some (.int x.firstIx)
  /-- Return flag. -/
  live : s.reg 11 = some (.logical true)

/-- The row loop leaves its configuration and current strip's J and N32 unchanged. -/
structure Keeps (s t : State m n) : Prop where
  /-- I1. -/
  i1 : t.reg 1 = s.reg 1
  /-- I2. -/
  i2 : t.reg 2 = s.reg 2
  /-- INC. -/
  inc : t.reg 3 = s.reg 3
  /-- IX0. -/
  ix0 : t.reg 6 = s.reg 6
  /-- J. -/
  j : t.reg 7 = s.reg 7
  /-- N32. -/
  n32 : t.reg 9 = s.reg 9
  /-- Return flag. -/
  live : t.reg 11 = s.reg 11

end NLAlib.Fortran.RowSwaps
