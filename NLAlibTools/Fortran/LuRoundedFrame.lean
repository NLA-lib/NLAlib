/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuControl
public import NLAlibTools.Fortran.LuRoundedMatrix

/-!
# Physical ABI for rounded rectangular DGETF2

The arrays live in separate caller buffers with arbitrary leading dimension, base
offsets, and padding. Locals are allocated in the order in the imported procedure.

## Main results

* `Call.caller` and `Call.scope` encode the six arguments and the temporary frame.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

/-- Layout of a valid call. The loop exit index and the intermediate signed-index
expressions fit Fortran's selected default integer kind. -/
structure Call (m n : Nat) where
  /-- Column stride in words. -/
  lda : Nat
  /-- First stored matrix word. -/
  offA : Nat
  /-- First stored pivot. -/
  offP : Nat
  /-- Caller matrix buffer, supplying the padding words of the physical image. -/
  aStore : Buf Value
  /-- Caller pivot buffer, supplying the padding and initial pivot-log words. -/
  pStore : Buf Value
  /-- Positive environment value returned by DLAMCH('S'). -/
  sf : ℚ
  /-- Cursor of the caller's random tape. -/
  pos : Nat := 0
  /-- Nonoverlapping columns and valid minimum leading dimension. -/
  hld : max 1 m ≤ lda
  /-- The declared matrix view fits the physical array. -/
  ha : ∀ i : Fin m, ∀ j : Fin n, offA + (j.val * lda + i.val) < aStore.length
  /-- The full pivot log fits the physical integer buffer. -/
  hp : offP + min m n ≤ pStore.length
  /-- Default integers include the array stride, dimensions and loop exit values. -/
  hint : max (max m n + 1) lda ≤ maxInteger
  /-- Positive safe minimum. -/
  hsf : 0 < sf

/-- Active matrix, progressively written pivot log, INFO and three local loop variables. -/
structure Frame (m n : Nat) where
  /-- Packed active matrix. -/
  a : Rect m n
  /-- One cell per pivot, initially arbitrary. -/
  piv : Fin (min m n) → Option Value
  /-- First reported zero pivot, zero at entry. -/
  info : Nat := 0
  /-- Source loop counter I. -/
  i : Option Nat := none
  /-- Source loop counter J. -/
  j : Option Nat := none
  /-- Zero-based version of local JP when initialized. -/
  jp : Option (Fin m) := none

variable {m n : Nat}

/-- Encode the active column-major view, retaining every word outside it. -/
def Call.matrix (x : Call m n) (a : Rect m n) : Buf Value :=
  List.ofFn fun off : Fin x.aStore.length =>
    let q := off.val - x.offA
    if h : x.offA ≤ off.val ∧ q % x.lda < m ∧ q / x.lda < n then
      some (.real (a ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else x.aStore[off.val]

/-- Encode the signed pivot vector at its caller offset. -/
def Call.pivots (x : Call m n) (p : Fin (min m n) → Option Value) : Buf Value :=
  List.ofFn fun off : Fin x.pStore.length =>
    if h : x.offP ≤ off.val ∧ off.val - x.offP < min m n then
      p ⟨_,h.2⟩ else x.pStore[off.val]

/-- Physical callers' six arguments before and after the local scopes. -/
def Call.caller (x : Call m n) (s : Frame m n) (info : Option Value) : Mem Value :=
  ⟨[[some (.int m)], [some (.int n)], x.matrix s.a, [some (.int x.lda)], x.pivots s.piv,
    [info]], x.pos⟩

/-- Caller frame with base offsets and the lengths from the view starts. -/
def Call.env (x : Call m n) : Env :=
  Env.frame [x.aStore.length - x.offA, x.pStore.length - x.offP]
    [(0,0),(1,0),(2,x.offA),(3,0),(4,x.offP),(5,0)]

/-- The allocation scope just after all parameters and the private return flag are initialized.
SFMIN can still be uninitialized until the query executes. -/
def Call.scope (x : Call m n) (s : Frame m n) (info sf : Option Value) (live : Bool) :
    Mem Value :=
  let locals : List (Buf Value) := [[some (.real 1)], [some (.real 0)], [sf],
    [s.i.map fun k => Value.int k], [s.j.map fun k => Value.int k],
    [s.jp.map fun k => Value.int (k.val + 1)], [some (.logical live)]]
  ⟨(x.caller s info).store ++ locals, x.pos⟩

/-- Full scope environment, at procedure entry to source statements. -/
def Call.envScope (x : Call m n) : Env :=
  ⟨x.env.idx, List.range 13⟩

/-- Memory at source loop entry and between statements inside its body. -/
def Call.mem (x : Call m n) (s : Frame m n) : Mem Value :=
  x.scope s (some (.int s.info)) (some (.real x.sf)) true

/-- Native source environment for a particular outer-loop round, including its exit round. -/
def Call.outer (x : Call m n) (k : Nat) : Env := Control.loopEnv x.envScope (min m n) k

/-- Number of strict subdiagonal entries in the active column. -/
abbrev rowsBelow (m k : Nat) := m - 1 - k

/-- Native environment for the scalar division loop nested in the outer DO. -/
def Call.inner (x : Call m n) (k t : Nat) : Env :=
  Control.loopEnv (x.outer k) (rowsBelow m k) t

/-- Store the source's one-based pivot in a single caller log cell. -/
def recordPivot (s : Frame m n) (k : Fin (min m n)) (p : Fin m) : Frame m n :=
  {s with piv := Function.update s.piv k (some (.int (p.val + 1)))}

end NLAlib.Fortran.Lu.RoundedRun
