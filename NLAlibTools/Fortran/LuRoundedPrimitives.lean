/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedFrame

/-!
# Single-operation interface for every DGETF2 iteration

Each field describes the result of one scalar assignment, test, count, index setter,
or BLAS primitive at its generated operands. The iteration proof determines which
operations run, in which order, and on which incoming matrix.

## Main results

* `Scalars` and `Blas` express separate scalar and numerical-library obligations.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.RoundedRun

open Ops

variable {m n : Nat}

/-- A policy selecting a zero-based absolute row for a strided active column search. -/
abbrev Selector (m n : Nat) := Rect m n → Fin (min m n) → Fin m

/-- The actual interpreted result of the count associated with an expression. -/
def Count (I : Interp Op Test Value) (e : Expr) (ρ : Env) (μ : Mem Value) (n : Nat) : Prop :=
  ∃ args, Operand.evalList ρ (dgetf2.inputs [e]) = some args ∧ I.index (.count e) args μ = some n

/-- The running flag read at a statement or loop boundary. -/
def Live (I : Interp Op Test Value) (ρ : Env) (μ : Mem Value) : Prop :=
  I.testAt .running [] [dgetf2.flag] ρ μ = some true

/-- A single native statement in the outer body. -/
def Runs (I : Interp Op Test Value) (τ : Tape Value) (x : Call m n) (k : Fin (min m n))
    (c : Code) (s t : Frame m n) : Prop :=
  eval I τ (c.lower dgetf2.toInterface bodyDepth) (x.outer k.val) (x.mem s) = some (x.mem t)

/-- An elementary test at the caller addresses in an outer round. -/
def Reads (I : Interp Op Test Value) (x : Call m n) (k : Fin (min m n)) (e : Expr)
    (s : Frame m n) (b : Bool) : Prop :=
  I.testAt (.condition e) [] (dgetf2.inputs [e]) (x.outer k.val) (x.mem s) = some b

/-- Scalar, array and index effects at physical addresses. A complete loop or round
never appears as a hypothesis. Terms `k` and `p` are zero-based mathematical indices. -/
structure Scalars (I : Interp Op Test Value) (τ : Tape Value) (x : Call m n)
    (op : RoundedOps) (pick : Selector m n) : Prop where
  /-- Save the one-based outer index, including on normal loop exit. -/
  outerIndex (j : Nat) (hj : j ≤ min m n) (s : Frame m n) :
    eval I τ (setIndex "J" dgetf2.depth) (x.outer j) (x.mem s) =
      some (x.mem {s with j := some (j + 1)})
  /-- Test the running flag in each outer round. -/
  outerLive (j : Nat) (s : Frame m n) : Live I (x.outer j) (x.mem s)
  /-- Test the running flag in each inner round. -/
  innerLive (k : Fin (min m n)) (j : Nat) (s : Frame m n) : Live I (x.inner k.val j) (x.mem s)
  /-- The count is taken just once on entry, before the first J setter. -/
  outerCount (s : Frame m n) : Count I Source.active x.envScope (x.mem s) (min m n)
  /-- Inner count is the checked subtraction of the current J from M. -/
  innerCount (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Count I Source.divisions (x.outer k.val) (x.mem s) (rowsBelow m k.val)
  /-- Save the one-based inner index, including the representable post-loop control value. -/
  innerIndex (k : Fin (min m n)) (t : Nat) (ht : t ≤ rowsBelow m k.val) (s : Frame m n) :
    eval I τ (setIndex "I" bodyDepth) (x.inner k.val t) (x.mem s) =
      some (x.mem {s with i := some (t + 1)})
  /-- The scalar assignment computes the absolute row from the relative IDAMAX index. -/
  select (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Runs I τ x k Source.select s {s with jp := some (pick s.a k)}
  /-- Store exactly the indicated pivot word. -/
  save (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Runs I τ x k Source.save s (recordPivot s k p)
  /-- Read the selected matrix cell and compare to zero. -/
  nonzero (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Reads I x k Source.nonzero s (decide (s.a p (stageCol k) ≠ 0))
  /-- Compare JP and J. -/
  moved (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) :
    Reads I x k Source.moved s (decide (p ≠ stageRow k))
  /-- Check whether the subdiagonal section is nonempty. -/
  below (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Reads I x k Source.below s (decide (k.val + 1 < m))
  /-- Compare to the machine safe minimum on the swapped matrix. -/
  safe (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Reads I x k Source.safe s (decide (x.sf ≤ |s.a (stageRow k) (stageCol k)|))
  /-- The zero-pivot guard only records the first failure. -/
  unreported (k : Fin (min m n)) (s : Frame m n) :
    Reads I x k Source.unreported s (decide (s.info = 0))
  /-- A first zero pivot writes the current one-based J. -/
  report (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Runs I τ x k Source.report s {s with info := k.val + 1}
  /-- The DGER call occurs only if its target has strictly positive height and width. -/
  trailing (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1)) :
    Reads I x k Source.trailing s (decide (k.val + 1 < min m n))
  /-- Divide a single physical matrix entry by the stored diagonal, using rounded division. -/
  divide (k : Fin (min m n)) (t : Nat) (ht : t < rowsBelow m k.val) (s : Frame m n)
    (hj : s.j = some (k.val + 1)) (hi : s.i = some (t + 1))
    (hn : s.a (stageRow k) (stageCol k) ≠ 0) :
    eval I τ (Source.divide.lower dgetf2.toInterface (bodyDepth + 2))
      (x.inner k.val t) (x.mem s) = some (x.mem {s with a := divideEntry op s.a k t})

/-- Mutating BLAS effects for rounded LU. The input is the full physical memory with
actual offsets; the result specifies all frame cells as well as the updated view. -/
structure Blas (I : Interp Op Test Value) (τ : Tape Value) (x : Call m n)
    (op : RoundedOps) : Prop where
  /-- Exchange all columns including stored factors from preceding rounds. -/
  exchange (k : Fin (min m n)) (s : Frame m n) (p : Fin m)
    (hj : s.j = some (k.val + 1)) (hp : s.jp = some p) (hne : p ≠ stageRow k) :
    Runs I τ x k Source.exchange s {s with a := swapRows s.a k p}
  /-- Multiply each entry by the same already rounded reciprocal. -/
  scale (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1))
    (hb : k.val + 1 < m) (hs : x.sf ≤ |s.a (stageRow k) (stageCol k)|) :
    Runs I τ x k Source.scale s {s with a := roundedColumn op x.sf s.a k}
  /-- One independent scalar update per element of the trailing rectangle. -/
  update (k : Fin (min m n)) (s : Frame m n) (hj : s.j = some (k.val + 1))
    (ht : k.val + 1 < min m n) :
    Runs I τ x k Source.update s {s with a := roundedGer op s.a k}

end NLAlib.Fortran.Lu.RoundedRun
