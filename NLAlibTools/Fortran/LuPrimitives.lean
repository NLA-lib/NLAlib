/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuBody

/-!
# Operation contracts for a DGETF2 first iteration

Each assumption specifies a single primitive operation, test, or index lookup at
the operands in the generated native tree. In particular the DSWAP, DSCAL and DGER
effects are the usual exact operations on their respective physical views. The
source branch decisions and the number and order of these operations are proved
from the tree in the iteration theorem.

## Main results

* `Input.layout` supplies the physical caller frame for an arbitrary rectangle.
* `ExactPrimitives` specifies the scalar, array and BLAS interface of the proof.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops

/-- Physical input profile for the first outer DO iteration. The positive dimensions
are `m+1` and `n+1`. Machine parameters have already been queried at loop entry. -/
structure Input (m n : Nat) where
  /-- Physical column stride in scalar words. -/
  lda : Nat
  /-- First matrix offset in its separate backing buffer. -/
  offA : Nat
  /-- First pivot offset in its separate backing buffer. -/
  offPiv : Nat
  /-- Caller contents, including padding and any unused storage before and after the view. -/
  aSpace : Buf Value
  /-- Caller pivot buffer, including any uninitialized words. -/
  pivSpace : Buf Value
  /-- Positive value supplied by DLAMCH('S') before the first iteration. -/
  sfmin : ℚ
  /-- Exact machine threshold law. -/
  sfmin_pos : 0 < sfmin
  /-- Every active matrix row fits its column stride. -/
  stride_ok : m + 1 ≤ lda
  /-- Every address of the rectangular matrix is within the backing buffer. -/
  a_fits : offA + n * lda + (m + 1) ≤ aSpace.length
  /-- The full pivot log supplied by the caller fits the backing buffer. -/
  piv_fits : offPiv + (min m n + 1) ≤ pivSpace.length
  /-- The dimensions and inner-loop final control value fit signed default integers. -/
  sizes_fit : max lda (n + 1) ≤ maxInteger
  /-- Tape position on entry. -/
  pos : Nat := 0

variable {m n : Nat}

/-- Storage as allocated by the generated ABI before executing the first outer iteration.
The image then supplies active A, the first pivot-log entry and the mutable scratch. -/
def Input.layout (x : Input m n) : Layout :=
  let scalar (v : Value) : Buf Value := [some v]
  { lda := x.lda, offA := x.offA, offPiv := x.offPiv,
    base := ⟨[scalar (.int (m + 1)), scalar (.int (n + 1)), x.aSpace,
      scalar (.int x.lda), x.pivSpace, [none], scalar (.real 1), scalar (.real 0),
      scalar (.real x.sfmin), [none], [none], [none], scalar (.logical true)], x.pos⟩ }

/-- The ABI frame after binding the outer loop count and its first zero-based index. -/
def Input.env (x : Input m n) : Env := ⟨[x.aSpace.length - x.offA,
  x.pivSpace.length - x.offPiv, 0, 0, x.offA, 0, x.offPiv, 0, min (m + 1) (n + 1), 0],
  List.range 13⟩

/-- The physical memory image following the J=1 setter, before each body statement. -/
def Input.active (x : Input m n) (s : State m n) : Mem Value :=
  x.layout.image {s with j := some 1}

/-- Execution of an individual source statement in its lowered, operand-bound Ops form. -/
def Runs (I : Interp Op Test Value) (τ : Tape Value) (x : Input m n) (c : Code)
    (s t : State m n) : Prop :=
  eval I τ (c.lower dgetf2.toInterface bodyDepth) x.env (x.active s) = some (x.active t)

/-- Value of a primitive source test on the specified physical image. -/
def Reads (I : Interp Op Test Value) (x : Input m n) (e : Expr) (s : State m n)
    (b : Bool) : Prop :=
  I.testAt (.condition e) [] (dgetf2.inputs [e]) x.env (x.active s) = some b

/-- First-iteration obligations for the primitive backend. Each call field corresponds
to exactly one native call. Integer/rational assignments and scalar guards are explicit.
The selector must return the earliest maximum, the BLAS clauses bind only their own
effects, and the small-pivot branch has only a one-entry division contract. -/
structure ExactPrimitives (I : Interp Op Test Value) (τ : Tape Value) (x : Input m n) : Prop where
  /-- Write J=1 from the first iteration's index binder. -/
  enter (s : State m n) : eval I τ (setIndex "J" dgetf2.depth) x.env (x.layout.image s) =
    some (x.active s)
  /-- The outer return-flag guard succeeds at each sequence boundary. -/
  live (s : State m n) : I.testAt .running [] [dgetf2.flag] x.env (x.active s) = some true
  /-- Evaluate J−1+IDAMAX(M−J+1,A(J,J),1), writing its result to JP. -/
  select (s : State m n) : ∃ p, FirstMaximum s.a p ∧
    Runs I τ x Source.select s {s with jp := some p}
  /-- Write just IPIV(1), preserving every other pivot entry. -/
  save (s : State m n) (p : Fin (m + 1)) (hp : s.jp = some p) :
    Runs I τ x Source.save s {s with ipiv := some (p.val + 1)}
  /-- Compare the selected first-column value to zero. -/
  nonzero (s : State m n) (p : Fin (m + 1)) (hp : s.jp = some p) :
    Reads I x Source.nonzero s (decide (s.a p 0 ≠ 0))
  /-- Compare selected row and current row. -/
  moved (s : State m n) (p : Fin (m + 1)) (hp : s.jp = some p) :
    Reads I x Source.moved s (decide (p ≠ 0))
  /-- Exchange both active rows across N columns with increments LDA. -/
  exchange (s : State m n) (p : Fin (m + 1)) (hp : s.jp = some p) (hne : p ≠ 0) :
    Runs I τ x Source.exchange s {s with a := swap s.a p}
  /-- Check whether the multiplier column is nonempty. -/
  below (s : State m n) : Reads I x Source.below s (decide (0 < m))
  /-- Compare the magnitude of the post-swap pivot with SFMIN. -/
  safe (s : State m n) : Reads I x Source.safe s (decide (x.sfmin ≤ |s.a 0 0|))
  /-- DSCAL by the reciprocal, restricted to a nonzero pivot on the reciprocal-safe path. -/
  scale (s : State m n) (hb : 0 < m) (hs : x.sfmin ≤ |s.a 0 0|) :
    Runs I τ x Source.scale s {s with a := scal s.a (1 / s.a 0 0)}
  /-- Compare INFO to zero. -/
  unreported (s : State m n) : Reads I x Source.unreported s (decide (s.info = 0))
  /-- Set INFO to the one-based value of J. -/
  report (s : State m n) : Runs I τ x Source.report s {s with info := 1}
  /-- Check whether both trailing dimensions are positive. -/
  trailing (s : State m n) : Reads I x Source.trailing s (decide (0 < m ∧ 0 < n))
  /-- DGER on its in-place trailing rectangle with coefficient −1. -/
  update (s : State m n) (ht : 0 < m ∧ 0 < n) :
    Runs I τ x Source.update s {s with a := ger s.a (-1)}
  /-- Evaluate M−J once on entry to the inner loop. -/
  count : ∃ args, Operand.evalList x.env (dgetf2.inputs [Source.divisions]) = some args ∧
    ∀ s, I.index (.count Source.divisions) args (x.active s) = some m
  /-- Inner loop test, including the final continuation guard. -/
  innerLive (s : State m n) (t : Nat) (ht : t ≤ m) :
    I.testAt .running [] [dgetf2.flag] ((x.env.pushIdx m).pushIdx t) (x.active s) = some true
  /-- Assign the one-based I, including its representable final value after the loop. -/
  index (s : State m n) (t : Nat) (ht : t ≤ m) :
    eval I τ (setIndex "I" bodyDepth) ((x.env.pushIdx m).pushIdx t)
      (x.active s) = some (x.active {s with i := some (t + 1)})
  /-- The scalar assignment divides just the indicated entry by the current pivot. -/
  divide (s : State m n) (t : Nat) (ht : t < m) (hi : s.i = some (t + 1)) (hn : s.a 0 0 ≠ 0) :
    eval I τ (Source.divide.lower dgetf2.toInterface (bodyDepth + 2))
      ((x.env.pushIdx m).pushIdx t) (x.active s) =
        some (x.active {s with a := divideRow s.a (t + 1)})

end NLAlib.Fortran.Lu
