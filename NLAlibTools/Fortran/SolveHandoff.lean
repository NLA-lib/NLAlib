/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedCertificate
public import NLAlibTools.Fortran.SolveCall
public import NLAlibTools.Fortran.SolvePivotOrder
public import NLAlibTools.Fortran.SwapFrame

/-!
# Passing returned DGETF2 buffers directly to DGETRS

The square-kernel caller's store supplies both factors and pivot log for the solve. The
solve caller supplies only a right-hand-side buffer, its layout, and control arguments.

## Main results

* `RightHandSides.attach` binds the returned physical buffers at the same offsets.
* `Call.rhs_of_holds` recovers the unchanged original RHS buffer before the solve.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops LuRuntime RoundedRun

variable {n r : Nat}

/-- Inputs and individual primitive implementations used for the generated DGETF2 call. -/
structure Factorization (n : Nat) where
  /-- Physical layout of the caller. -/
  layout : RoundedRun.Call n n
  /-- Decoded original matrix. -/
  input : Rect n n
  /-- Old contents of the INFO output. -/
  previous : Option Value
  /-- Rounded scalar operations. -/
  arithmetic : RoundedOps
  /-- Raw DLAMCH/IDAMAX bindings. -/
  functions : FunctionBindings
  /-- Raw BLAS subroutine bindings. -/
  blas : Externals
  /-- Pivot-selection rule used to describe the raw IDAMAX binding. -/
  pick : Selector n n

/-- Native LU initial state. -/
abbrev Factorization.start (f : Factorization n) := f.layout.initial f.input

/-- Final physical-buffer image computed from the reference rounded recurrence. -/
abbrev Factorization.finish (f : Factorization n) :=
  finished f.arithmetic f.layout f.pick f.start

/-- Each absolute pivot, including the last, in square indexing. -/
abbrev Factorization.pivot (f : Factorization n) :=
  squarePivot (selected f.arithmetic f.layout f.pick f.start)

/-- Original row at each returned packed row. -/
abbrev Factorization.order (f : Factorization n) :=
  pivotOrder (selected f.arithmetic f.layout f.pick f.start) (min n n)

/-- Componentwise certified factorization allowance on these data. -/
abbrev Factorization.allowance (f : Factorization n) (u : ℚ) : Rect n n :=
  errorSum f.arithmetic u f.layout.sf (fun t => (states f.arithmetic f.layout f.pick f.start t).a)
    (selected f.arithmetic f.layout f.pick f.start) (min n n)

/-- Physical memory output of the computed LU recurrence. -/
abbrev Factorization.buffers (f : Factorization n) :=
  f.layout.caller f.finish (some (.int f.finish.info))

/-- Sufficient primitive, representation and local range hypotheses of the existing full
LU theorem. Status is treated separately when the caller elects to solve. -/
structure Factorization.Valid (f : Factorization n) (u : ℚ) : Prop where
  /-- The array's active rectangle contains the given input. -/
  holds : f.layout.Holds f.input
  /-- Unit roundoff is nonnegative. -/
  nonneg : 0 ≤ u
  /-- Earliest largest absolute entry in the remaining pivot column. -/
  maximum : ∀ b k, StagePivot b k (f.pick b k)
  /-- Physical pivot query obeys that rule. -/
  query : PivotQuery f.layout f.functions f.pick
  /-- Safe minimum returned by the environment. -/
  machine : f.functions.machine "S" = some f.layout.sf
  /-- Individual external BLAS actions at the source's actual operands. -/
  external : ExternalBlas f.blas f.layout f.arithmetic
  /-- Standard-model bounds on arithmetic of the executed factorization. -/
  range : InRange f.arithmetic u f.layout f.pick f.start

/-- Separate caller inputs and layout for the right-hand sides and the solve controls. -/
structure RightHandSides (n r : Nat) where
  /-- LAPACK TRANS flag, case insensitive. -/
  trans : Char
  /-- Leading dimension of the RHS buffer. -/
  ldb : Nat
  /-- RHS base offset. -/
  offB : Nat
  /-- Caller storage, including unmodified padding. -/
  bStore : Buf Value
  /-- The leading dimension is valid. -/
  hldb : max 1 n ≤ ldb
  /-- All matrix entries fit at their physical addresses. -/
  hb : ∀ i : Fin n, ∀ j : Fin r, offB + (j.val * ldb + i.val) < bStore.length

/-- Construct the DGETRS argument frame using the two buffers from the actual completed
DGETF2 store. The LAPACK view offsets and stride are retained. -/
def RightHandSides.attachLayout (s : RightHandSides n r) (x : RoundedRun.Call n n)
    (μ : Mem Value) :
    Call n r where
  trans := s.trans
  lda := x.lda
  ldb := s.ldb
  offA := x.offA
  offP := x.offP
  offB := s.offB
  aStore := μ.store[2]?.getD []
  pStore := μ.store[4]?.getD []
  bStore := s.bStore
  pos := μ.pos
  hlda := x.hld
  hldb := s.hldb
  hb := s.hb

/-- Bind a factorization's layout and returned physical memory as the solve operands. -/
abbrev RightHandSides.attach (s : RightHandSides n r) (f : Factorization n) (μ : Mem Value) :
    Call n r := s.attachLayout f.layout μ

/-- Logical RHS values already reside in the caller buffer at their physical addresses. -/
def RightHandSides.Holds (s : RightHandSides n r) (B : Rect n r) : Prop :=
  ∀ i j, s.bStore[s.offB + (j.val * s.ldb + i.val)]'(s.hb i j) = some (.real (B i j))

/-- Encoding the caller's already initialized right-hand sides preserves the original array. -/
theorem Call.rhs_of_holds {s : RightHandSides n r} {B : Rect n r} (h : s.Holds B)
    (f : Factorization n) (μ : Mem Value) : (s.attach f μ).rhs B = s.bStore := by
  let v : RowSwaps.View n r := ⟨s.ldb, s.offB, s.bStore, s.hldb, s.hb⟩
  exact v.image_of_holds B h

end NLAlib.Fortran.Lu.Solve
