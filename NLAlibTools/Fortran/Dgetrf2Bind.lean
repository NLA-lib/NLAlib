/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dgetrf2Fragment
public import NLAlibTools.Blas.TrsmCertificate
public import NLAlibTools.Blas.GemmExecution
public import NLAlib.Ops.Logic.MatrixViewUpdate

/-!
# Binding the two recursive DGETRF2 panel calls

Integer actuals and one-based array references are evaluated against the caller's original
matrix. Both reference BLAS calls receive subviews of this single allocation. Scalar matrix
packing and subtraction implement the DGEMM flags and scalars present at this call site.

## Main results

* `run_eq` evaluates the imported split and two calls into their physical kernels.
-/

@[expose] public section

namespace NLAlib.Fortran.Dgetrf2Panel

open Ops
open NLAlib.Blas

/-- Scalar words seen by both BLAS implementations. -/
def codec : Trsm.Codec ℚ ℚ := ⟨fun μ a => μ.store.get a.1 a.2, id⟩

/-- Recursive panel width in the original matrix. -/
def width (L : MatLayout) : Nat := min L.rows L.cols / 2

/-- Solver operands on the factorized leading block and the horizontal panel. -/
def triangle (L : MatLayout) : Trsm.View :=
  ⟨width L, (L.buf, L.off), L.ld, (L.buf, L.off + width L * L.ld), L.ld⟩

/-- Scalar GEMM views for the trailing update in the original allocation. -/
def updateView (L : MatLayout) : Gemm.View :=
  let p := width L
  let b := L.off + p * L.ld
  ⟨L.rows-p, p, L.cols-p, (L.buf,L.off+p), L.ld, (L.buf,b), L.ld, (L.buf,b+p), L.ld⟩

/-- Evaluate a bounded integer expression in the fragment, with nonnegative dimensions. -/
def number (L : MatLayout) (p w : Nat) : Nat → Expr → Option Nat
  | _, .var "M" => some L.rows
  | _, .var "N" => some L.cols
  | _, .var "N1" => some p
  | _, .var "N2" => some w
  | _, .var "LDA" => some L.ld
  | _, .int (.ofNat n) => some n
  | fuel+1, .app op [a,b] => do
    let x ← number L p w fuel a
    let y ← number L p w fuel b
    match op with
    | "MIN" => some (min x y)
    | "+" => some (x+y)
    | "-" => some (x-y)
    | "/" => if y = 0 then none else some (x/y)
    | _ => none
  | _, _ => none

/-- Evaluate a one-based matrix actual into its word address. -/
def address (L : MatLayout) (p w : Nat) : Expr → Option (Nat × Nat)
  | .var "A" => some (L.buf,L.off)
  | .app "A" [a,b] => do
    let i+1 ← number L p w 4 a | none
    let j+1 ← number L p w 4 b | none
    some (L.buf, L.off+j*L.ld+i)
  | _ => none

/-- Evaluate the two dimension assignments in order. -/
def sizes (L : MatLayout) : Code → Option (Nat × Nat)
  | .seq (.assign "N1" a) (.assign "N2" b) => do
    let p ← number L 0 0 4 a
    return (p, ← number L p 0 4 b)
  | _ => none

/-- Decode the unit lower triangular source call. -/
def solveArgs (L : MatLayout) (p w : Nat) : Code → Option (Trsm.View × Nat)
  | .invoke "DTRSM" [.chr "L", .chr "L", .chr "N", .chr "U", m, n, .var "ONE", a, ld, b, lb] =>
    do return (⟨← number L p w 4 m, ← address L p w a, ← number L p w 4 ld,
      ← address L p w b, ← number L p w 4 lb⟩, ← number L p w 4 n)
  | _ => none

/-- Decode the subtract-product source call. -/
def updateArgs (L : MatLayout) (p w : Nat) : Code → Option Gemm.View
  | .invoke "DGEMM" [.chr "N", .chr "N", m, n, k, .app "-" [.var "ONE"],
      a, la, b, lb, .var "ONE", c, lc] => do
    return ⟨← number L p w 4 m, ← number L p w 4 k, ← number L p w 4 n,
      ← address L p w a, ← number L p w 4 la, ← address L p w b, ← number L p w 4 lb,
      ← address L p w c, ← number L p w 4 lc⟩
  | _ => none

/-- Resolve both argument lists after evaluating the source split. -/
def bindCalls (L : MatLayout) (d c : Code) : Option ((Trsm.View × Nat) × Gemm.View) := do
  let (p,w) ← sizes L d
  let .seq first second := c | none
  return (← solveArgs L p w first, ← updateArgs L p w second)

/-- The two imported call sites execute on the caller's original buffer. The input memory
is the state after the first recursive factorization and row swaps. -/
def run {Op Tst : Type} [Has ScalarOp Op] (M : Machine ℚ) (I : Interp Op Tst ℚ) (τ : Tape ℚ)
    (buf off m n ld : Nat) (μ : Mem ℚ) : Option (Mem ℚ) := do
  let ((v,w),ρ) ← bindCalls ⟨buf,off,m,n,ld⟩ split calls
  let ν ← Trsm.solveColumns M codec .lower v μ w
  Gemm.run ρ I τ ν

/-- Resolving the split expressions and actual argument lists yields the unit lower solve
followed by the scalar matrix-product correction on the same physical memory. -/
theorem run_eq {Op Tst : Type} [Has ScalarOp Op] (M : Machine ℚ) (I : Interp Op Tst ℚ)
    (τ : Tape ℚ) (L : MatLayout) (μ : Mem ℚ) :
    run M I τ L.buf L.off L.rows L.cols L.ld μ = (do
      let ν ← Trsm.solveColumns M codec .lower (triangle L) μ (L.cols-width L)
      Gemm.run (updateView L) I τ ν) := by
  have h : bindCalls L split calls = some ((triangle L,L.cols-width L),updateView L) := by
    simp [bindCalls, sizes, split, calls, number, solveArgs, updateArgs, address, triangle,
      width, updateView]
  unfold run
  rw [show (⟨L.buf,L.off,L.rows,L.cols,L.ld⟩ : MatLayout) = L from rfl, h]
  rfl

end NLAlib.Fortran.Dgetrf2Panel
