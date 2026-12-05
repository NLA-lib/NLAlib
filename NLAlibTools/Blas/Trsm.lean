/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Catalog.Scalar

/-!
# Left-sided triangular substitution on two strided buffers

This BLAS backend solves a unit-scaled triangular system with one or more right-hand sides.
The caller supplies separate coefficient and RHS matrix views and a scalar-word encoding.
A view can start in any buffer at any word offset. The row loop keeps one scalar residual
and reads previously solved entries directly from the current RHS column.

## Main definitions

* `solveColumns` overwrites the active RHS of a left-sided triangular system.
-/

@[expose] public section

namespace NLAlib.Blas.Trsm

open Ops

/-- The four packed-factor modes used in an LU solve. -/
inductive Mode where
  /-- Unit lower triangular. -/
  | lower
  /-- Non-unit upper triangular. -/
  | upper
  /-- Transposed non-unit upper triangular. -/
  | upperTrans
  /-- Transposed unit lower triangular. -/
  | lowerTrans

/-- Dimensions and base addresses of two column-major matrix operands. -/
structure View where
  /-- Order of the coefficient matrix. -/
  order : Nat
  /-- Buffer and initial word offset of the triangular coefficients. -/
  a : Nat × Nat
  /-- Distance between adjacent coefficient columns. -/
  lda : Nat
  /-- Buffer and initial word offset of the right-hand sides. -/
  b : Nat × Nat
  /-- Distance between adjacent RHS columns. -/
  ldb : Nat

/-- A unit diagonal is synthesized by omitting the final division. -/
def Mode.unit : Mode → Bool
  | .lower | .lowerTrans => true
  | .upper | .upperTrans => false

/-- Row of the physical system in elimination order. -/
def Mode.row : Mode → Nat → Nat → Nat
  | .lower | .upperTrans => fun _ i => i
  | .upper | .lowerTrans => fun n i => n-1-i

/-- Address of the triangular coefficient in a substitution row. -/
def coefficientAddress (v : View) (k : Mode) (i j : Nat) : Nat × Nat :=
  let a := k.row v.order i
  let b := k.row v.order j
  match k with
  | .lower | .upper => (v.a.1, v.a.2 + (b * v.lda + a))
  | .lowerTrans | .upperTrans => (v.a.1, v.a.2 + (a * v.lda + b))

/-- Physical RHS address of an entry in elimination order. -/
def rhsAddress (v : View) (k : Mode) (c i : Nat) : Nat × Nat :=
  (v.b.1, v.b.2 + (c * v.ldb + k.row v.order i))

variable {S K : Type}

/-- Read and write scalar words inside the machine memory. -/
structure Codec (K S : Type) where
  /-- Read one initialized scalar at its address; absent or mistyped words can fail. -/
  read : Mem K → Nat × Nat → Option S
  /-- Represent the result of a scalar operation as a memory word. -/
  encode : S → K

/-- Subtract one rounded product for each previously solved row. -/
def accumulate (M : Machine S) (a b : Nat → Option S) (s : S) : Nat → Option S
  | 0 => some s
  | j + 1 => do
    let v ← accumulate M a b s j
    let t ← a j
    let y ← b j
    return M.sub v (M.mul t y)

/-- Finish one row in place; unit triangular modes omit the diagonal load. -/
def solveRow (M : Machine S) (w : Codec K S) (k : Mode) (v : View) (c i : Nat)
    (μ : Mem K) : Option (Mem K) := do
  let a := fun j => w.read μ (coefficientAddress v k i j)
  let b := fun j => w.read μ (rhsAddress v k c j)
  let d ← b i
  let z ← accumulate M a b d i
  let y ← if k.unit then pure z else (fun diag => M.div z diag) <$> a i
  μ.write (rhsAddress v k c i) [w.encode y]

/-- Visit each row of a single RHS in elimination order. -/
def solveRows (M : Machine S) (w : Codec K S) (k : Mode) (v : View) (c : Nat) (μ : Mem K) :
    Nat → Option (Mem K)
  | 0 => some μ
  | i + 1 => solveRows M w k v c μ i >>= solveRow M w k v c i

/-- Left-sided BLAS triangular substitution with unit scaling, visiting the supplied number
of RHS columns. Storage and arithmetic are independent parameters of the same scalar loop. -/
def solveColumns (M : Machine S) (w : Codec K S) (k : Mode) (v : View) (μ : Mem K) :
    Nat → Option (Mem K)
  | 0 => some μ
  | c + 1 => solveColumns M w k v μ c >>= fun ν => solveRows M w k v c ν v.order

end NLAlib.Blas.Trsm
