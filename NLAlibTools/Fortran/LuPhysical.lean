/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dgetf2
public import NLAlibTools.Fortran.Execution

/-!
# Exact physical execution of the imported unblocked LU kernel

Array actuals retain addresses for Fortran sequence association. The exact backend operates
on finite rationals and positive-stride BLAS views in caller storage. A missing cell, invalid
view, overlapping update footprint or unsupported external call fails the execution.

## Main results

* `withFunctions` binds machine parameters and pivot queries in nested expressions.
* `exactLuInterp` interprets the generated Ops operations using a finite rational backend.
* `dgetf2_physical_pivot` runs a complete padded two-by-two factorization.
-/

@[expose] public section

namespace NLAlib.Fortran.LuRuntime

open Ops

/-- An actual can supply a scalar value, an array starting address, or both. A view can
refer to an uninitialized output cell without having a scalar value. -/
structure Actual where
  /-- Value when the actual is used as a scalar. -/
  value : Option Value
  /-- Beginning of a sequence-associated array actual. -/
  location : Option Address := none
  deriving Inhabited

/-- External functions used by unblocked LU. IDAMAX receives a view and its physical
memory, and DLAMCH receives the original character selector. -/
structure FunctionBindings where
  /-- Machine parameter of a given environment. -/
  machine : String → Option Rat
  /-- Query the one-based pivot index in a given strided view. -/
  iamax : Int → Address → Int → Mem Value → Option Int

/-- Extract a signed integer scalar actual. -/
def integerValue (a : Actual) : Option Int := do
  let .int k ← a.value | none
  return k

/-- Extract an exact rational scalar actual. -/
def realValue (a : Actual) : Option Rat := do
  let .real x ← a.value | none
  return x

/-- Read a nonnegative BLAS size from a signed actual. -/
def intArg (a : Actual) : Option Nat := do
  let k ← integerValue a
  guard (0 ≤ k)
  return k.toNat

/-- Dispatch pure intrinsics, machine parameters and observable array queries. -/
def actualFunction (f : FunctionBindings) (m : Mem Value) (n : String)
    (xs : List Actual) : Option Value := do
  match n, xs with
  | "DLAMCH", [a] =>
    let .chr s ← a.value | none
    return .real (← f.machine s)
  | "IDAMAX", [len, x, inc] =>
    checkedInteger (← f.iamax (← integerValue len) (← x.location) (← integerValue inc) m)
  | _, _ => applyOperator n (← xs.mapM Actual.value)

/-- Resolve both value expressions and storage addresses for actuals in a call.
The indices are evaluated once in their caller's memory. -/
def resolveActual (i : Interface) (f : FunctionBindings) (addr : String → Option Address)
    (m : Mem Value) : Expr → Actual
  | .app n es =>
    let xs := es.map (resolveActual i f addr m)
    match i.find? n with
    | none => ⟨actualFunction f m n xs, none⟩
    | some _ =>
      let a := do elementAddress i n addr (← addr n) (← xs.mapM Actual.value) m
      ⟨a.bind (fun p => m.store.get p.1 p.2), a⟩
  | .var n => ⟨readExpr i addr m (.var n), addr n⟩
  | e => ⟨readExpr i addr m e, none⟩

/-- Expression interpretation parameterized by the two external functions. -/
def withFunctions (i : Interface) (f : FunctionBindings) : Reader :=
  fun env m e => (resolveActual i f env m e).value

/-- Offset within a backing buffer in units of scalar words. -/
def atOffset (x : Address) (offset : Nat) : Address := (x.1, x.2 + offset)

/-- Visited cells of a strided vector in storage order. -/
def vectorView (x : Address) (length step : Nat) : List Address :=
  (List.range length).map fun j => atOffset x (j * step)

/-- Read an initialized real word at a physical address. -/
def getReal (m : Mem Value) (a : Address) : Option Rat := do
  let .real x ← m.store.get a.1 a.2 | none
  return x

/-- Fold the first `k` cells of a positive-stride view, retaining the earliest maximum.
The negative initial score is below every absolute value. -/
def pivotPrefix (m : Mem Value) (x : Address) (step k : Nat) : Option (Nat × Rat) :=
  (List.range k).foldlM (fun (best : Nat × Rat) j => do
    let y ← getReal m (atOffset x (j * step))
    let magnitude := if y < 0 then -y else y
    return if best.2 < magnitude then (j + 1, magnitude) else best) (0, -1)

/-- First one-based maximum of finite magnitudes in storage order. -/
def exactIamax (num : Int) (x : Address) (inc : Int) (m : Mem Value) : Option Int := do
  if num < 1 || inc < 1 then return 0
  let pivot ← pivotPrefix m x inc.toNat num.toNat
  return pivot.1

/-- Exact first-maximum pivot search, parameterized by the chosen positive safe minimum. -/
def exactLuFunctions (safeMinimum : Rat) : FunctionBindings where
  machine s := if (s == "S" || s == "s") && 0 < safeMinimum then some safeMinimum else none
  iamax := exactIamax

/-- Test separation of two finite address footprints. -/
def disjoint (a b : List Address) : Bool := a.all fun x => !b.contains x

/-- Exchange disjoint strided vector views in place. -/
def exactSwap (m : Mem Value) (num x sx y sy : Actual) : Option (Mem Value) := do
  let n ← intArg num
  let dx ← intArg sx
  let dy ← intArg sy
  guard (0 < dx && 0 < dy)
  let xs := vectorView (← x.location) n dx
  let ys := vectorView (← y.location) n dy
  guard (disjoint xs ys)
  (xs.zip ys).foldlM (fun acc (a, b) => do
    let xa ← getReal m a
    let xb ← getReal m b
    let next ← acc.write a [.real xb]
    next.write b [.real xa]) m

/-- Scale a strided vector using the supplied elementwise multiplication. -/
def scaleWith (mul : Rat → Rat → Rat) (m : Mem Value) (num alpha x sx : Actual) :
    Option (Mem Value) := do
  let n ← intArg num
  let a ← realValue alpha
  let dx ← intArg sx
  guard (0 < dx)
  (vectorView (← x.location) n dx).foldlM (fun acc p => do
    acc.write p [.real (mul a (← getReal m p))]) m

/-- Scale a strided vector in place by an exact scalar. -/
def exactScal := scaleWith (· * ·)

/-- Update a disjoint strided output block using the supplied arithmetic on
(old output, coefficient, column value, row value). -/
def gerWith (update : Rat → Rat → Rat → Rat → Option Rat) (s : Mem Value)
    (rows cols alpha x sx y sy a ld : Actual) : Option (Mem Value) := do
  let m ← intArg rows
  let n ← intArg cols
  let k ← realValue alpha
  let dx ← intArg sx
  let dy ← intArg sy
  let stride ← intArg ld
  guard (0 < dx && 0 < dy && max 1 m ≤ stride)
  if m = 0 || n = 0 || k = 0 then return s
  let xs := vectorView (← x.location) m dx
  let ys := vectorView (← y.location) n dy
  let base ← a.location
  let entries := (List.range n).flatMap fun j =>
    (List.range m).map fun i => (atOffset base (j * stride + i), i, j)
  guard (disjoint (entries.map Prod.fst) (xs ++ ys))
  entries.foldlM (fun acc (p, i, j) => do
    let v ← getReal s p
    let u ← getReal s (← xs[i]?)
    let w ← getReal s (← ys[j]?)
    acc.write p [.real (← update v k u w)]) s

/-- Apply an exact rank-one update to a disjoint strided output block. -/
def exactGer := gerWith (fun b k x y => some (b + k * x * y))

/-- Resolve the selected BLAS calls at their generated actuals, including shared backing
storage. XERBLA is supplied by the caller. -/
def callsWith (i : Interface) (actual : (String → Option Address) → Mem Value → Expr → Actual)
    (mul : Rat → Rat → Rat) (update : Rat → Rat → Rat → Rat → Option Rat)
    (error : Externals) : Externals :=
  fun name args ins outs m => do
    if name == "XERBLA" then return ← error name args ins outs m
    let names := (args.flatMap (Expr.refs i)).eraseDups
    guard (ins.length = names.length)
    let addr := fun n => (names.zip ins).lookup n
    guard ((← (externalOutputs name args).mapM addr) = outs)
    match name, args.map (actual addr m) with
    | "DSWAP", [n, x, sx, y, sy] => exactSwap m n x sx y sy
    | "DSCAL", [n, alpha, x, sx] => scaleWith mul m n alpha x sx
    | "DGER", [r, c, alpha, x, sx, y, sy, a, ld] => gerWith update m r c alpha x sx y sy a ld
    | _, _ => none

/-- Exact arithmetic bindings for the three selected BLAS subroutines. -/
def exactLuCalls (i : Interface) (f : FunctionBindings) : Externals → Externals :=
  callsWith i (resolveActual i f) (· * ·) (fun b k x y => some (b + k * x * y))

/-- Concrete execution model for the generated LU routine over finite rational words. -/
def exactLuInterp (safeMinimum : Rat) (error : Externals) : Interp Op Test Value :=
  let i := dgetf2.toInterface
  let f := exactLuFunctions safeMinimum
  interpretation i (exactLuCalls i f error) (withFunctions i f)

/-- Initial padded matrix and unset pivot log for a two-by-two run. -/
def pivotMemory : Mem Value :=
  ⟨[[some (.int 2)], [some (.int 2)],
    [none, some (.real 2), some (.real 4), none, some (.real 3), some (.real 2), none],
    [some (.int 3)], [none, none, none, none], [none]], 0⟩

/-- The matrix and pivot-vector views both begin at an interior offset. -/
def pivotEnv : Env := Env.frame [5, 2] [(0,0), (1,0), (2,1), (3,0), (4,1), (5,0)]

/-- Expected packed factors, one-based pivot log and successful return. -/
def pivotResult : Mem Value :=
  ⟨[[some (.int 2)], [some (.int 2)],
    [none, some (.real 4), some (.real (1/2)), none, some (.real 2), some (.real 2), none],
    [some (.int 3)], [none, some (.int 2), some (.int 2), none], [some (.int 0)]], 0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
-- Reduction traverses the generated body, nested subscript expressions and all dependency calls.
/-- The whole generated DGETF2 tree swaps both columns, stores one multiplier and updates
the trailing entry. A and the previously uninitialized IPIV start at nonzero offsets;
leading-dimension padding and guard cells remain untouched. -/
theorem dgetf2_physical_pivot :
    eval (exactLuInterp (1/4) (fun _ _ _ _ _ => none)) (fun _ _ => .int 0)
      dgetf2.routine.body pivotEnv pivotMemory = some pivotResult := by
  cbv

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
-- The smaller first column takes the generated scalar loop and its indexed write.
/-- The same padded trial with a smaller pivot executes element-by-element division.
After the full factorization its multipliers and trailing block agree with the expected result. -/
theorem dgetf2_physical_small_pivot :
    let m := (pivotMemory.upd (2, 1) (.real (1/32))).upd (2, 2) (.real (1/16))
    eval (exactLuInterp (1/4) (fun _ _ _ _ _ => none)) (fun _ _ => .int 0)
      dgetf2.routine.body pivotEnv m = some (pivotResult.upd (2, 1) (.real (1/16))) := by
  cbv

end NLAlib.Fortran.LuRuntime
