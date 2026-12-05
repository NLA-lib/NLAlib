/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundoff
public import NLAlibTools.Fortran.LuPhysical

/-!
# Physical rounded execution of DGETF2

The arithmetic binding reaches both source quotients and the BLAS coefficient expressions.
All integer operations, array addressing, signed and absolute comparisons, constant loads,
and the external pivot query use the same functions as the original scalar interpreter.

## Main results

* `roundedInterp` accepts arbitrary external subroutine implementations.
* `roundedCalls` supplies a storage-based BLAS implementation for the actual DGETF2 calls.
-/

@[expose] public section

namespace NLAlib.Fortran.LuRuntime

open Ops Lu

/-- Test whether a source expression has a quotient at any depth. -/
def containsQuotient : Expr → Bool
  | .app n es => n == "/" || (es.map containsQuotient).any id
  | _ => false

/-- Resolve array actuals and scalar values while rounding each explicit real quotient.
A subtree without division is evaluated by the established exact address/value interpreter. -/
def roundedActual (o : RoundedOps) (i : Interface) (f : FunctionBindings)
    (addr : String → Option Address) (m : Mem Value) : Expr → Actual
  | e@(.app n es) =>
    if containsQuotient e then
      let xs := es.map (roundedActual o i f addr m)
      if n == "/" then
        let value : Option Value := do
          let [a, b] := xs | none
          let x ← realValue a
          let y ← realValue b
          guard (y ≠ 0)
          return .real (o.divide x y)
        ⟨value, none⟩
      else
        match i.find? n with
        | none => ⟨actualFunction f m n xs, none⟩
        | some _ =>
          let a := do elementAddress i n addr (← addr n) (← xs.mapM Actual.value) m
          ⟨a.bind (fun p => m.store.get p.1 p.2), a⟩
    else resolveActual i f addr m e
  | e => resolveActual i f addr m e

/-- Division-free expressions, including all subscripts, agree with the exact reader. -/
theorem roundedActual_of_no_divide (o : RoundedOps) (i : Interface) (f : FunctionBindings)
    (addr : String → Option Address) (m : Mem Value) (e : Expr) (h : containsQuotient e = false) :
    roundedActual o i f addr m e = resolveActual i f addr m e := by
  cases e <;> first | rfl | simp only [roundedActual, h, Bool.false_eq_true, ↓reduceIte]

/-- An explicit source division rounds the quotient of its already-evaluated actuals.
The nonzero denominator check is retained on both LAPACK multiplier paths. -/
theorem rounded_quotient (o : RoundedOps) (i : Interface) (f : FunctionBindings)
    (addr : String → Option Address) (m : Mem Value) (a b : Expr) (x y : Rat)
    (ha : (roundedActual o i f addr m a).value = some (.real x))
    (hb : (roundedActual o i f addr m b).value = some (.real y)) (hy : y ≠ 0) :
    roundedActual o i f addr m (.app "/" [a, b]) = ⟨some (.real (o.divide x y)), none⟩ := by
  rw [roundedActual]
  simp [containsQuotient, realValue, ha, hb, hy]

/-- Install a rounded expression reader while leaving external subroutine bindings explicit. -/
def roundedInterp (o : RoundedOps) (f : FunctionBindings) (ext : Externals) :
    Interp Op Test Value :=
  interpretation dgetf2.toInterface ext (fun addr m e =>
    (roundedActual o dgetf2.toInterface f addr m e).value)

/-- A checked physical realization for the pinned LU views. The source coefficient to
DGER is minus one. Its entry update uses the actual column and row values in memory. -/
def roundedCalls (o : RoundedOps) (f : FunctionBindings) (error : Externals) : Externals :=
  callsWith dgetf2.toInterface (roundedActual o dgetf2.toInterface f) o.scale
    (fun b k l r => if k = -1 then some (o.update b l r) else none) error

end NLAlib.Fortran.LuRuntime
