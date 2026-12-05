/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveRealization
public import NLAlibTools.Fortran.SolveLink
public import NLAlibTools.Fortran.SolveHandoff

/-!
# Physical triangular memory action for DGETRS

The fixed-layout backend selects DTRSM flags from the actual call, reads the requested
triangle and right-hand sides, and writes active RHS entries back into their original
physical addresses. A unit diagonal is supplied as ones without reading those cells.
The action on the read triangular system is a parameter, including exact rational solve.

## Main results

* `physical_calls` realizes the four independent physical triangular memory contracts.
* `exact_physical_calls` supplies one common zero-error realization.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops LuRuntime
variable {n r : Nat}

/-- Gather a whole initialized finite matrix, failing on an unreadable entry. -/
def gather {p q : Nat} (read : Fin p → Fin q → Option ℚ) : Option (Rect p q) :=
  if h : ∀ i j, (read i j).isSome then some (fun i j => (read i j).get (h i j)) else none

private theorem gather_of_read {p q : Nat} (P : Rect p q) (f : Fin p → Fin q → Option ℚ)
    (h : ∀ i j, f i j = some (P i j)) : gather f = some P := by simp [gather, h]

/-- Select a coefficient under the read footprint of the specified triangular action. -/
def TriKind.entry (k : TriKind) (read : Fin n → Fin n → Option ℚ) (i j : Fin n) :
    Option ℚ :=
  match k with
  | .lower => if j < i then read i j else some (if i = j then 1 else 0)
  | .upper => if i ≤ j then read i j else some 0
  | .lowerTrans => if i < j then read j i else some (if j = i then 1 else 0)
  | .upperTrans => if j ≤ i then read j i else some 0

/-- Decode the four literal flag tuples and formal arguments in the generated calls. -/
def kind : List Expr → Option TriKind
  | [.chr "Left", .chr u, .chr t, .chr d, .var "N", .var "NRHS", .var "ONE",
      .var "A", .var "LDA", .var "B", .var "LDB"] =>
    match u, t, d with
    | "Lower", "No transpose", "Unit" => some .lower
    | "Upper", "No transpose", "Non-unit" => some .upper
    | "Upper", "Transpose", "Non-unit" => some .upperTrans
    | "Lower", "Transpose", "Unit" => some .lowerTrans
    | _, _, _ => none
  | _ => none

private theorem kind_actuals (k : TriKind) : kind k.actuals = some k := by cases k <;> rfl

/-- Update the active operands while preserving all padding in the current caller memory. -/
def putRhs (x : Call n r) (μ : Mem Value) (X : Rect n r) : Mem Value :=
  {μ with store := μ.store.modify 6 (fun buf => buf.mapIdx (fun off old =>
    let q := off - x.offB
    if h : x.offB ≤ off ∧ q % x.ldb < n ∧ q / x.ldb < r then
      some (.real (X ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else old))}

/-- Overwriting the active region in a ready call preserves the other caller words. -/
theorem putRhs_ready (x : Call n r) (B X : Rect n r) :
    putRhs x (x.ready B) X = x.ready X := by
  have hh : (x.rhs B).mapIdx (fun off old =>
      let q := off - x.offB
      if h : x.offB ≤ off ∧ q % x.ldb < n ∧ q / x.ldb < r then
        some (.real (X ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else old) = x.rhs X := by
    apply List.ext_getElem
    · simp [Call.rhs]
    · intro off h1 h2
      simp only [List.getElem_mapIdx, Call.rhs, List.getElem_ofFn]
      split <;> rfl
  exact congrArg (fun buf => (⟨(x.ready B).store.set 6 buf, x.pos⟩ : Mem Value)) hh

/-- Fixed-layout physical DTRSM backend. The supplied solver receives the already selected
and transposed triangle, with implicit unit diagonals filled and ignored entries zeroed. -/
def physical (x : Call n r) (solve : TriKind → Rect n n → Rect n r → Rect n r) : Externals :=
  fun name args ins outs μ => do
    guard (name = "DTRSM" ∧ ins = x.triInputs ∧ outs = [(6,x.offB)])
    let k ← kind args
    guard (μ.store.get 1 0 = some (.int n) ∧ μ.store.get 2 0 = some (.int r) ∧
      μ.store.get 9 0 = some (.real 1) ∧ μ.store.get 4 0 = some (.int x.lda) ∧
      μ.store.get 7 0 = some (.int x.ldb))
    let getA := fun (i j : Fin n) => getReal μ (3,x.offA + (j.val * x.lda + i.val))
    let t ← gather (k.entry getA)
    let b ← gather fun (i : Fin n) (j : Fin r) => getReal μ (6,x.offB + (j.val * x.ldb + i.val))
    return putRhs x μ (solve k t b)

private theorem factor_cell {x : Call n r} {P : Rect n n}
    (h : ∀ (i j : Fin n), (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join =
      some (.real (P i j))) (b : Rect n r) (i j : Fin n) :
    getReal (x.ready b) (3,x.offA + (j.val * x.lda + i.val)) = some (P i j) := by
  have hv : (x.ready b).store.get 3 (x.offA + (j.val * x.lda + i.val)) = _ := h i j
  simp [getReal,hv]

private theorem rhs_cell (x : Call n r) (b : Rect n r) (i : Fin n) (j : Fin r) :
    getReal (x.ready b) (6,x.offB + (j.val * x.ldb + i.val)) = some (b i j) := by
  let v : RowSwaps.View n r := ⟨x.ldb,x.offB,x.bStore,x.hldb,x.hb⟩
  have hv : (x.ready b).store.get 6 (x.offB + (j.val * x.ldb + i.val)) = some (.real (b i j)) :=
    v.read_image b i j
  simp [getReal, hv]

/-- A single handler with the actual view offsets and flags realizes every required raw
DTRSM memory effect for a common physical factor buffer and arbitrary initialized RHS. -/
theorem physical_calls {x : Call n r} {P : Rect n n}
    (h : ∀ (i j : Fin n), (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join =
      some (.real (P i j))) (solve : TriKind → Rect n n → Rect n r → Rect n r) :
    TriCalls x (physical x solve) (fun k => solve k (k.factor P)) := by
  intro k b
  have ht := gather_of_read (k.factor P)
    (k.entry (fun i j => getReal (x.ready b) (3,x.offA + (j.val * x.lda + i.val)))) (by
      intro i j
      cases k <;> simp only [TriKind.entry, TriKind.factor, Matrix.transpose_apply, upper, lower,
        factor_cell h] <;> split <;> rfl)
  have hb := gather_of_read b _ (rhs_cell x b)
  have ctl : (x.ready b).store.get 1 0 = some (.int n) ∧
      (x.ready b).store.get 2 0 = some (.int r) ∧ (x.ready b).store.get 9 0 = some (.real 1) ∧
      (x.ready b).store.get 4 0 = some (.int x.lda) ∧
      (x.ready b).store.get 7 0 = some (.int x.ldb) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp [physical, ctl, kind_actuals, ht, hb, putRhs_ready]

/-- The same physical exact solver discharges all four flag-specific memory effects and
numerical contracts on the factor buffer returned by DGETF2, for every initialized RHS. -/
noncomputable def exactPhysical (x : Call n r) : Externals := physical x (fun _ T B => T⁻¹ * B)

theorem exact_physical_calls (f : Factorization n) (s : RightHandSides n r) :
    let x := s.attach f f.buffers
    TriCalls x (exactPhysical x) (exactPass f.finish.a) ∧
      TriangularContract f.finish.a (fun _ => 0) (exactPass f.finish.a) (fun _ (_ : Rect n r) =>
        True) := by
  refine ⟨physical_calls (P := f.finish.a) ?_ _, exact_contract _⟩
  intro i j
  exact f.layout.output_entry f.finish i j

end NLAlib.Fortran.Lu.Solve
