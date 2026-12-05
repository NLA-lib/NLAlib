/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Blas.TrsmCertificate
public import NLAlibTools.Fortran.SolveBackend

/-!
# In-place BLAS triangular substitution on column-major views

The four left-sided, unit-multiplier calls in DGETRS share an implementation that works a
column of the right-hand side at a time. Each row accumulates its rounded subtractions in a
scalar register, then writes one physical word. A transposed system exchanges the coefficient
indices. The two unit-triangular calls perform no diagonal load or division.

## Main results

* `trsm_physical_call_of_triangle` identifies the complete returned memory while allowing
  arbitrary contents in the unstored triangle and on an implicit diagonal.
* `trsm_physical_calls` links this arithmetic implementation to all four generated call sites.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops LuRuntime TriangularSolve
open Simple (unitDiag row row_lt row_row coeff column rowValue states action)

variable {n r : Nat}

namespace Trsm

/-- Select the BLAS mode for one generated call. -/
def mode : TriKind → Blas.Trsm.Mode
  | .lower => .lower
  | .upper => .upper
  | .lowerTrans => .lowerTrans
  | .upperTrans => .upperTrans

/-- The two column-major views passed to the BLAS core. -/
def view (x : Call n r) : Blas.Trsm.View :=
  ⟨n, (3,x.offA), x.lda, (6,x.offB), x.ldb⟩

/-- Read and write finite real words in the Fortran execution model. -/
def words : Blas.Trsm.Codec Value ℚ := ⟨getReal, Value.real⟩

/-- Selecting a BLAS mode recovers exactly the original triangular call kind. -/
@[simp] theorem mode_kind (k : TriKind) : (mode k).kind = k := by cases k <;> rfl

/-- The Fortran codec recovers a represented real from the indicated physical address. -/
theorem words_read : words.ReadsEncoded := by
  intro μ p z h
  simp [words, getReal, h]

/-- Run the BLAS kernel with the coefficient and RHS views in the caller's ABI. -/
def solveColumns (M : Machine ℚ) (k : TriKind) (x : Call n r) :=
  Blas.Trsm.solveColumns M words (mode k) (view x)

/-- Raw initialized coefficient addresses required by one triangular pass.
The transposed and ordinary modes read the same stored triangle. -/
def ReadsTriangle (x : Call n r) (k : TriKind) (P : Rect n n) : Prop :=
  ∀ i j : Fin n, (match k with
    | .lower | .lowerTrans => j < i
    | .upper | .upperTrans => i ≤ j) →
    (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join = some (.real (P i j))

/-- The DGETRS frame supplies ordinary represented BLAS operands with disjoint coefficient
and RHS handles. Its unit-diagonal cases permit uninitialized diagonal and upper words. -/
theorem inputs (x : Call n r) {k : TriKind} {P : Rect n n} (hp : ReadsTriangle x k P)
    (B : Rect n r) : Blas.Trsm.Inputs words (mode k) (view x) (x.ready B) P B where
  lda := (le_max_right 1 n).trans x.hlda
  ldb := (le_max_right 1 n).trans x.hldb
  factor i j _ hh := by
    apply hp i j
    cases k <;> exact hh
  rhs i j := by
    let b : RowSwaps.View n r := ⟨x.ldb,x.offB,x.bStore,x.hldb,x.hb⟩
    exact b.read_image B i j
  separate _ _ _ _ _ he := by
    have hbad : (3 : Nat) = 6 := congrArg Prod.fst he
    contradiction

/-- Execute the same caller-independent BLAS loop on the padded local LAPACK views. -/
theorem run_of_triangle (M : Machine ℚ) {k : TriKind} {x : Call n r} {P : Rect n n}
    (hp : ReadsTriangle x k P) (B : Rect n r) :
    solveColumns M k x (x.ready B) r = some (x.ready (action M k (k.factor P) B)) := by
  have run := Blas.Trsm.solveColumns_run M words_read (inputs x hp B)
  simp only [mode_kind] at run
  exact run.trans (congrArg some (putRhs_ready x B _))

end Trsm

/-- Conventional BLAS substitution, dispatched on the four supported physical DTRSM calls. -/
def trsmPhysical (x : Call n r) (M : Machine ℚ) : Externals :=
  fun name args ins outs μ => do
    guard (name = "DTRSM" ∧ ins = x.triInputs ∧ outs = [(6,x.offB)])
    let k ← kind args
    guard (μ.store.get 1 0 = some (.int n) ∧ μ.store.get 2 0 = some (.int r) ∧
      μ.store.get 9 0 = some (.real 1) ∧ μ.store.get 4 0 = some (.int x.lda) ∧
      μ.store.get 7 0 = some (.int x.ldb))
    Trsm.solveColumns M k x μ r

/-- The selected backend depends on the ABI dimensions and physical views. The actual words
and current tape position are supplied afresh to each call. -/
theorem trsmPhysical_attach (s : RightHandSides n r) (f : Factorization n)
    (μ ν : Mem Value) (M : Machine ℚ) :
    trsmPhysical (s.attach f μ) M = trsmPhysical (s.attach f ν) M := rfl

/-- A single physical solve reads only the stored triangle for its flags. Its complete memory
result replaces just the active RHS rectangle with the computed scalar substitution words. -/
theorem trsm_physical_call_of_triangle (M : Machine ℚ) {k : TriKind} {x : Call n r}
    {P : Rect n n} (hp : Trsm.ReadsTriangle x k P) (B : Rect n r) :
    trsmPhysical x M "DTRSM" k.actuals x.triInputs [(6,x.offB)] (x.ready B) =
      some (x.ready (action M k (k.factor P) B)) := by
  have hk : kind k.actuals = some k := by cases k <;> rfl
  have ctl : (x.ready B).store.get 1 0 = some (.int n) ∧ (x.ready B).store.get 2 0 =
      some (.int r) ∧ (x.ready B).store.get 9 0 = some (.real 1) ∧
      (x.ready B).store.get 4 0 = some (.int x.lda) ∧ (x.ready B).store.get 7 0 =
      some (.int x.ldb) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa [trsmPhysical,ctl,hk] using Trsm.run_of_triangle M hp B

/-- The same substitution implementation meets every generated DTRSM call on a packed factor. -/
theorem trsm_physical_calls {x : Call n r} {P : Rect n n}
    (h : ∀ (i j : Fin n), (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join =
      some (.real (P i j))) (M : Machine ℚ) :
    TriCalls x (trsmPhysical x M) (fun k => action M k (k.factor P)) := by
  intro k b
  apply trsm_physical_call_of_triangle M _ b
  exact fun i j _ => h i j

/-- The concrete DGETRS BLAS binding supplies both obligations of the linked driver. Its
physical action and relative triangular error come from the same raw substitution loop.
The LU success check supplies the nonzero diagonal only where a non-unit solve needs it. -/
theorem trsm_standard_contract {x : Call n r} {P : Rect n n}
    (hp : ∀ (i j : Fin n), (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join =
      some (.real (P i j))) (M : Machine ℚ) {u : ℚ} (hu : 0 ≤ u) (hu₁ : u < 1) :
    TriCalls x (trsmPhysical x M) (fun k => action M k (k.factor P)) ∧
      TriangularContract (r := r) P (fun _ => substitutionAllowance n u)
        (fun k => action M k (k.factor P)) (fun k b => Simple.InRange M u k (k.factor P) b) := by
  refine ⟨trsm_physical_calls hp M, ?_⟩
  intro k b hd hr
  have h := Trsm.inputs x (k := k) (P := P) (fun i j _ => hp i j) b
  have hnum := Blas.Trsm.solveColumns_standard M Trsm.words_read h hu hu₁ (fun _ _ => hd)
    (by simpa only [Trsm.mode_kind,Trsm.view] using hr)
  simpa only [Trsm.mode_kind,Trsm.view] using hnum.2

end NLAlib.Fortran.Lu.Solve
