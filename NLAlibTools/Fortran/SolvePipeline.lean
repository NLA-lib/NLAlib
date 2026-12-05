/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveHandoff
public import NLAlibTools.Fortran.SolveAccuracy
public import NLAlibTools.Fortran.SolveExecution

/-!
# Solving the original system using two complete generated LAPACK routines

The caller runs DGETF2, binds the resulting packed matrix and pivot buffers directly
as DGETRS arguments, then solves using its own initialized right-hand sides. A physical
zero factorization INFO gates the call. The numerical bounds use the individual triangular
call contracts and the rounded factorization's own accumulated entrywise error.

## Main results

* `factor_solve_residual` gives the full returned memories and original-system residual.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops LuRuntime RoundedRun

variable {n r : Nat}

/-- Execute the two generated trees using the caller's layout, buffers and primitive
implementations. A nonzero DGETF2 status returns failure before any call to DGETRS. -/
def runFactorSolve (x : RoundedRun.Call n n) (prevA : Option Value) (op : RoundedOps)
    (functions : FunctionBindings) (blas : Externals) (s : RightHandSides n r)
    (prevB : Option Value) (ext : Externals) (τ : Tape Value) :
    Option (Mem Value × Mem Value) := do
  let μ ← eval (roundedInterp op functions blas) τ dgetf2.routine.body x.env (x.original prevA)
  if μ.store.get 5 0 != some (.int 0) then none else
    let y := s.attachLayout x μ
    let ν ← eval (interpretation dgetrs.toInterface ext) τ dgetrs.routine.body y.env
      (y.memory s.bStore prevB)
    return (μ,ν)

/-- Run a described factorization followed by DGETRS. Its mathematical matrix and pivot
selector describe the proof and are independent of the executable inputs to the driver. -/
abbrev factorSolve (f : Factorization n) (s : RightHandSides n r) (prev : Option Value)
    (ext : Externals) (τ : Tape Value) : Option (Mem Value × Mem Value) :=
  runFactorSolve f.layout f.previous f.arithmetic f.functions f.blas s prev ext τ

/-- Decode and bound a successful factor-and-solve result. The LU output facts characterize
the factor and pivot input arrays at each address. The solve memory specifies the entire
RHS array together with both preserved LU buffers and the returned INFO. -/
structure SolveOutput (f : Factorization n) (u : ℚ) (s : RightHandSides n r) (B : Rect n r)
    (tri : TriKind → Rect n r → Rect n r) (η : TriKind → ℚ) (μ ν : Mem Value) : Prop where
  /-- The given memory is the actual packed DGETF2 output, with all its bounds. -/
  factor : OutputFacts f.arithmetic u f.layout f.pick f.start μ
  /-- The linked caller observed a successful factorization. -/
  success : μ.store.get 5 0 = some (.int 0)
  /-- Entire solve caller memory, with preserved factors, initial padding and the final RHS. -/
  memory : let y := s.attach f μ
    let X := result y.normal tri (permute f.order) B
    ν = y.memory (y.rhs X) (some (.int 0))
  /-- Entrywise residual for the original matrix and the actual overwrite of the RHS. -/
  residual (i : Fin n) (j : Fin r) : let y := s.attach f μ
    let X := result y.normal tri (permute f.order) B
    |B i j - ((if y.normal then f.input else f.input.transpose) * X) i j| ≤
      residualBudget y.normal f.order f.finish.a (f.allowance u) η tri B i j

/-- Successful generated DGETF2 followed by generated DGETRS solves the original systems
with the entrywise residual in `SolveOutput`. The factorization supplies the numerical
error in `QA - LU` and the triangular passes supply their two independent error allowances.
Representations, arithmetic ranges, the pivot helper and each raw primitive remain explicit.
The result applies to empty shapes, multiple right-hand sides, and all three real flags. -/
theorem factor_solve_residual (f : Factorization n) (s : RightHandSides n r) (B : Rect n r)
    (prev : Option Value) (τ : Tape Value) (ext : Externals) (tri : TriKind → Rect n r → Rect n r)
    (η : TriKind → ℚ) (dom : TriKind → Rect n r → Prop) (u : ℚ) (hf : f.Valid u)
    (hs : f.finish.info = 0) (hB : s.Holds B) (hflag : (s.attach f f.buffers).ValidFlag)
    (hc : Calls (s.attach f f.buffers) ext tri (permute f.order))
    (ht : TriangularContract f.finish.a η tri dom)
    (hr : SolveRange (s.attach f f.buffers).normal f.order tri dom B) :
    ∃ μ ν, factorSolve f s prev ext τ = some (μ,ν) ∧ SolveOutput f u s B tri η μ ν := by
  obtain ⟨μ, hrun, hfacts⟩ := dgetf2_backward_error f.layout f.input hf.holds f.previous
    f.arithmetic u hf.nonneg f.functions f.blas τ f.pick hf.maximum hf.query hf.machine
    hf.external hf.range
  have hm : μ = f.buffers := hfacts.memory
  subst μ
  let y := s.attach f f.buffers
  let X := result y.normal tri (permute f.order) B
  have hd : ∀ i, f.finish.a i i ≠ 0 :=
    diagonal_of_success f.arithmetic f.layout f.pick hf.maximum f.input hs
  have hzero : f.buffers.store.get 5 0 = some (.int 0) := by rw [hfacts.info, hs]; rfl
  have hsolve := dgetrs_execution y B prev τ ext tri (permute f.order) hflag hc
  rw [Call.rhs_of_holds hB f f.buffers] at hsolve
  refine ⟨f.buffers, y.memory (y.rhs X) (some (.int 0)), ?_, hfacts, hzero, rfl, ?_⟩
  · simp only [factorSolve, runFactorSolve, hrun, Bind.bind, Option.bind_some, hzero,
      bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte]
    change (eval _ _ _ y.env _).bind _ = _
    rw [hsolve]
    rfl
  · have herr (i j : Fin n) : |f.input (f.order i) j - (lower f.finish.a * upper f.finish.a) i j|
        ≤ f.allowance u i j := by
      rw [← square_packed_product]
      exact hfacts.residual i j
    exact result_residual y.normal f.order hd herr ht hr

/-- A successful result reads back the calculated solution at every physical RHS entry.
The address uses the caller's original RHS offset and leading dimension. -/
theorem SolveOutput.rhs_entry {f : Factorization n} {u : ℚ} {s : RightHandSides n r}
    {B : Rect n r} {tri : TriKind → Rect n r → Rect n r} {η : TriKind → ℚ} {μ ν : Mem Value}
    (h : SolveOutput f u s B tri η μ ν) (i : Fin n) (j : Fin r) :
    ν.store.get 6 (s.offB + (j.val * s.ldb + i.val)) =
      some (.real (result (s.attach f μ).normal tri (permute f.order) B i j)) := by
  let v : RowSwaps.View n r := ⟨s.ldb,s.offB,s.bStore,s.hldb,s.hb⟩
  rw [h.memory]
  exact v.read_image _ i j

/-- The driver tests the actual DGETF2 status word. On a reported zero pivot it performs
no solve, regardless of the behavior of the supplied DGETRS backend. -/
theorem factor_solve_of_zero_pivot (f : Factorization n) (s : RightHandSides n r)
    (prev : Option Value) (τ : Tape Value) (ext : Externals) {u : ℚ} (hf : f.Valid u)
    (hs : f.finish.info ≠ 0) : factorSolve f s prev ext τ = none := by
  have hrun := dgetf2_execution f.layout f.input hf.holds f.previous f.arithmetic f.functions
    f.blas τ f.pick hf.maximum hf.query hf.machine hf.external
  have hstatus : f.buffers.store.get 5 0 = some (.int f.finish.info) := rfl
  simp [factorSolve, runFactorSolve, hrun, hstatus, hs, Bind.bind]

private theorem exact_allowance (f : Factorization n) : f.allowance 0 = 0 := by
  suffices hh : ∀ t, errorSum f.arithmetic 0 f.layout.sf
      (fun t => (states f.arithmetic f.layout f.pick f.start t).a)
      (selected f.arithmetic f.layout f.pick f.start) t = 0 from hh _
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    ext i j
    simp [errorSum, ih, stageBudget]

/-- At zero factorization and triangular roundoff, the same returned solution solves
the original system exactly, in any supported mode. -/
theorem SolveOutput.exact_solution {f : Factorization n} {s : RightHandSides n r}
    {B : Rect n r} {tri : TriKind → Rect n r → Rect n r} {μ ν : Mem Value}
    (h : SolveOutput f 0 s B tri (fun _ => 0) μ ν) :
    let y := s.attach f μ
    (if y.normal then f.input else f.input.transpose) * result y.normal tri (permute f.order) B =
      B := by
  ext i j
  have hh := h.residual i j
  dsimp only at hh ⊢
  rw [exact_allowance f] at hh
  cases he : (s.attach f μ).normal <;>
    simp only [he, residualBudget, rows, solveBudget, Bool.false_eq_true, ↓reduceIte,
      Matrix.transpose_zero, Matrix.zero_mul, zero_smul, Matrix.mul_zero, add_zero,
      Matrix.zero_apply, abs_nonpos_iff, sub_eq_zero] at hh ⊢ <;> exact hh.symm

end NLAlib.Fortran.Lu.Solve
