/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.BlasSubstitutionAccuracy
public import NLAlibTools.Fortran.SolveCertificate
public import NLAlibTools.Fortran.TrsmMemory

/-!
# Rounded factor-and-solve with a scalar triangular backend

DGETF2 produces the packed factors and pivot vector. DGETRS operates on those buffers with
generated DLASWP and in-place forward or backward substitution. The scalar machine rounds
the multiply and subtract separately. Its relative error bounds apply at the actual operands
of the selected branch. The factorization may use a different arithmetic model.

## Main results

* `simple_solve_residual` bounds the original-system residual of the returned solution.
* `reference_solve_residual` also fixes the factorization's pivot query and BLAS operations.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops LuRuntime RoundedRun

variable {n r : Nat}

/-- Run the two imported procedures with generated DLASWP and the scalar triangular backend.
The layout passed to the backend comes from the initial caller. Its data reads come from
the current physical arguments at each call. -/
def simpleFactorSolve (f : Factorization n) (s : RightHandSides n r) (prev : Option Value)
    (τ : Tape Value) (M : Machine ℚ) : Option (Mem Value × Mem Value) :=
  factorSolve f s prev (linked τ (trsmPhysical (s.attach f (f.layout.original f.previous)) M)) τ

/-- The four scalar passes select their effective triangular coefficients from one packed LU. -/
abbrev Simple.passes (M : Machine ℚ) (P : Rect n n) (k : TriKind) : Rect n r → Rect n r :=
  Simple.action M k (k.factor P)

/-- Relative accuracy of the primitive scalar operations actually used in the two passes.
An empty shape executes neither pass. In transpose mode the second pass starts with the
words computed by the first. -/
abbrev Simple.solveRange (M : Machine ℚ) (v : ℚ) (f : Factorization n)
    (s : RightHandSides n r) (B : Rect n r) : Prop :=
  SolveRange (s.attach f f.buffers).normal f.order (Simple.passes M f.finish.a)
    (fun k b => Simple.InRange M v k (k.factor f.finish.a) b) B

/-- On successful rounded factorization, the linked generated solver with physical scalar
substitution returns both memories and a componentwise residual for every RHS. The only
solve arithmetic hypotheses concern encountered scalar multiply, subtract and divide
operations. All four triangular call effects and their errors follow from the backend. -/
theorem simple_solve_residual (f : Factorization n) (s : RightHandSides n r) (B : Rect n r)
    (prev : Option Value) (τ : Tape Value) (M : Machine ℚ) (u v : ℚ) (hf : f.Valid u)
    (hv : 0 ≤ v) (hv₁ : v < 1) (hs : f.finish.info = 0) (hB : s.Holds B)
    (hflag : (s.attach f f.buffers).ValidFlag)
    (hbound : n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange)
    (hr : Simple.solveRange M v f s B) :
    ∃ μ ν, simpleFactorSolve f s prev τ M = some (μ,ν) ∧
      SolveOutput f u s B (Simple.passes M f.finish.a)
        (fun _ => substitutionAllowance n v) μ ν := by
  apply linked_solve_residual f s B prev τ _ _ _ _ u hf hs hB hflag hbound
  · rw [trsmPhysical_attach s f (f.layout.original f.previous) f.buffers M]
    apply trsm_physical_calls (P := f.finish.a)
    intro i j
    exact f.layout.output_entry f.finish i j
  · exact Simple.triangular_contract M f.finish.a hv hv₁
  · exact hr

/-- With exact scalar operations in the triangular loop and zero factorization roundoff,
the returned RHS words solve the original system or its transpose at every physical address. -/
theorem simple_solve_exact (f : Factorization n) (s : RightHandSides n r) (B : Rect n r)
    (prev : Option Value) (τ : Tape Value) (M : Machine ℚ) (hf : f.Valid 0)
    (hs : f.finish.info = 0) (hB : s.Holds B) (hflag : (s.attach f f.buffers).ValidFlag)
    (hbound : n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange)
    (hmul : ∀ a b, M.mul a b = a * b) (hsub : ∀ a b, M.sub a b = a - b)
    (hdiv : ∀ a b, M.div a b = a / b) :
    ∃ (μ ν : Mem Value) (X : Rect n r), simpleFactorSolve f s prev τ M = some (μ,ν) ∧
      (∀ (i : Fin n) (j : Fin r), ν.store.get 6 (s.offB + (j.val * s.ldb + i.val)) =
        some (.real (X i j))) ∧
      (if (s.attach f μ).normal then f.input else f.input.transpose) * X = B := by
  have hrow (k : TriKind) (b : Rect n r) :=
    Simple.inRange_exact M k (k.factor f.finish.a) b hmul hsub hdiv
  have hr : Simple.solveRange M 0 f s B := by
    unfold Simple.solveRange SolveRange
    split
    · trivial
    · split <;> exact ⟨hrow _ _, hrow _ _⟩
  obtain ⟨μ,ν,hrun,h⟩ :=
    simple_solve_residual f s B prev τ M 0 0 hf le_rfl (by decide) hs hB hflag hbound hr
  have hzero : SolveOutput f 0 s B (Simple.passes M f.finish.a) (fun _ => 0) μ ν := by
    simpa only [substitutionAllowance, sub_zero, one_pow, inv_one, sub_self] using h
  exact ⟨μ,ν,_,hrun,hzero.rhs_entry,hzero.exact_solution⟩

/-- Executable factor-and-solve entry from ordinary physical inputs and primitive arithmetic.
The factorization uses the physical IDAMAX, DSWAP, DSCAL and DGER bindings. DGETRS uses
generated DLASWP and the scalar triangular loop. -/
def referenceFactorSolve (x : RoundedRun.Call n n) (prevA : Option Value) (op : RoundedOps)
    (s : RightHandSides n r) (prevB : Option Value) (τ : Tape Value) (M : Machine ℚ) :
    Option (Mem Value × Mem Value) :=
  runFactorSolve x prevA op (exactLuFunctions x.sf) (x.viewCalls op) s prevB
    (linked τ (trsmPhysical (s.attachLayout x (x.original prevA)) M)) τ

/-- Concrete first-maximum search, safe-minimum query and rounded DGETF2 BLAS bindings.
The mathematical pivot selector describes the physical search and is unused by the driver. -/
def referenceFactorization (x : RoundedRun.Call n n) (A : Rect n n)
    (prev : Option Value) (op : RoundedOps) : Factorization n where
  layout := x
  input := A
  previous := prev
  arithmetic := op
  functions := exactLuFunctions x.sf
  blas := x.viewCalls op
  pick := x.pivotRow

/-- A factor-and-solve execution with fixed memory implementations on both sides of the
physical handoff. Given initialized inputs, only the computed factorization and solve
arithmetic need satisfy their respective standard-model ranges. -/
theorem reference_solve_residual (x : RoundedRun.Call n n) (A : Rect n n) (prevA : Option Value)
    (op : RoundedOps) (s : RightHandSides n r) (B : Rect n r) (prevB : Option Value)
    (τ : Tape Value) (M : Machine ℚ) (u v : ℚ) (ha : x.Holds A) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hv₁ : v < 1) (hB : s.Holds B) :
    let f := referenceFactorization x A prevA op
    InRange op u x f.pick f.start → f.finish.info = 0 → (s.attach f f.buffers).ValidFlag →
    (n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange) → Simple.solveRange M v f s B →
    ∃ μ ν, referenceFactorSolve x prevA op s prevB τ M = some (μ,ν) ∧
      SolveOutput f u s B (Simple.passes M f.finish.a)
        (fun _ => substitutionAllowance n v) μ ν := by
  intro f hr hs hflag hbound hsolve
  have hf : f.Valid u :=
    ⟨ha, hu, x.pivotRow_maximal, x.pivotRow_query _,
      by simp [f, referenceFactorization, exactLuFunctions, x.hsf],
      externalBlas_viewCalls x op, hr⟩
  exact simple_solve_residual f s B prevB τ M u v hf hv hv₁ hs hB hflag hbound hsolve

end NLAlib.Fortran.Lu.Solve
