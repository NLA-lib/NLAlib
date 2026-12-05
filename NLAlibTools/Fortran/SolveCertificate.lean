/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SolveBackend
public import NLAlibTools.Fortran.SolvePipeline
public import NLAlibTools.Fortran.SolveSwap
public import NLAlibTools.Fortran.SwapExecution

/-!
# Componentwise residual of the linked generated factor-and-solve path

The square DGETF2 outputs supply A and IPIV to DGETRS through physical memory.
Every DLASWP call runs the generated helper. The remaining external operations have
separate environment and BLAS contracts.

## Main results

* `linked_solve_residual` gives the original-system residual for the returned solution.
-/

@[expose] public section
namespace NLAlib.Fortran.Lu.Solve

open Ops RoundedRun
variable {n r : Nat}

private theorem swaps_linked (f : Factorization n) (s : RightHandSides n r) (τ : Tape Value)
    (ext : Externals) (tri : TriKind → Rect n r → Rect n r)
    (hbound : n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange)
    (htri : TriCalls (s.attach f f.buffers) ext tri) :
    Calls (s.attach f f.buffers) (linked τ ext) tri (permute f.order) := by
  let y := s.attach f f.buffers
  apply linked_calls _ _ _ _ _ htri
  intro hn hr fw b
  let h := y.helper fw hn (hbound hn hr)
  apply invokeSwap_of_helper y fw hn (hbound hn hr)
  have hp : h.Pivots f.pivot := factor_pivot_words s f fw hn _
  have run := RowSwaps.dlaswp_image h f.pivot hp b (fun _ _ _ _ _ => none) τ
  have he : (fun i j => b (RowSwaps.order (h.pairs f.pivot) i) j) =
      permute f.order fw b := by
    rw [helper_permutation s f fw hn (hbound hn hr)]
    cases fw <;> rfl
  rw [he] at run
  exact run

/-- The actual generated unblocked square factorization followed by DGETRS with the generated
DLASWP helper yields the entrywise residual bound on the original system (or its transpose).
The stored pivots, checked success status, physical factors and RHS are propagated across
the two calls. The arithmetic range concerns the executed factorization and triangular passes.
Only the individual triangular BLAS operations require external solve contracts. -/
theorem linked_solve_residual (f : Factorization n) (s : RightHandSides n r) (B : Rect n r)
    (prev : Option Value) (τ : Tape Value) (ext : Externals) (tri : TriKind → Rect n r → Rect n r)
    (η : TriKind → ℚ) (dom : TriKind → Rect n r → Prop) (u : ℚ) (hf : f.Valid u)
    (hs : f.finish.info = 0) (hB : s.Holds B) (hflag : (s.attach f f.buffers).ValidFlag)
    (hbound : n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange)
    (hc : TriCalls (s.attach f f.buffers) ext tri)
    (ht : TriangularContract f.finish.a η tri dom)
    (hr : SolveRange (s.attach f f.buffers).normal f.order tri dom B) :
    ∃ μ ν, factorSolve f s prev (linked τ ext) τ = some (μ,ν) ∧
      SolveOutput f u s B tri η μ ν :=
  factor_solve_residual f s B prev τ _ tri η dom u hf hs hB hflag
    (swaps_linked f s τ ext tri hbound hc) ht hr

/-- Standard-model specialization. The factorization uses unit roundoff `u`. On each
executed DTRSM call, a conventional triangular substitution trace with unit roundoff `v`
gives the coefficient $((1-v)^n)^{-1}-1$ independently on every RHS. -/
theorem substitution_solve_residual (f : Factorization n) (s : RightHandSides n r) (B : Rect n r)
    (prev : Option Value) (τ : Tape Value) (ext : Externals) (tri : TriKind → Rect n r → Rect n r)
    (u v : ℚ) (hf : f.Valid u) (hv : 0 ≤ v) (hv₁ : v < 1) (hs : f.finish.info = 0)
    (hB : s.Holds B) (hflag : (s.attach f f.buffers).ValidFlag)
    (hbound : n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange)
    (hc : TriCalls (s.attach f f.buffers) ext tri)
    (hr : SolveRange (s.attach f f.buffers).normal f.order tri
      (fun k b => SubstitutionColumns v (k.factor f.finish.a) b (tri k b)) B) :
    ∃ μ ν, factorSolve f s prev (linked τ ext) τ = some (μ,ν) ∧
      SolveOutput f u s B tri (fun _ => substitutionAllowance n v) μ ν :=
  linked_solve_residual f s B prev τ ext tri _ _ u hf hs hB hflag hbound hc
    (substitution_contract _ hv hv₁ tri) hr

/-- Joint realization using exact rational triangular solves on the physically returned LU
factors. The factorization may still be rounded; its error remains in the residual. -/
theorem realized_solve_residual (f : Factorization n) (s : RightHandSides n r) (B : Rect n r)
    (prev : Option Value) (τ : Tape Value) (u : ℚ) (hf : f.Valid u) (hs : f.finish.info = 0)
    (hB : s.Holds B) (hflag : (s.attach f f.buffers).ValidFlag)
    (hbound : n ≠ 0 → r ≠ 0 → (s.attach f f.buffers).IntegerRange) :
    let y := s.attach f f.buffers
    ∃ μ ν, factorSolve f s prev (linked τ (exactPhysical y)) τ = some (μ,ν) ∧
      SolveOutput f u s B (exactPass f.finish.a) (fun _ => 0) μ ν := by
  obtain ⟨hc, ht⟩ := exact_physical_calls f s
  exact linked_solve_residual f s B prev τ _ _ _ _ u hf hs hB hflag hbound hc ht (by
    simp [SolveRange])

end NLAlib.Fortran.Lu.Solve
