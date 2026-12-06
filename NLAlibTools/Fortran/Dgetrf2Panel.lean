/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dgetrf2Views
public import NLAlibTools.Blas.GemmBound

/-!
# Exact and rounded execution of the recursive DGETRF2 panel update

The subroutine starts this fragment after factoring the left panel and applying its pivots to
the right. On that physical input, the scalar triangular solve computes the horizontal panel.
The scalar matrix-product correction reads the newly solved values and updates the trailing
block. Both residuals refer to their respective blocks in the final caller memory.

## Main results

* `run_standard` proves a triangular residual and a componentwise Schur residual.
* `run_exact` proves the two exact block equations on the returned memory.
-/

@[expose] public section

namespace NLAlib.Fortran.Dgetrf2Panel

open Ops Lu Lu.Solve NLAlib.Blas
open scoped Matrix

variable {Op Tst : Type} [Has ScalarOp Op] {L : MatLayout}

/-- The actual horizontal panel produced by scalar forward substitution. -/
def Blocks.horizontal (B : Blocks L) (M : Machine ℚ) : Rect (width L) (L.cols - width L) :=
  Simple.action M .lower (lower B.factor) B.rhs

/-- Inputs to the arithmetic model are precisely the words used by each successive call.
The GEMM range applies to the newly computed horizontal panel. -/
structure InRange (M : Machine ℚ) (u : ℚ) (B : Blocks L) : Prop where
  /-- Local model for multiplication and subtraction in forward substitution. -/
  solve : Simple.InRange M u .lower (lower B.factor) B.rhs
  /-- Local model for dot products and final subtractions on a nonempty GEMM. -/
  update : ¬ (updateView L).empty → ScalarMatrix.UpdateRange M (↑) u (L.rows - width L)
    (width L) (L.cols - width L) (words B.left) (words (B.horizontal M)) (words B.trailing)

/-- A standard scalar model supplies both call-local hypotheses, including the GEMM range
for the already rounded horizontal panel. -/
theorem InRange.of_stdModel {M : Machine ℚ} {u : ℚ} (B : Blocks L)
    (hm : StdModel (u : ℝ) ((↑) : ℚ → ℝ) M) : InRange M u B := by
  have mul (a b : ℚ) : RoundWithin u (a*b) (M.mul a b) := by
    unfold RoundWithin
    exact_mod_cast hm.mul a b
  have sub (a b : ℚ) : RoundWithin u (a-b) (M.sub a b) := by
    unfold RoundWithin
    exact_mod_cast hm.sub a b
  constructor
  · intro j i hi
    refine ⟨fun l _ => ⟨mul _ _,sub _ _⟩,by intro h; contradiction⟩
  · exact fun _ => ScalarMatrix.UpdateRange.of_stdModel hm _ _ _ _ _ _

/-- Exact zero, product, sum and difference suffice for the two exact block equations.
The unit-triangular call executes no division. -/
theorem InRange.of_exact {M : Machine ℚ} (B : Blocks L) (hz : M.lit 0 = 0)
    (hm : ∀ a b, M.mul a b = a * b) (ha : ∀ a b, M.add a b = a + b)
    (hs : ∀ a b, M.sub a b = a - b) : InRange M 0 B := by
  constructor
  · intro j i hi
    refine ⟨fun l _ => ?_,by intro h; contradiction⟩
    simp [RoundWithin,hm,hs]
  · intro _
    rw [Rat.cast_zero]
    apply ScalarMatrix.UpdateRange.of_exact
    · simp [hz]
    · simp [hm]
    · simp [ha]
    · simp [hs]

/-- The precise returned-memory result; the two output blocks can be reused by another caller. -/
structure Output (L : MatLayout) (μ out : Mem ℚ)
    (X : Rect (width L) (L.cols - width L)) (Z : Rect (L.rows - width L) (L.cols - width L)) :
    Prop where
  /-- The backing array, every padding word and all other storage are framed. -/
  frame : μ.store.EqOff (changed L) out.store
  /-- The two scalar routines leave the tape position untouched. -/
  pos : out.pos = μ.pos
  /-- The stored upper right block is the computed horizontal panel. -/
  horizontal : Represents out (blockAt L 0 (width L) (width L) (L.cols - width L)) X
  /-- The stored lower right block is the corrected Schur complement. -/
  trailing : Represents out (blockAt L (width L) (width L) (L.rows - width L)
    (L.cols - width L)) Z

private theorem gemm_inputs {μ : Mem ℚ} {B : Blocks L} (h : PanelInputs L μ B)
    (X : Rect (width L) (L.cols - width L)) :
    let v := updateView L
    let ν := solved L μ X
    Gemm.Inputs v ν (words B.left) (words X) ∧
      ν.store.readView v.c.1 v.c.2 ⟨v.rows,some (v.cols,v.ldc)⟩ = some (words B.trailing) := by
  obtain ⟨ha,hb,hc⟩ := h.after_solve X
  have hl := (Store.length_eq_of_shape ((triangle L).writeRhs_shape codec μ X)).symm
  have hv : L.buf < (solved L μ X).store.length := by
    exact hl ▸ h.live
  refine ⟨⟨?_,?_,?_,(Nat.sub_le ..).trans h.stride⟩,?_⟩
  · intro a ha
    simp only [updateView,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact hv
  · simpa [updateView,blockAt,MatLayout.cell] using ha.read
  · simpa [updateView,blockAt,MatLayout.cell] using hb.read
  · exact hc.read

/-- The GEMM component of the numerical guarantee, measured against the computed upper-right
block. Both matrices of input magnitudes and every returned residual are entrywise. -/
def SchurError (u : ℚ) (B : Blocks L) (X : Rect (width L) (L.cols - width L))
    (Z : Rect (L.rows - width L) (L.cols - width L)) : Prop :=
  ∀ i j, |Z i j - (B.trailing - B.left * X) i j| ≤
    u * |B.trailing i j| + ((1+u)^(2*width L+1)-1) * (B.left.map abs * X.map abs) i j

/-- Execution from ordinary caller storage gives both the substitution residual and the
trailing-update residual. Only the elementary operations actually visited require finite
relative errors. A real recursive call reaches this site when both dimensions exceed one. -/
theorem run_standard (M : Machine ℚ) {I : Interp Op Tst ℚ} (hI : IsScalar M I)
    (τ : Tape ℚ) {μ : Mem ℚ} {B : Blocks L} (h : PanelInputs L μ B)
    {u : ℚ} (hu : 0 ≤ u) (hu₁ : u < 1) (hr : InRange M u B) :
    let X := B.horizontal M
    ∃ out Z, run M I τ L.buf L.off L.rows L.cols L.ld μ = some out ∧ Output L μ out X Z ∧
      TriangularError (substitutionAllowance (width L) u) (lower B.factor) B.rhs X ∧
        SchurError u B X Z := by
  let X := B.horizontal M
  let v := updateView L
  let ν := solved L μ X
  have ⟨hs,ht⟩ := Trsm.solveColumns_standard M (w := codec) (fun _ _ _ => id) h.solve_inputs
    hu hu₁ (by simp [Trsm.Mode.unit]) hr.solve
  have hg := gemm_inputs h X
  obtain ⟨out,ho,hf,hpos,ts,hts,he⟩ := Gemm.run_roundoff v (τ := τ) hI
    (show 0 ≤ (u : ℝ) by exact_mod_cast hu) hg.2 (fun _ => hg.1) hr.update
  let D := blockAt L (width L) (width L) (L.rows - width L) (L.cols - width L)
  let Z := (EntryCodec.scalar ℚ).matrix D.rows D.cols ts
  have hh := h.final_frame X (hf.mono (view_le_fp D))
  have hD : out.store.readView D.buf D.off ⟨D.rows,some (D.cols,D.ld)⟩ = some ts := hts
  have hz := Store.holdsMat_of_readView (L := D) hD
  refine ⟨out,Z,?_,⟨hh.1,hpos,hh.2,fun i j => ?_⟩,ht,fun i j => ?_⟩
  · rw [run_eq,hs]
    exact ho
  · simpa [Z,EntryCodec.matrix] using hz i i.isLt j j.isLt
  · have hij := he i j
    change |(Z i j : ℝ) - _| ≤ _ at hij
    dsimp only [v,updateView] at hij
    simp only [words,decodeMatrix,EntryCodec.matrix_packFinMatrix,Matrix.map_apply] at hij
    change |(Z i j : ℝ) - ((B.trailing i j : ℝ) -
      ∑ k, (B.left i k : ℝ) * (X k j : ℝ))| ≤ (u : ℝ) * |(B.trailing i j : ℝ)| +
        ((1+(u : ℝ))^(2*width L+1)-1) * ∑ k, |(B.left i k : ℝ)| * |(X k j : ℝ)| at hij
    dsimp only [Matrix.mul_apply,Matrix.map_apply,Matrix.sub_apply]
    exact_mod_cast hij

/-- With zero local rounding error the two stored blocks satisfy the exact triangular
system and Schur complement equations over the rational scalar words. -/
theorem run_exact (M : Machine ℚ) {I : Interp Op Tst ℚ} (hI : IsScalar M I)
    (τ : Tape ℚ) {μ : Mem ℚ} {B : Blocks L} (h : PanelInputs L μ B) (hr : InRange M 0 B) :
    let X := B.horizontal M
    ∃ out Z, run M I τ L.buf L.off L.rows L.cols L.ld μ = some out ∧ Output L μ out X Z ∧
      lower B.factor * X = B.rhs ∧ Z = B.trailing - B.left * X := by
  obtain ⟨out,Z,ho,hf,ht,he⟩ := run_standard M hI τ h (u := 0) le_rfl (by decide) hr
  refine ⟨out,Z,ho,hf,Matrix.ext fun i j => ?_,Matrix.ext fun i j => ?_⟩
  · have hij := ht i j
    symm
    simpa [substitutionAllowance,sub_eq_zero] using hij
  · simpa [sub_eq_zero] using he i j

end NLAlib.Fortran.Dgetrf2Panel
