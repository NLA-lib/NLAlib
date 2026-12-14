/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Regression.ExtendedKaczmarz
public import NLAlib.Ops.Routine
public import NLAlib.Ops.Logic.RoutineIntro
public import NLAlib.Ops.RoutineSyntax
public import NLAlib.Ops.Logic.RCLikeBlas

/-!
# An exact extended Kaczmarz step on supplied directions

The caller supplies the conjugate of the selected row, the selected column, the scalar
$b_i$ and both state vectors. The row index $i$ addresses the incoming correction.
Saving $b_i-z_i$ before either update lets the routine overwrite the correction first
while following `NLAlib.extendedKaczmarzStep`. Both projections use the existing exact
Hermitian dot product, scalar subtraction and division, and vector update contracts.
The exact scalar machine uses field division, so zero divided by zero is zero.

## Main definitions

* `NLAlib.ExtendedKaczmarz.projectRoutine` applies one affine projection in place.
* `NLAlib.ExtendedKaczmarz.stepRoutine` composes the correction and solution projections.

## Main results

* `NLAlib.ExtendedKaczmarz.stepRoutine_meets` proves the two reported vector updates.
* `NLAlib.ExtendedKaczmarz.post_stepSpec_iff` identifies them with the mathematical step.
* `NLAlib.ExtendedKaczmarz.extendedKaczmarzStep_fst_of_row_eq_zero` and
  `NLAlib.ExtendedKaczmarz.extendedKaczmarzStep_snd_of_row_eq_zero` cover zero directions.
-/

@[expose] public section

namespace NLAlib.ExtendedKaczmarz

open Ops
open scoped Matrix

variable {𝕜 Op Tst : Type} [RCLike 𝕜] [Has ScalarOp Op] [Has Blas1Op Op]
  {I : Interp Op Tst 𝕜}

/-- Project the vector in place using a Hermitian direction and a target.
The scratch cells store the numerator and denominator of the multiplier. -/
def projectRoutine : Routine Op Tst :=
    routine% [n] (a : n, b : 1, x : n) → (x, unreported t : 1, unreported s : 1)
    one variable {
  call (Has.inj Blas1Op.dot) [n] (a, x) → (t);
  call (Has.inj Blas1Op.dot) [n] (a, a) → (s);
  call (Has.inj ScalarOp.sub) [] (b, t) → (t);
  call (Has.inj ScalarOp.div) [] (t, s) → (t);
  call (Has.inj Blas1Op.axpy) [n] (t, a, x) → (x)
}

/-- The block representing $\mathbf{x}+
((b-\mathbf{a}^{\mathsf{H}}\mathbf{x})/(\mathbf{a}^{\mathsf{H}}\mathbf{a}))\mathbf{a}$.
The exact scalar model leaves the vector unchanged for a zero direction. -/
def projection (n : ℕ) (a : List 𝕜) (b : 𝕜) (x : List 𝕜) : List 𝕜 :=
  List.ofFn fun i : Fin n =>
    x.getD i 0 + ((b - RCLikeBlas.dot n a x) / RCLikeBlas.dot n a a) * a.getD i 0

/-- The reported vector is the affine projection of the input. -/
def projectSpec : Routine.Spec 𝕜 :=
  spec% [n] (a, [b], x) → (y) ensures y = projection n a b x

/-- Two Hermitian products give the current pairing and squared norm. The scalar quotient
and the in-place vector update give the projection for every input direction. -/
theorem projectRoutine_meets (hS : IsScalar RCLikeBlas.machine I) (hB : RCLikeBlas.IsExact I) :
    (projectRoutine (Op := Op) (Tst := Tst)).Meets I projectSpec := by
  routine_intro [n] (a, b, x, t, s) reads (as, bs, xs)
  obtain ⟨c, hc, rfl⟩ := Store.readBlock_one_eq_some.mp hbs
  step (hB .dot) as μ₁ hf₁ ⟨hp₁, v, hv, hv'⟩
  case hadm =>
    simp only [RCLikeBlas.admissible, List.headD_cons]
    exact ⟨by disjoint, by disjoint⟩
  step (hB .dot) as μ₂ hf₂ ⟨hp₂, w, hw, hw'⟩
  case hadm =>
    simp only [RCLikeBlas.admissible, List.headD_cons]
    exact ⟨by disjoint, by disjoint⟩
  step (hS .sub) as μ₃ hf₃ ⟨hp₃, f, hf, rfl⟩
  step (hS .div) as μ₄ hf₄ ⟨hp₄, g, hg, rfl⟩
  step (hB .axpy) as μ₅ hf₅ ⟨hp₅, y, hy, hy'⟩
  case hdom => simp [BlockFn.rel, RCLikeBlas.functions]
  case hadm =>
    simp only [RCLikeBlas.admissible, List.headD_cons]
    exact ⟨by disjoint, Or.inl (by disjoint), Or.inr trivial⟩
  simp only [RCLikeBlas.functions, Nat.add_zero] at hp₁ hp₂ hp₅
  routine_exit
  simp only [RCLikeBlas.functions, List.headD_cons, Option.some.injEq, List.cons.injEq,
    and_true] at hv' hw' hy'
  subst v w y
  rfl

/-- Compute the corrected datum with the old correction, update the correction in place,
then apply the row step with the saved datum. -/
def stepRoutine : Routine Op Tst :=
    routine% [m, n, i] (a : n, c : m, b : 1, x : n, z : m) →
      (x, z, unreported d : 1, unreported o : 1, unreported t : 1, unreported s : 1)
    one variable {
  call (Has.inj ScalarOp.sub) [] (b, z[i]) → (d);
  call (Has.inj (ScalarOp.lit 0)) [] () → (o);
  run (projectRoutine (Op := Op) (Tst := Tst)) [m] (c, o, z, t, s);
  run (projectRoutine (Op := Op) (Tst := Tst)) [n] (a, d, x, t, s)
}

/-- The correction uses target zero, and the solution uses the incoming correction. -/
def stepSpec : Routine.Spec 𝕜 :=
  spec% [m, n, i] (a, c, [b], x, z) → (x', z') requires i < m ensures
    x' = projection n a (b - z.getD i 0) x ∧ z' = projection m c 0 z

/-- The two projections run in order using exact scalar and Hermitian vector operations. -/
theorem stepRoutine_meets (hS : IsScalar RCLikeBlas.machine I) (hB : RCLikeBlas.IsExact I) :
    (stepRoutine (Op := Op) (Tst := Tst)).Meets I stepSpec := by
  routine_intro [m, n, i] (a, c, b, x, z, d, o, t, s) reads (as, cs, bs, xs, zs) memory μ
  obtain ⟨u, hu, rfl⟩ := Store.readBlock_one_eq_some.mp hbs
  change i < m at hpre
  have hzi := Store.get_of_readBlock hzs (j := i) hpre 0
  step (hS .sub) as μ₁ hf₁ ⟨hp₁, v, hv, rfl⟩
  step (hS (.lit 0)) as μ₂ hf₂ ⟨hp₂, w, hw, rfl⟩
  have hproj := projectRoutine_meets hS hB
  call hproj [m] (c, o, z, t, s) as μ₃ hf₃ hp₃ (zs') hpostz
  call hproj [n] (a, d, x, t, s) as μ₄ hf₄ hp₄ (xs') hpostx
  routine_exit
  exact ⟨hpostx, by simpa [projectSpec, RCLikeBlas.machine] using hpostz⟩

variable {m n : ℕ}

private theorem projection_ofFn (r x : Fin n → 𝕜) (b : 𝕜) :
    projection n (List.ofFn (star r)) b (List.ofFn x) =
      List.ofFn (x + ((b - r ⬝ᵥ x) / ((‖WithLp.toLp 2 r‖ ^ 2 : ℝ) : 𝕜)) • star r) := by
  have hd : RCLikeBlas.dot n (List.ofFn (star r)) (List.ofFn (star r)) =
      ((‖WithLp.toLp 2 r‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLikeBlas.dot_ofFn, ← EuclideanSpace.star_dotProduct_self_eq_coe_norm_sq]
    simp [dotProduct, mul_comm]
  simp [projection, hd, RCLikeBlas.dot_ofFn, List.getD_eq_getElem?_getD, dotProduct]
  rfl

/-- On the selected row and column, the reported blocks are the two components of
$\mathsf{extendedKaczmarzStep}(\mathbf{A},\mathbf{b},(i,j),(\mathbf{x},\mathbf{z}))$.
The first direction is the conjugated row and the second is the column. -/
theorem post_stepSpec_iff (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (i : Fin m) (j : Fin n) (x : Fin n → 𝕜) (z : Fin m → 𝕜) (τ : Tape 𝕜) (xs zs : List 𝕜) :
    stepSpec.post [m, n, i.val] τ
      [List.ofFn (star (A i)), List.ofFn (star (Aᴴ j)), [b i], List.ofFn x, List.ofFn z]
      [xs, zs] ↔
      xs = List.ofFn (extendedKaczmarzStep A b (i, j) (x, z)).1 ∧
      zs = List.ofFn (extendedKaczmarzStep A b (i, j) (x, z)).2 := by
  have hzi : (List.ofFn z).getD i.val 0 = z i := by simp [List.getD_eq_getElem?_getD]
  dsimp only [stepSpec]
  rw [hzi, projection_ofFn, projection_ofFn]
  rfl

/-- A zero row leaves the solution unchanged for every corrected datum. -/
theorem extendedKaczmarzStep_fst_of_row_eq_zero (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : Fin m → 𝕜) (i : Fin m) (j : Fin n) (x : Fin n → 𝕜) (z : Fin m → 𝕜)
    (h : A i = 0) :
    (extendedKaczmarzStep A b (i, j) (x, z)).1 = x := by
  simp [extendedKaczmarzStep, h]

/-- A zero column leaves the correction unchanged. -/
theorem extendedKaczmarzStep_snd_of_row_eq_zero (A : Matrix (Fin m) (Fin n) 𝕜)
    (b : Fin m → 𝕜) (i : Fin m) (j : Fin n) (x : Fin n → 𝕜) (z : Fin m → 𝕜)
    (h : Aᴴ j = 0) :
    (extendedKaczmarzStep A b (i, j) (x, z)).2 = z := by
  simp [extendedKaczmarzStep, h]

end NLAlib.ExtendedKaczmarz
