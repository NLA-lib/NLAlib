/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.ExpCalculusCore
public import NLAlib.ForMathlib.LinearAlgebra.Matrix.PosDef

/-!
# Entrywise positivity for real symmetric matrix exponentials

Power-series, order, semigroup, and positive-system integral lemmas used by the
max-free DGK98 exponential estimate.  The matrix norm is only scaffolding for the
ordinary matrix exponential; all substantive conclusions are entrywise.

## Main results

* `matrix_mul_nonneg`
* `matrix_pow_nonneg`
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
open NormedSpace (exp)

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Entrywise-nonnegative matrices have entrywise-nonnegative products. -/
theorem matrix_mul_nonneg {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : n) :
    0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

/-- Every power of an entrywise-nonnegative real matrix is entrywise nonnegative. -/
theorem matrix_pow_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (m : ℕ) (i j : n), 0 ≤ (A ^ m) i j := by
  intro m
  induction m with
  | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ m ih =>
      intro i j
      rw [pow_succ]
      exact matrix_mul_nonneg ih hA i j

/-- The matrix exponential has a convergent entrywise power series. -/
theorem hasSum_exp_apply (A : Matrix n n ℝ) (i j : n) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (A ^ m) i j) (exp A i j) := by
  have hc : Continuous (fun M : Matrix n n ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map
    (Matrix.entryAddMonoidHom ℝ i j) hc
  simpa only [Function.comp_def, Matrix.entryAddMonoidHom_apply, Matrix.smul_apply,
    smul_eq_mul] using h

/-- The exponential of an entrywise-nonnegative real matrix is entrywise nonnegative. -/
theorem exp_nonneg_apply {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (i j : n) :
    0 ≤ exp A i j := by
  exact (hasSum_exp_apply A i j).nonneg fun m =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (matrix_pow_nonneg hA m i j)

/-- A nonnegative-time exponential of an entrywise-nonnegative matrix is entrywise
nonnegative. -/
theorem exp_smul_nonneg_apply {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s : ℝ} (hs : 0 ≤ s) (i j : n) : 0 ≤ exp (s • A) i j := by
  apply exp_nonneg_apply (fun i j => ?_) i j
  exact mul_nonneg hs (hA i j)

/-- Entrywise monotonicity of the exponential in its nonnegative time parameter. -/
theorem exp_smul_apply_le_exp_smul_apply {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : n) :
    exp (s • A) i j ≤ exp (t • A) i j := by
  let f := fun m : ℕ => (m.factorial : ℝ)⁻¹ * ((s • A) ^ m) i j
  let g := fun m : ℕ => (m.factorial : ℝ)⁻¹ * ((t • A) ^ m) i j
  have hf : HasSum f (exp (s • A) i j) := hasSum_exp_apply (s • A) i j
  have hg : HasSum g (exp (t • A) i j) := hasSum_exp_apply (t • A) i j
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  apply hf.summable.tsum_le_tsum (fun m => ?_) hg.summable
  dsimp [f, g]
  rw [smul_pow, smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hpow : s ^ m ≤ t ^ m := pow_le_pow_left₀ hs hst m
  have hA0 := matrix_pow_nonneg hA m i j
  have hc : 0 ≤ (m.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hA0) hc

/-- Every coordinate of `s ↦ exp(sJ)e₀` is nonnegative and nondecreasing for `s ≥ 0`
when `J` is entrywise nonnegative. -/
theorem exp_smul_mulVec_single_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s : ℝ} (hs : 0 ≤ s) (j i : n) : 0 ≤ (exp (s • A) *ᵥ Pi.single j 1) i := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  exact exp_smul_nonneg_apply hA hs i j

/-- Monotonicity of a coordinate of `s ↦ exp(sJ)e₀`. -/
theorem exp_smul_mulVec_single_apply_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (j i : n) :
    (exp (s • A) *ᵥ Pi.single j 1) i ≤ (exp (t • A) *ᵥ Pi.single j 1) i := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply]
  exact exp_smul_apply_le_exp_smul_apply hA hs hst i j

end NLAlib

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

/-- A PSD matrix has diagonal at least one after applying a nonnegative-time exponential. -/
theorem one_le_exp_smul_diag {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (i : n) : 1 ≤ exp (s • A) i i := by
  have hsA : (s • A).PosSemidef := hA.smul hs
  have hle : (1 : Matrix n n ℝ) ≤ exp (s • A) := by
    calc
      (1 : Matrix n n ℝ) ≤ 1 + s • A :=
        le_add_of_nonneg_right (Matrix.nonneg_iff_posSemidef.mpr hsA)
      _ ≤ exp (s • A) := hsA.isHermitian.one_add_le_exp
  have hd := (Matrix.le_iff.mp hle).diag_nonneg (i := i)
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] using hd

/-- The exponential of a real symmetric matrix is positive semidefinite, with the scalar
multiple written explicitly. -/
theorem posSemidef_exp_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (s : ℝ) :
    (exp (s • A)).PosSemidef := by
  have hsA : (s • A).IsHermitian := hA.smul (IsSelfAdjoint.all s)
  exact hsA.posDef_exp.posSemidef

/-- PSD Cauchy--Schwarz for entries of a real symmetric matrix exponential. -/
theorem exp_smul_apply_sq_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (s : ℝ) (i j : n) :
    (exp (s • A) i j) ^ 2 ≤ exp (s • A) i i * exp (s • A) j j := by
  have h := (posSemidef_exp_smul hA s).norm_apply_sq_le i j
  simpa only [Real.norm_eq_abs, sq_abs, RCLike.re_to_real] using h

/-- The exponential semigroup law for scalar multiples of a real matrix. -/
theorem exp_add_smul_matrix (A : Matrix n n ℝ) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl A).smul_left s).smul_right t)

/-- Entrywise semigroup identity. -/
theorem exp_add_smul_apply (A : Matrix n n ℝ) (s t : ℝ) (i j : n) :
    exp ((s + t) • A) i j = ∑ l, exp (s • A) i l * exp (t • A) l j := by
  rw [exp_add_smul_matrix, Matrix.mul_apply]

/-- One term of a semigroup product is bounded by the corresponding entry of the full
exponential when the generator and both times are nonnegative. -/
theorem exp_mul_term_le_exp_add_apply {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i l j : n) :
    exp (s • A) i l * exp (t • A) l j ≤ exp ((s + t) • A) i j := by
  rw [exp_add_smul_apply]
  exact Finset.single_le_sum
    (fun q _ => mul_nonneg (exp_smul_nonneg_apply hA hs i q)
      (exp_smul_nonneg_apply hA ht q j)) (Finset.mem_univ l)

/-- The diagonal semigroup lower bound `exp(sA)ᵢₗ exp(tA)ₗᵢ ≤ exp((s+t)A)ᵢᵢ`. -/
theorem exp_mul_rev_term_le_exp_add_diag {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i l : n) :
    exp (s • A) i l * exp (t • A) l i ≤ exp ((s + t) • A) i i :=
  exp_mul_term_le_exp_add_apply hA hs ht i l i

end NLAlib

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

omit [DecidableEq n] in
/-- Entrywise comparison of products of nonnegative matrices. -/
theorem matrix_mul_apply_le_mul_apply {A B C D : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j)
    (hAB : ∀ i j, A i j ≤ B i j) (hCD : ∀ i j, C i j ≤ D i j) (i j : n) :
    (A * C) i j ≤ (B * D) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun q _ =>
    mul_le_mul (hAB i q) (hCD q j) (hC q j) (hB i q)

/-- Powers preserve entrywise order between nonnegative matrices. -/
theorem matrix_pow_apply_le_pow_apply {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, A i j ≤ B i j) (m : ℕ) (i j : n) :
    (A ^ m) i j ≤ (B ^ m) i j := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, pow_succ]
      exact matrix_mul_apply_le_mul_apply (matrix_pow_nonneg hB m) hA ih hAB i j

/-- Exponentials preserve entrywise order between nonnegative matrices. -/
theorem exp_apply_le_exp_apply {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, A i j ≤ B i j) (i j : n) :
    exp A i j ≤ exp B i j := by
  let f := fun m : ℕ => (m.factorial : ℝ)⁻¹ * (A ^ m) i j
  let g := fun m : ℕ => (m.factorial : ℝ)⁻¹ * (B ^ m) i j
  have hf : HasSum f (exp A i j) := hasSum_exp_apply A i j
  have hg : HasSum g (exp B i j) := hasSum_exp_apply B i j
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  apply hf.summable.tsum_le_tsum (fun m => ?_) hg.summable
  exact mul_le_mul_of_nonneg_left (matrix_pow_apply_le_pow_apply hA hB hAB m i j)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Nonnegative-time scalar exponentials also respect entrywise matrix domination. -/
theorem exp_smul_apply_le_of_apply_le {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, A i j ≤ B i j) {s : ℝ} (hs : 0 ≤ s) (i j : n) :
    exp (s • A) i j ≤ exp (s • B) i j := by
  apply exp_apply_le_exp_apply (fun i j => mul_nonneg hs (hA i j))
    (fun i j => mul_nonneg hs (hB i j)) (fun i j => ?_) i j
  exact mul_le_mul_of_nonneg_left (hAB i j) hs

end NLAlib

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

/-- The functional-calculus exponential and the ordinary real matrix exponential agree
for a real symmetric matrix and a real time parameter. -/
theorem cfc_exp_eq_exp_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (s : ℝ) :
    cfc (fun x : ℝ => Real.exp (s * x)) A = exp (s • A) := by
  rw [← hA.exp_cfc (fun x : ℝ => s * x), cfc_const_mul_id s A hA.isSelfAdjoint]

/-- CFC form of nonnegative-time entry positivity. -/
theorem cfc_exp_nonneg_apply {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hA0 : ∀ i j, 0 ≤ A i j) {s : ℝ} (hs : 0 ≤ s) (i j : n) :
    0 ≤ cfc (fun x : ℝ => Real.exp (s * x)) A i j := by
  rw [cfc_exp_eq_exp_smul hA]
  exact exp_smul_nonneg_apply hA0 hs i j

/-- CFC form of nonnegative-time entry monotonicity. -/
theorem cfc_exp_apply_mono {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hA0 : ∀ i j, 0 ≤ A i j) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : n) :
    cfc (fun x : ℝ => Real.exp (s * x)) A i j ≤
      cfc (fun x : ℝ => Real.exp (t * x)) A i j := by
  rw [cfc_exp_eq_exp_smul hA, cfc_exp_eq_exp_smul hA]
  exact exp_smul_apply_le_exp_smul_apply hA0 hs hst i j

/-- CFC form of the diagonal lower bound. -/
theorem one_le_cfc_exp_diag {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (i : n) :
    1 ≤ cfc (fun x : ℝ => Real.exp (s * x)) A i i := by
  rw [cfc_exp_eq_exp_smul hA.isHermitian]
  exact one_le_exp_smul_diag hA hs i

/-- CFC form of PSD entrywise Cauchy--Schwarz. -/
theorem cfc_exp_apply_sq_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (s : ℝ) (i j : n) :
    (cfc (fun x : ℝ => Real.exp (s * x)) A i j) ^ 2 ≤
      cfc (fun x : ℝ => Real.exp (s * x)) A i i *
        cfc (fun x : ℝ => Real.exp (s * x)) A j j := by
  rw [cfc_exp_eq_exp_smul hA]
  exact exp_smul_apply_sq_le hA s i j

end NLAlib

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

/-- Propagator entries up to time one are bounded entrywise by their time-one values. -/
theorem exp_smul_apply_le_exp_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i j : n) :
    exp (s • A) i j ≤ exp A i j := by
  simpa only [one_smul] using exp_smul_apply_le_exp_smul_apply hA hs0 hs1 i j

/-- The diagonal semigroup lower bound over the unit time interval. -/
theorem exp_one_sub_mul_exp_term_le_exp_one_diag {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (i l : n) :
    exp ((1 - s) • A) i l * exp (s • A) l i ≤ exp A i i := by
  have h := exp_mul_rev_term_le_exp_add_diag hA (sub_nonneg.mpr hs1) hs0 i l
  simpa only [sub_add_cancel, one_smul] using h

/-- CFC form of the semigroup one-summand estimate. -/
theorem cfc_exp_mul_term_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hA0 : ∀ i j, 0 ≤ A i j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i l j : n) :
    cfc (fun x : ℝ => Real.exp (s * x)) A i l *
        cfc (fun x : ℝ => Real.exp (t * x)) A l j ≤
      cfc (fun x : ℝ => Real.exp ((s + t) * x)) A i j := by
  rw [cfc_exp_eq_exp_smul hA, cfc_exp_eq_exp_smul hA, cfc_exp_eq_exp_smul hA]
  exact exp_mul_term_le_exp_add_apply hA0 hs ht i l j

end NLAlib

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

private noncomputable local instance : NormedAlgebra ℚ (Matrix n n ℝ) :=
  .restrictScalars ℚ ℝ _

/-- An entrywise positive-system Duhamel integral is nonnegative.  This scalar-entry form
avoids any finite-dimensional integral commuting argument in applications. -/
theorem integral_exp_dotProduct_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (g : n → ℝ → ℝ) (hg : ∀ j s, s ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g j s) (i : n) :
    0 ≤ ∫ s in (0 : ℝ)..1, ∑ j, exp ((1 - s) • A) i j * g j s := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (exp_smul_nonneg_apply hA (sub_nonneg.mpr hs.2) i j) (hg j s hs)

/-- Dropping the propagator diagonal (which is at least one) from a nonnegative forcing
integral gives a lower bound.  This is the entrywise comparison used for the first tail
coordinate. -/
theorem integral_le_integral_exp_diag_mul {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g s) (i : n) :
    (∫ s in (0 : ℝ)..1, g s) ≤
      ∫ s in (0 : ℝ)..1, exp ((1 - s) • A) i i * g s := by
  have hd : Continuous (fun s : ℝ => exp ((1 - s) • A) i i) := by fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable 0 1)
    ((hd.mul hg).intervalIntegrable 0 1)
  intro s hs
  have hdiag := one_le_exp_smul_diag hA (sub_nonneg.mpr hs.2) i
  simpa only [Pi.mul_apply, one_mul] using mul_le_mul_of_nonneg_right hdiag (hg0 s hs)

end NLAlib

namespace NLAlib

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
open scoped Matrix.Norms.L2Operator

/-- Zero-extension of a square matrix along an embedding of its index type. -/
noncomputable def zeroExtendMatrix (f : m → n) (A : Matrix m m ℝ) : Matrix n n ℝ :=
  Function.extend f (fun a => Function.extend f (A a) 0) 0

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
@[simp] theorem zeroExtendMatrix_apply (f : m → n) (hf : Function.Injective f)
    (A : Matrix m m ℝ) (a b : m) : zeroExtendMatrix f A (f a) (f b) = A a b := by
  simp [zeroExtendMatrix, hf.extend_apply]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem zeroExtendMatrix_eq_zero_left (f : m → n) (A : Matrix m m ℝ) {i : n}
    (hi : i ∉ Set.range f) (j : n) : zeroExtendMatrix f A i j = 0 := by
  rw [zeroExtendMatrix, Function.extend_apply' _ _ _ hi]
  rfl

omit [Fintype n] [DecidableEq m] in
theorem zeroExtendMatrix_eq_zero_right (f : m → n) (hf : Function.Injective f)
    (A : Matrix m m ℝ) (i : n) {j : n}
    (hj : j ∉ Set.range f) : zeroExtendMatrix f A i j = 0 := by
  by_cases hi : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hi
    simp [zeroExtendMatrix, hf.extend_apply, Function.extend_apply' _ _ _ hj]
  · exact zeroExtendMatrix_eq_zero_left f A hi j

omit [DecidableEq m] in
/-- Multiplication in a zero-extended principal block. -/
theorem zeroExtendMatrix_mul_apply (f : m → n) (hf : Function.Injective f)
    (A B : Matrix m m ℝ) (a b : m) :
    (zeroExtendMatrix f A * zeroExtendMatrix f B) (f a) (f b) = (A * B) a b := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf (fun c => A a c * B c b)
    (fun l => zeroExtendMatrix f A (f a) l * zeroExtendMatrix f B l (f b))
    (fun l hl => ?_) (fun c => ?_)).symm
  · rw [zeroExtendMatrix_eq_zero_right f hf A _ hl, zero_mul]
  · rw [zeroExtendMatrix_apply f hf, zeroExtendMatrix_apply f hf]

/-- Powers in a zero-extended principal block. -/
theorem zeroExtendMatrix_pow_apply (f : m → n) (hf : Function.Injective f)
    (A : Matrix m m ℝ) (q : ℕ) (a b : m) :
    (zeroExtendMatrix f A ^ q) (f a) (f b) = (A ^ q) a b := by
  induction q generalizing b with
  | zero => simp [Matrix.one_apply, hf.eq_iff]
  | succ q ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine (Fintype.sum_of_injective f hf (fun c => (A ^ q) a c * A c b)
        (fun l => (zeroExtendMatrix f A ^ q) (f a) l * zeroExtendMatrix f A l (f b))
        (fun l hl => ?_) (fun c => ?_)).symm
      · rw [zeroExtendMatrix_eq_zero_left f A hl, mul_zero]
      · rw [zeroExtendMatrix_apply f hf, ih]

/-- The exponential of a zero-extended principal block, restricted to that block. -/
theorem exp_zeroExtendMatrix_apply (f : m → n) (hf : Function.Injective f)
    (A : Matrix m m ℝ) (a b : m) :
    exp (zeroExtendMatrix f A) (f a) (f b) = exp A a b := by
  rw [← (hasSum_exp_apply (zeroExtendMatrix f A) (f a) (f b)).tsum_eq,
    ← (hasSum_exp_apply A a b).tsum_eq]
  apply tsum_congr
  intro q
  rw [zeroExtendMatrix_pow_apply f hf]

omit [Fintype n] [DecidableEq m] in
/-- A nonnegative ambient matrix dominates the zero-extension of any entrywise smaller
principal block. -/
theorem zeroExtendMatrix_apply_le {f : m → n} (hf : Function.Injective f)
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ a b, A a b ≤ B (f a) (f b)) (i j : n) :
    zeroExtendMatrix f A i j ≤ B i j := by
  by_cases hi : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range f
    · obtain ⟨b, rfl⟩ := hj
      rw [zeroExtendMatrix_apply f hf]
      exact hAB a b
    · rw [zeroExtendMatrix_eq_zero_right f hf A _ hj]
      exact hB _ _
  · rw [zeroExtendMatrix_eq_zero_left f A hi]
    exact hB _ _

omit [Fintype n] [DecidableEq m] in
/-- Zero-extension commutes with real scalar multiplication. -/
theorem zeroExtendMatrix_smul (f : m → n) (hf : Function.Injective f)
    (s : ℝ) (A : Matrix m m ℝ) :
    zeroExtendMatrix f (s • A) = s • zeroExtendMatrix f A := by
  funext i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range f
    · obtain ⟨b, rfl⟩ := hj
      simp only [zeroExtendMatrix_apply f hf, Matrix.smul_apply]
    · rw [zeroExtendMatrix_eq_zero_right f hf (s • A) _ hj, Matrix.smul_apply,
        zeroExtendMatrix_eq_zero_right f hf A _ hj, smul_zero]
  · rw [zeroExtendMatrix_eq_zero_left f _ hi, Matrix.smul_apply,
      zeroExtendMatrix_eq_zero_left f _ hi, smul_zero]

/-- Exponential domination for a nonnegative principal block zero-extended into a larger
nonnegative generator. -/
theorem exp_submatrix_le_exp_of_zeroExtend {f : m → n} (hf : Function.Injective f)
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : ∀ a b, 0 ≤ A a b) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ a b, A a b ≤ B (f a) (f b)) {s : ℝ} (hs : 0 ≤ s) (a b : m) :
    exp (s • A) a b ≤ exp (s • B) (f a) (f b) := by
  have hpad : ∀ i j, 0 ≤ zeroExtendMatrix f A i j := by
    intro i j
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hi
      by_cases hj : j ∈ Set.range f
      · obtain ⟨b, rfl⟩ := hj
        rw [zeroExtendMatrix_apply f hf]
        exact hA a b
      · rw [zeroExtendMatrix_eq_zero_right f hf A _ hj]
    · rw [zeroExtendMatrix_eq_zero_left f A hi]
  have hle : ∀ i j, zeroExtendMatrix f A i j ≤ B i j :=
    zeroExtendMatrix_apply_le hf hB hAB
  rw [← exp_zeroExtendMatrix_apply f hf (s • A) a b, zeroExtendMatrix_smul f hf]
  exact exp_smul_apply_le_of_apply_le hpad hB hle hs (f a) (f b)

end NLAlib
