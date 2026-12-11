/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.NonnegExp
public import NLAlib.Krylov.Functions.ExponentialOptimality.GrowingDuhamel
public import NLAlib.Krylov.Functions.ExponentialOptimality.ErrorTailFallback
public import NLAlib.Krylov.Functions.ExponentialOptimality.MatchingDefect

/-!
# Max-free exponential-factor estimate for nonnegative Jacobi matrices

## Main results

* `zeroExtendMatrix_pow_eq_zero_of_mem_range`
* `exp_smul_zeroExtendMatrix_eq_zero_of_mem_range`
-/

@[expose] public section

open Filter MeasureTheory NormedSpace
open scoped Topology Matrix Matrix.Norms.L2Operator BigOperators

namespace NLAlib

open NLAlib

variable {k n : ℕ} [NeZero n] [NeZero k]

/-- Powers of a zero-extended matrix vanish outside its row support when the column is
in the embedded block. -/
theorem zeroExtendMatrix_pow_eq_zero_of_mem_range
    {m : Type*} [Fintype m] [DecidableEq m] [DecidableEq (Fin n)]
    (f : m → Fin n) (hf : Function.Injective f) (A : Matrix m m ℝ)
    {j : Fin n} (hj : j ∈ Set.range f) {i : Fin n} (hi : i ∉ Set.range f) (q : ℕ) :
    (zeroExtendMatrix f A ^ q) i j = 0 := by
  cases q with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      apply if_neg
      intro hij
      subst j
      exact hi hj
  | succ q =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _hl
      rw [zeroExtendMatrix_eq_zero_left f A hi, zero_mul]

/-- The same support statement for a real scalar multiple of the matrix exponential. -/
theorem exp_smul_zeroExtendMatrix_eq_zero_of_mem_range
    {m : Type*} [Fintype m] [DecidableEq m] [DecidableEq (Fin n)]
    (f : m → Fin n) (hf : Function.Injective f) (A : Matrix m m ℝ)
    {j : Fin n} (hj : j ∈ Set.range f) {i : Fin n} (hi : i ∉ Set.range f) (s : ℝ) :
    exp (s • zeroExtendMatrix f A) i j = 0 := by
  rw [← zeroExtendMatrix_smul f hf]
  rw [← (hasSum_exp_apply (zeroExtendMatrix f (s • A)) i j).tsum_eq]
  simp only [zeroExtendMatrix_pow_eq_zero_of_mem_range f hf (s • A) hj hi, mul_zero,
    tsum_zero]

variable {J : Matrix (Fin n) (Fin n) ℝ}

/-- Exponential curves of a zero-extended principal block vanish outside that block. -/
theorem dgkExpCurve_zeroExtend_eq_zero_of_not_range
    (hkn : k ≤ n) (A : Matrix (Fin k) (Fin k) ℝ)
    {i : Fin n} (hi : i ∉ Set.range (Fin.castLE hkn)) (s : ℝ) :
    dgkExpCurve (zeroExtendMatrix (Fin.castLE hkn) A) 0 s i = 0 := by
  let j0 : Fin k := 0
  have hj0 : (0 : Fin n) = Fin.castLE hkn j0 := by
    apply Fin.ext
    simp [j0]
  rw [dgkExpCurve, Matrix.mulVec_single_one, Matrix.col_apply, hj0]
  exact exp_smul_zeroExtendMatrix_eq_zero_of_mem_range (Fin.castLE hkn)
    (Fin.castLE_injective hkn) A ⟨j0, hj0.symm⟩ hi s

/-- On the embedded block, a zero-extended exponential curve is the principal-block
exponential curve. -/
theorem dgkExpCurve_zeroExtend_apply_castLE (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (a : Fin k) :
    dgkExpCurve (zeroExtendMatrix (Fin.castLE hkn)
      (J.submatrix (Fin.castLE hkn) (Fin.castLE hkn))) 0 s (Fin.castLE hkn a) =
    dgkExpCurve (J.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) 0 s a := by
  let j0 : Fin k := 0
  have hj0 : (0 : Fin n) = Fin.castLE hkn j0 := by
    apply Fin.ext
    simp [j0]
  simp only [dgkExpCurve, Matrix.mulVec_single_one, Matrix.col_apply, hj0]
  rw [← zeroExtendMatrix_smul (Fin.castLE hkn) (Fin.castLE_injective hkn)]
  exact exp_zeroExtendMatrix_apply (Fin.castLE hkn) (Fin.castLE_injective hkn)
    (s • J.submatrix (Fin.castLE hkn) (Fin.castLE hkn)) a j0

end NLAlib


namespace NLAlib

/-- Removing a leading principal block leaves only the interface forcing on the
zero-extended exponential orbit. -/
theorem sub_zeroExtend_mulVec_exp_eq_single
    {k n : ℕ} [NeZero k] [NeZero n] (hk : 0 < k) (hkn : k < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : NLAlib.IsTridiagonal J) (s : ℝ) :
    let f := Fin.castLE hkn.le
    let K := J.submatrix f f
    let F := zeroExtendMatrix f K
    let cut := dgkCutoff hk hkn
    let head := dgkHeadLast hk hkn
    (J - F) *ᵥ dgkExpCurve F 0 s =
      (J cut head * dgkExpCurve F 0 s head) • Pi.single cut (1 : ℝ) := by
  classical
  dsimp only
  let f := Fin.castLE hkn.le
  let K := J.submatrix f f
  let F := zeroExtendMatrix f K
  let cut := dgkCutoff hk hkn
  let head := dgkHeadLast hk hkn
  let v : Fin n → ℝ := dgkExpCurve F 0 s
  have hf : Function.Injective f := Fin.castLE_injective hkn.le
  have hcutval : (cut : ℕ) = k := by
    simp [cut, dgkCutoff, dgkTailIndex, dgkTailFirst]
  have hheadval : (head : ℕ) = k - 1 := by
    simp [head, dgkHeadLast]
  have hcutnot : cut ∉ Set.range f := by
    rintro ⟨a, ha⟩
    have hval := congrArg Fin.val ha
    simp only [f, Fin.val_castLE] at hval
    rw [hcutval] at hval
    omega
  have hvout (j : Fin n) (hj : j ∉ Set.range f) : v j = 0 := by
    exact dgkExpCurve_zeroExtend_eq_zero_of_not_range hkn.le K hj s
  have hterm (i j : Fin n) :
      (J i j - F i j) * v j =
        if i = cut ∧ j = head then J i j * v j else 0 := by
    by_cases hj : j ∈ Set.range f
    · obtain ⟨b, rfl⟩ := hj
      by_cases hi : i ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hi
        have hac : f a ≠ cut := fun h => hcutnot ⟨a, h⟩
        simp [F, K, zeroExtendMatrix_apply f hf, hac]
      · by_cases hc : i = cut ∧ f b = head
        · rcases hc with ⟨rfl, hfb⟩
          simp [F, zeroExtendMatrix_eq_zero_left f K hi, hfb]
        · have hJzero : J i (f b) = 0 := by
            apply hJ
            have hival : k ≤ (i : ℕ) := by
              by_contra hlt
              apply hi
              exact ⟨⟨(i : ℕ), by omega⟩, by apply Fin.ext; simp [f]⟩
            by_cases hic : i = cut
            · have hbne : f b ≠ head := fun h => hc ⟨hic, h⟩
              have hbval := congrArg Fin.val (show f b = f b from rfl)
              have hbk : (b : ℕ) ≠ k - 1 := by
                intro hb
                apply hbne
                apply Fin.ext
                simp only [f, Fin.val_castLE, hheadval]
                exact hb
              simp only [f, Fin.val_castLE]
              omega
            · have hine : i ≠ cut := hic
              have hik : i ≠ k := by
                intro hik
                apply hine
                apply Fin.ext
                simpa only [hcutval] using hik
              simp only [f, Fin.val_castLE]
              omega
          simp [F, zeroExtendMatrix_eq_zero_left f K hi, hJzero, hc]
    · have hv : v j = 0 := hvout j hj
      simp [hv]
  change (J - F) *ᵥ v = (J cut head * v head) • Pi.single cut (1 : ℝ)
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  simp_rw [hterm]
  by_cases hi : i = cut
  · subst i
    simp
  · simp [hi]

end NLAlib


namespace NLAlib

open NLAlib

variable {k n : ℕ} [NeZero k] [NeZero n]

/-- Real zero extension preserves symmetry. -/
theorem zeroExtendMatrix_isHermitian {k n : ℕ} (hkn : k ≤ n)
    {K : Matrix (Fin k) (Fin k) ℝ} (hK : K.IsHermitian) :
    (zeroExtendMatrix (Fin.castLE hkn) K).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  by_cases hi : i ∈ Set.range (Fin.castLE hkn)
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range (Fin.castLE hkn)
    · obtain ⟨b, rfl⟩ := hj
      simp only [zeroExtendMatrix_apply (Fin.castLE hkn) (Fin.castLE_injective hkn)]
      simpa only [star_trivial] using hK.apply a b
    · rw [zeroExtendMatrix_eq_zero_left (Fin.castLE hkn) K hj,
        zeroExtendMatrix_eq_zero_right (Fin.castLE hkn) (Fin.castLE_injective hkn) K _ hj]
  · rw [zeroExtendMatrix_eq_zero_right (Fin.castLE hkn) (Fin.castLE_injective hkn) K _ hi,
      zeroExtendMatrix_eq_zero_left (Fin.castLE hkn) K hi]

/-- Real zero extension preserves entrywise nonnegativity. -/
theorem zeroExtendMatrix_nonneg {k n : ℕ} (hkn : k ≤ n)
    {K : Matrix (Fin k) (Fin k) ℝ} (hK : ∀ a b, 0 ≤ K a b) (i j : Fin n) :
    0 ≤ zeroExtendMatrix (Fin.castLE hkn) K i j := by
  classical
  by_cases hi : i ∈ Set.range (Fin.castLE hkn)
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range (Fin.castLE hkn)
    · obtain ⟨b, rfl⟩ := hj
      rw [zeroExtendMatrix_apply (Fin.castLE hkn) (Fin.castLE_injective hkn)]
      exact hK a b
    · rw [zeroExtendMatrix_eq_zero_right (Fin.castLE hkn) (Fin.castLE_injective hkn) K _ hj]
  · rw [zeroExtendMatrix_eq_zero_left (Fin.castLE hkn) K hi]

/-- The full-minus-block exponential error has its exact single-interface growing-Duhamel
bound. -/
theorem norm_exp_sub_zeroExtend_le_integral
    {k n : ℕ} [NeZero k] [NeZero n] (hk : 0 < k) (hkn : k < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJh : J.IsHermitian)
    (hJ : NLAlib.IsTridiagonal J) (hJnonneg : ∀ i j, 0 ≤ J i j)
    {ρ : ℝ} (hρ : specNorm J ≤ ρ) :
    let f := Fin.castLE hkn.le
    let K := J.submatrix f f
    let F := zeroExtendMatrix f K
    let cut := dgkCutoff hk hkn
    let head := dgkHeadLast hk hkn
    ‖WithLp.toLp 2 (dgkExpCurve J 0 1 - dgkExpCurve F 0 1)‖ ≤
      J cut head * ∫ s : ℝ in (0 : ℝ)..1,
        Real.exp ((1 - s) * ρ) * dgkExpCurve F 0 s head := by
  classical
  dsimp only
  let f := Fin.castLE hkn.le
  let K := J.submatrix f f
  let F := zeroExtendMatrix f K
  let cut := dgkCutoff hk hkn
  let head := dgkHeadLast hk hkn
  let u : ℝ → Fin n → ℝ := dgkExpCurve J 0
  let v : ℝ → Fin n → ℝ := dgkExpCurve F 0
  let a : ℝ → ℝ := fun s => v s head
  let β : ℝ := J cut head
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s => WithLp.toLp 2 (u s - v s)
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single cut (1 : ℝ))
  have hKh : K.IsHermitian := hJh.submatrix f
  have hFh : F.IsHermitian := zeroExtendMatrix_isHermitian hkn.le hKh
  have hKnonneg : ∀ a b, 0 ≤ K a b := fun a b => hJnonneg _ _
  have hFnonneg : ∀ i j, 0 ≤ F i j := zeroExtendMatrix_nonneg hkn.le hKnonneg
  have hβ : 0 ≤ β := hJnonneg _ _
  have hz : ‖z‖ = 1 := by simp [z, PiLp.toLp_single, PiLp.norm_single]
  have ha : Continuous a := dgkExpCurve_continuous_apply hFh 0 head
  have ha0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a s := by
    intro s hs
    exact exp_smul_mulVec_single_nonneg hFnonneg hs.1 0 head
  have hy (s : ℝ) : HasDerivAt y (toEuclideanCLMReal J (y s) + (β * a s) • z) s := by
    have hu := hasDerivAt_dgkExpCurve hJh 0 s
    have hv := hasDerivAt_dgkExpCurve hFh 0 s
    have hsub := hu.sub hv
    have hinterface := sub_zeroExtend_mulVec_exp_eq_single hk hkn hJ s
    change (J - F) *ᵥ v s = (β * a s) • Pi.single cut (1 : ℝ) at hinterface
    have hvec : J *ᵥ (u s - v s) + (β * a s) • Pi.single cut (1 : ℝ) =
        J *ᵥ u s - F *ᵥ v s := by
      rw [← hinterface]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]
      abel
    convert hsub using 1 <;> try rfl
    simp only [y, z, toEuclideanCLMReal_toLp, WithLp.toLp_sub]
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add, ← WithLp.toLp_sub]
    exact congrArg (WithLp.toLp 2) hvec
  have hy0 : y 0 = 0 := by
    ext i
    simp [y, u, v, dgkExpCurve, Matrix.col_apply, Matrix.one_apply]
  have hmain := hJh.norm_le_integral_exp_of_hasDerivAt_mulVec_rankOne hρ y a z
    hy ha ha0 hz hy0 hβ zero_le_one
  simpa only [y, u, v, a, β] using hmain

end NLAlib
