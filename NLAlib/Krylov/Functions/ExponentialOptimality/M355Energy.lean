/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Functions.ExponentialOptimality.RealJacobiMaxFree

/-!
# Energy bounds for shifted Jacobi exponential errors

Compare the error energy in the leading block with the full Jacobi evolution.

## Main results

* `m355_norm_sq_le_of_energy`
* `dgkHeadLastFin`
-/

set_option maxHeartbeats 800000

open Filter MeasureTheory NormedSpace Polynomial
open scoped Topology Matrix MatrixOrder BigOperators

@[expose] public section

namespace NLAlib

/-- Integrated energy estimate for a dissipative equation with scalar rank-one forcing.
The pointwise coupling hypothesis is exactly what follows from
`h' ≥ β * ⟪r, z⟫ - ρ * h` and `0 ≤ h`. -/
theorem m355_norm_sq_le_of_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : H →L[ℝ] H) (r : ℝ → H) (z : H) (h q : ℝ → ℝ) {β ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hr : ∀ s : ℝ, HasDerivAt r (L (r s) + (β * h s) • z) s)
    (hr0 : r 0 = 0)
    (hL : ∀ s : ℝ, inner ℝ (r s) (L (r s)) ≤ 0)
    (hh : ∀ s : ℝ, HasDerivAt h (q s) s) (hq : Continuous q)
    (hh0 : h 0 = 0)
    (hcoupling : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      2 * β * inner ℝ (r s) z * h s ≤ 2 * h s * q s + 2 * ρ * h s ^ 2)
    (hsq : (∫ s : ℝ in (0 : ℝ)..1, h s ^ 2) ≤ h 1 ^ 2) :
    ‖r 1‖ ^ 2 ≤ (1 + 2 * ρ) * h 1 ^ 2 := by
  have hrcont : Continuous r := by
    apply continuous_iff_continuousAt.2
    intro s
    exact (hr s).differentiableAt.continuousAt
  have hhcont : Continuous h := by
    apply continuous_iff_continuousAt.2
    intro s
    exact (hh s).differentiableAt.continuousAt
  have hr'cont : Continuous (fun s => L (r s) + (β * h s) • z) := by
    fun_prop
  have henergy (s : ℝ) : HasDerivAt (fun u => ‖r u‖ ^ 2)
      (2 * inner ℝ (r s) (L (r s) + (β * h s) • z)) s :=
    (hr s).norm_sq
  have henergy_cont : Continuous
      (fun s => 2 * inner ℝ (r s) (L (r s) + (β * h s) • z)) := by
    fun_prop
  have hh_sq (s : ℝ) : HasDerivAt (fun u => h u ^ 2) (2 * h s * q s) s := by
    refine (((hh s).pow 2).congr_deriv ?_).congr_of_eventuallyEq ?_
    · norm_num
    · exact Filter.Eventually.of_forall (fun u => by simp)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      2 * inner ℝ (r s) (L (r s) + (β * h s) • z) ≤
        2 * h s * q s + 2 * ρ * h s ^ 2 := by
    intro s hs
    have henergy_le : 2 * inner ℝ (r s) (L (r s) + (β * h s) • z) ≤
        2 * β * inner ℝ (r s) z * h s := by
      rw [inner_add_right, real_inner_smul_right]
      have hLz := hL s
      nlinarith
    exact henergy_le.trans (hcoupling s hs)
  have hright_cont : Continuous (fun s => 2 * h s * q s + 2 * ρ * h s ^ 2) := by
    fun_prop
  have hint : (∫ s : ℝ in (0 : ℝ)..1,
      2 * inner ℝ (r s) (L (r s) + (β * h s) • z)) ≤
        ∫ s : ℝ in (0 : ℝ)..1, (2 * h s * q s + 2 * ρ * h s ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (henergy_cont.intervalIntegrable 0 1)
      (hright_cont.intervalIntegrable 0 1) hpoint
  have henergy_int : (∫ s : ℝ in (0 : ℝ)..1,
      2 * inner ℝ (r s) (L (r s) + (β * h s) • z)) = ‖r 1‖ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun s _hs => henergy s)
      (henergy_cont.intervalIntegrable 0 1)
    simpa only [hr0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] using hftc
  have hh_sq_cont : Continuous (fun s => 2 * h s * q s) := by fun_prop
  have hh_sq_int : (∫ s : ℝ in (0 : ℝ)..1, 2 * h s * q s) = h 1 ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun s _hs => hh_sq s)
      (hh_sq_cont.intervalIntegrable 0 1)
    simpa only [hh0, zero_pow (by norm_num : 2 ≠ 0), sub_zero] using hftc
  rw [henergy_int, intervalIntegral.integral_add, hh_sq_int,
    intervalIntegral.integral_const_mul] at hint
  · have hcoef : 0 ≤ (2 : ℝ) * ρ := mul_nonneg (by norm_num) hρ
    have hsq' := mul_le_mul_of_nonneg_left hsq hcoef
    nlinarith
  · exact hh_sq_cont.intervalIntegrable 0 1
  · exact (by fun_prop : Continuous (fun s => 2 * ρ * h s ^ 2)).intervalIntegrable 0 1

end NLAlib


namespace NLAlib

open NLAlib

/-- The last coordinate of a nonempty leading block. -/
def dgkHeadLastFin {k : ℕ} (hk : 0 < k) : Fin k := ⟨k - 1, by omega⟩

/-- The last leading-block coordinate is the predecessor of the cutoff. -/
theorem dgkCastLE_headLastFin {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    Fin.castLE hkn.le (dgkHeadLastFin hk) = dgkHeadLast hk hkn := by
  apply Fin.ext
  simp [dgkHeadLastFin, dgkHeadLast]

/-- Restriction of a tridiagonal action to the leading block is the compressed action
together with the single cutoff-interface term. -/
theorem dgk_tridiagonal_head_mulVec {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : NLAlib.IsTridiagonal J)
    (u : Fin n → ℝ) (i : Fin k) :
    (J *ᵥ u) (Fin.castLE hkn.le i) =
      ((J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) *ᵥ
        (fun q => u (Fin.castLE hkn.le q))) i +
      if i = dgkHeadLastFin hk then
        J (Fin.castLE hkn.le i) (dgkCutoff hk hkn) * u (dgkCutoff hk hkn) else 0 := by
  classical
  let f : Fin k → Fin n := Fin.castLE hkn.le
  let cut : Fin n := dgkCutoff hk hkn
  let inds : Finset (Fin n) := insert cut (Finset.univ.image f)
  have hcutval : (cut : ℕ) = k := by
    simp [cut, dgkCutoff, dgkTailIndex, dgkTailFirst]
  have hcut_image : cut ∉ Finset.univ.image f := by
    intro hc
    rw [Finset.mem_image] at hc
    obtain ⟨q, _hq, hqc⟩ := hc
    have hvals := congrArg Fin.val hqc
    simp only [f, Fin.val_castLE] at hvals
    rw [hcutval] at hvals
    omega
  have hout : ∀ l : Fin n, l ∉ inds → J (f i) l * u l = 0 := by
    intro l hl
    have hlc : l ≠ cut := by
      intro hlc
      apply hl
      simp only [inds, hlc, Finset.mem_insert, true_or]
    by_cases hlk : l.val < k
    · exfalso
      apply hl
      let q : Fin k := ⟨l.val, hlk⟩
      have hfq : f q = l := by apply Fin.ext; rfl
      simp only [inds, Finset.mem_insert]
      right
      rw [Finset.mem_image]
      exact ⟨q, Finset.mem_univ q, hfq⟩
    · have hzero : J (f i) l = 0 := by
        apply hJ
        left
        have hkl : k < l.val := by
          have hkle : k ≤ l.val := Nat.le_of_not_gt hlk
          have hne : l.val ≠ k := by
            intro heq
            apply hlc
            apply Fin.ext
            simpa only [hcutval] using heq
          omega
        simp only [f, Fin.val_castLE]
        omega
      rw [hzero, zero_mul]
  have hsum : (∑ l : Fin n, J (f i) l * u l) = J (f i) cut * u cut +
      ∑ q : Fin k, J (f i) (f q) * u (f q) := by
    have hsubset : inds ⊆ Finset.univ := Finset.subset_univ inds
    have hrestricted := Finset.sum_subset hsubset (fun l _hl hlinds => hout l hlinds)
    rw [← hrestricted]
    simp only [inds, Finset.sum_insert hcut_image]
    congr 1
    exact Finset.sum_image (fun a _ha b _hb hab => Fin.castLE_injective hkn.le hab)
  simp only [f, cut] at hsum
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [hsum]
  by_cases hi : i = dgkHeadLastFin hk
  · simp only [hi, if_pos]
    ring
  · have hzero : J (Fin.castLE hkn.le i) (dgkCutoff hk hkn) = 0 := by
      apply hJ
      left
      have hival : i.val ≠ k - 1 := by
        intro heq
        apply hi
        apply Fin.ext
        simpa only [dgkHeadLastFin] using heq
      simp [dgkCutoff, dgkTailIndex, dgkTailFirst]
      omega
    simp [hi, hzero]

/-- Exact leading-block ODE for a differentiable curve driven by a tridiagonal matrix. -/
theorem hasDerivAt_dgk_head_of_tridiagonal {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : NLAlib.IsTridiagonal J)
    (u : ℝ → Fin n → ℝ)
    (hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (J *ᵥ u s)) s) (s : ℝ) :
    HasDerivAt
      (fun r => WithLp.toLp 2 (fun i : Fin k => u r (Fin.castLE hkn.le i)))
      (toEuclideanCLMReal (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))
          (WithLp.toLp 2 (fun i : Fin k => u s (Fin.castLE hkn.le i))) +
        (J (Fin.castLE hkn.le (dgkHeadLastFin hk)) (dgkCutoff hk hkn) *
          u s (dgkCutoff hk hkn)) •
          (WithLp.toLp 2 (Pi.single (dgkHeadLastFin hk) (1 : ℝ)))) s := by
  have hu_ord : HasDerivAt u (J *ᵥ u s) s := by
    simpa only [WithLp.ofLp_toLp] using hasDerivAt_ofLp_two (hu s)
  have hhead_ord : HasDerivAt
      (fun r => fun i : Fin k => u r (Fin.castLE hkn.le i))
      (fun i : Fin k => (J *ᵥ u s) (Fin.castLE hkn.le i)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (hasDerivAt_pi.mp hu_ord) (Fin.castLE hkn.le i)
  have hhead := hasDerivAt_toLp_two hhead_ord
  have hderiv : WithLp.toLp 2 (fun i : Fin k => (J *ᵥ u s) (Fin.castLE hkn.le i)) =
      toEuclideanCLMReal (J.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))
          (WithLp.toLp 2 (fun i : Fin k => u s (Fin.castLE hkn.le i))) +
        (J (Fin.castLE hkn.le (dgkHeadLastFin hk)) (dgkCutoff hk hkn) *
          u s (dgkCutoff hk hkn)) •
          (WithLp.toLp 2 (Pi.single (dgkHeadLastFin hk) (1 : ℝ))) := by
    rw [toEuclideanCLMReal_toLp, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    funext i
    rw [dgk_tridiagonal_head_mulVec hk hkn hJ (u s) i]
    by_cases hi : i = dgkHeadLastFin hk
    · simp [Pi.single_apply, hi]
    · simp [Pi.single_apply, hi]
  exact hderiv ▸ hhead

end NLAlib


namespace NLAlib

open NLAlib

/-- The M3.5.5 energy estimate for a shifted real Jacobi curve.  The only hypothesis
about Lemma M3.5.4 is the final square-integral comparison. -/
theorem m355_shifted_head_norm_sq_le {k n : ℕ} [NeZero k] [NeZero n]
    (hk : 0 < k) (hkn : k < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hBh : B.IsHermitian) (hBtr : IsTridiagonal B)
    (hBoff : ∀ i j, i ≠ j → 0 ≤ B i j) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKnonpos : ∀ x : EuclideanSpace ℝ (Fin k),
      inner ℝ x (toEuclideanCLMReal
        (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) x) ≤ 0)
    (hu_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 ≤ dgkExpCurve B 0 s i)
    (hv_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      0 ≤ dgkExpCurve (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) 0 s i)
    (hβ : 0 ≤ B (dgkCutoff hk hkn) (dgkHeadLast hk hkn))
    (hdiag : -ρ ≤ B (dgkCutoff hk hkn) (dgkCutoff hk hkn))
    (hh_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dgkExpCurve B 0 s (dgkCutoff hk hkn))
    (hsq : (∫ s : ℝ in (0 : ℝ)..1, dgkExpCurve B 0 s (dgkCutoff hk hkn) ^ 2) ≤
      dgkExpCurve B 0 1 (dgkCutoff hk hkn) ^ 2) :
    ‖WithLp.toLp 2 (fun i : Fin k =>
      dgkExpCurve B 0 1 (Fin.castLE hkn.le i) -
        dgkExpCurve (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) 0 1 i)‖ ^ 2 ≤
      (1 + 2 * ρ) * dgkExpCurve B 0 1 (dgkCutoff hk hkn) ^ 2 := by
  let f : Fin k → Fin n := Fin.castLE hkn.le
  let K : Matrix (Fin k) (Fin k) ℝ := B.submatrix f f
  let u : ℝ → Fin n → ℝ := dgkExpCurve B 0
  let v : ℝ → Fin k → ℝ := dgkExpCurve K 0
  let cut : Fin n := dgkCutoff hk hkn
  let head : Fin n := dgkHeadLast hk hkn
  let last : Fin k := dgkHeadLastFin hk
  let β : ℝ := B cut head
  let r : ℝ → EuclideanSpace ℝ (Fin k) := fun s =>
    WithLp.toLp 2 (fun i : Fin k => u s (f i) - v s i)
  let z : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single last (1 : ℝ))
  let h : ℝ → ℝ := fun s => u s cut
  let q : ℝ → ℝ := fun s => (B *ᵥ u s) cut
  have hKh : K.IsHermitian := hBh.submatrix f
  have hu : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (u r))
      (WithLp.toLp 2 (B *ᵥ u s)) s := hasDerivAt_dgkExpCurve hBh 0
  have hv : ∀ s : ℝ, HasDerivAt (fun r => WithLp.toLp 2 (v r))
      (WithLp.toLp 2 (K *ᵥ v s)) s := hasDerivAt_dgkExpCurve hKh 0
  have hu_ord (s : ℝ) : HasDerivAt u (B *ᵥ u s) s := by
    simpa only [WithLp.ofLp_toLp] using hasDerivAt_ofLp_two (hu s)
  have hβsymm : B (f last) cut = β := by
    simpa only [β, f, last, cut, head, dgkCastLE_headLastFin hk hkn, star_trivial] using
      hBh.apply cut head
  have hr (s : ℝ) : HasDerivAt r (toEuclideanCLMReal K (r s) + (β * h s) • z) s := by
    have huhead_ord : HasDerivAt (fun s => fun i : Fin k => u s (f i))
        (K *ᵥ (fun i : Fin k => u s (f i)) +
          (B (f last) cut * h s) • Pi.single last (1 : ℝ)) s := by
      apply hasDerivAt_pi.mpr
      intro i
      have hi := (hasDerivAt_pi.mp (hu_ord s)) (f i)
      rw [dgk_tridiagonal_head_mulVec hk hkn hBtr (u s) i] at hi
      by_cases hil : i = last
      · simpa only [K, f, last, cut, h, hil, if_pos, Matrix.submatrix_apply,
          Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one] using hi
      · simpa only [K, f, last, cut, h, if_neg, Matrix.submatrix_apply, Pi.add_apply,
          Pi.smul_apply, Pi.single_apply, hil, ↓reduceIte, smul_eq_mul, mul_zero,
          add_zero] using hi
    have hv_ord : HasDerivAt v (K *ᵥ v s) s := by
      simpa only [WithLp.ofLp_toLp] using hasDerivAt_ofLp_two (hv s)
    have hd := hasDerivAt_toLp_two (huhead_ord.sub hv_ord)
    have hd' : HasDerivAt r
        (WithLp.toLp 2 ((K *ᵥ (fun i : Fin k => u s (f i)) +
          (B (f last) cut * h s) • Pi.single last (1 : ℝ)) - K *ᵥ v s)) s := by
      simpa only [r, Pi.sub_def] using hd
    apply hd'.congr_deriv
    change WithLp.toLp 2 ((K *ᵥ (fun i : Fin k => u s (f i)) +
        (B (f last) cut * h s) • Pi.single last (1 : ℝ)) - K *ᵥ v s) =
      toEuclideanCLMReal K (WithLp.toLp 2 ((fun i : Fin k => u s (f i)) - v s)) +
        (β * h s) • z
    rw [toEuclideanCLMReal_toLp, Matrix.mulVec_sub]
    simp only [z]
    rw [hβsymm, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    abel
  have hr0 : r 0 = 0 := by
    have hf0 (i : Fin k) : f i = 0 ↔ i = 0 := by
      constructor
      · intro hi
        apply Fin.ext
        have hval := congrArg Fin.val hi
        simpa only [f, Fin.val_castLE, Fin.val_zero] using hval
      · intro hi
        subst i
        apply Fin.ext
        rfl
    ext i
    simp [r, u, v, dgkExpCurve, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.one_apply, hf0 i]
  have hL : ∀ s : ℝ, inner ℝ (r s) (toEuclideanCLMReal K (r s)) ≤ 0 := by
    intro s
    exact hKnonpos (r s)
  have hh (s : ℝ) : HasDerivAt h (q s) s := by
    exact (hasDerivAt_pi.mp (hu_ord s)) cut
  have hu_cont : Continuous u := by
    apply continuous_iff_continuousAt.2
    intro s
    exact (hu_ord s).continuousAt
  have hq : Continuous q :=
    (continuous_apply cut).comp (continuous_fixed_mulVec B u hu_cont)
  have hh0 : h 0 = 0 := by
    apply dgkExpCurve_zero_apply_of_ne
    intro hz
    have hval := congrArg Fin.val hz
    simp [cut, dgkCutoff, dgkTailIndex, dgkTailFirst] at hval
    omega
  have hinner (s : ℝ) : inner ℝ (r s) z = u s head - v s last := by
    simp only [r, z, inner_sub_left, EuclideanSpace.inner_toLp_toLp, Pi.star_apply,
      star_trivial, single_dotProduct, one_mul]
    rw [show f last = head by
      simpa only [f, last, head] using dgkCastLE_headLastFin hk hkn]

  have hcoupling : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      2 * β * inner ℝ (r s) z * h s ≤ 2 * h s * q s + 2 * ρ * h s ^ 2 := by
    intro s hs
    let ti : Fin (n - k) → Fin n := dgkTailIndex hkn
    let first : Fin (n - k) := dgkTailFirst hkn
    have hcutfirst : ti first = cut := rfl
    have hrow : (B *ᵥ u s) cut =
        ((B.submatrix ti ti) *ᵥ (fun j => u s (ti j))) first + B cut head * u s head := by
      have ht := dgk_tridiagonal_tail_mulVec hk hkn hBtr (u s) first
      simpa only [ti, first, cut, head, if_pos, dgkCutoff] using ht
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase first,
        B cut (ti j) * u s (ti j) := by
      apply Finset.sum_nonneg
      intro j hj
      have hjfirst : j ≠ first := (Finset.mem_erase.mp hj).1
      have hji : ti j ≠ cut := by
        intro heq
        apply hjfirst
        exact dgkTailIndex_injective hkn (heq.trans hcutfirst.symm)
      have hoff : 0 ≤ B cut (ti j) := hBoff _ _ hji.symm
      exact mul_nonneg hoff (hu_nonneg s hs _)
    have hsplit : ((B.submatrix ti ti) *ᵥ (fun j => u s (ti j))) first =
        B cut cut * u s cut + ∑ j ∈ Finset.univ.erase first,
          B cut (ti j) * u s (ti j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ first)]
      simp only [hcutfirst]
      ring
    have hqlower : β * u s head - ρ * h s ≤ q s := by
      change β * u s head - ρ * h s ≤ (B *ᵥ u s) cut
      rw [hrow, hsplit]
      have hdiag' : -ρ ≤ B cut cut := hdiag
      have hh' : 0 ≤ h s := hh_nonneg s hs
      dsimp only [β, h]
      nlinarith [hrest, mul_nonneg hh' (show 0 ≤ B cut cut + ρ by linarith)]
    have hvhead : 0 ≤ v s last := hv_nonneg s hs last
    have hβ' : 0 ≤ β := hβ
    have hqlower_r : β * inner ℝ (r s) z - ρ * h s ≤ q s := by
      rw [hinner]
      have := mul_nonneg hβ' hvhead
      nlinarith
    have htwo : 0 ≤ (2 : ℝ) * h s := mul_nonneg (by norm_num) (hh_nonneg s hs)
    have hmul := mul_le_mul_of_nonneg_left hqlower_r htwo
    nlinarith
  have hmain := m355_norm_sq_le_of_energy (toEuclideanCLMReal K) r z h q hρ
    hr hr0 hL hh hq hh0 hcoupling hsq
  simpa only [r, h] using hmain

end NLAlib


namespace NLAlib

/-- Monotonicity on the unit interval gives the square-integral input for M3.5.5. -/
theorem m355_integral_sq_le_of_nonneg_mono {h : ℝ → ℝ} (hc : Continuous h)
    (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h s)
    (hmono : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ≤ h 1) :
    (∫ s : ℝ in (0 : ℝ)..1, h s ^ 2) ≤ h 1 ^ 2 := by
  have hconst : Continuous (fun _s : ℝ => h 1 ^ 2) := continuous_const
  have hmono_sq : ∀ s ∈ Set.Icc (0 : ℝ) 1, h s ^ 2 ≤ h 1 ^ 2 := by
    intro s hs
    exact pow_le_pow_left₀ (hnonneg s hs) (hmono s hs) 2
  calc
    (∫ s : ℝ in (0 : ℝ)..1, h s ^ 2) ≤ ∫ _s : ℝ in (0 : ℝ)..1, h 1 ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous (fun s => h s ^ 2)).intervalIntegrable 0 1)
        (hconst.intervalIntegrable 0 1) hmono_sq
    _ = h 1 ^ 2 := by simp

open NLAlib

/-- Euclidean Pythagoras for the cutoff coordinates used in the Jacobi head/tail split. -/
theorem m355_norm_toLp_sq_eq_head_add_tail {k n : ℕ} (hkn : k < n) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 =
      ‖WithLp.toLp 2 (fun i : Fin k => x (Fin.castLE hkn.le i))‖ ^ 2 +
      ‖WithLp.toLp 2 (fun i : Fin (n - k) => x (dgkTailIndex hkn i))‖ ^ 2 := by
  let f : Fin k → Fin n := Fin.castLE hkn.le
  let ti : Fin (n - k) → Fin n := dgkTailIndex hkn
  let sh : Finset (Fin n) := Finset.univ.image f
  let st : Finset (Fin n) := Finset.univ.image ti
  have hdisj : Disjoint sh st := by
    apply Finset.disjoint_left.2
    intro i hi hjt
    simp only [sh, Finset.mem_image] at hi
    simp only [st, Finset.mem_image] at hjt
    obtain ⟨a, _ha, rfl⟩ := hi
    obtain ⟨b, _hb, hab⟩ := hjt
    have hval := congrArg Fin.val hab
    simp only [f, ti, Fin.val_castLE, dgkTailIndex] at hval
    omega
  have hunion : sh ∪ st = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases hi : i.val < k
    · apply Finset.mem_union.mpr
      left
      let a : Fin k := ⟨i.val, hi⟩
      apply Finset.mem_image.mpr
      exact ⟨a, Finset.mem_univ a, Fin.ext rfl⟩
    · apply Finset.mem_union.mpr
      right
      let b : Fin (n - k) := ⟨i.val - k, by omega⟩
      apply Finset.mem_image.mpr
      refine ⟨b, Finset.mem_univ b, ?_⟩
      apply Fin.ext
      simp only [ti, b, dgkTailIndex]
      omega
  rw [EuclideanSpace.norm_toLp_sq_eq_sum_sq, EuclideanSpace.norm_toLp_sq_eq_sum_sq,
    EuclideanSpace.norm_toLp_sq_eq_sum_sq]
  symm
  calc
    (∑ a : Fin k, x (f a) ^ 2) + ∑ b : Fin (n - k), x (ti b) ^ 2 =
        (∑ i ∈ sh, x i ^ 2) + ∑ i ∈ st, x i ^ 2 := by
      dsimp only [sh, st]
      rw [Finset.sum_image (fun a _ha b _hb hab => Fin.castLE_injective hkn.le hab),
        Finset.sum_image (fun a _ha b _hb hab => dgkTailIndex_injective hkn hab)]
    _ = ∑ i ∈ sh ∪ st, x i ^ 2 := (Finset.sum_union hdisj).symm
    _ = ∑ i : Fin n, x i ^ 2 := by rw [hunion]

end NLAlib


namespace NLAlib

open NLAlib

/-- Add the tail energy to a proved M3.5.5 head estimate. -/
theorem m355_full_norm_sq_le_of_head {k n : ℕ} [NeZero k] [NeZero n]
    (hk : 0 < k) (hkn : k < n) {B : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hhead : ‖WithLp.toLp 2 (fun i : Fin k =>
      dgkExpCurve B 0 1 (Fin.castLE hkn.le i) -
        dgkExpCurve (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) 0 1 i)‖ ^ 2 ≤
      (1 + 2 * ρ) * dgkExpCurve B 0 1 (dgkCutoff hk hkn) ^ 2) :
    ‖WithLp.toLp 2 (dgkExpCurve B 0 1 - dgkExpCurve
        (zeroExtendMatrix (Fin.castLE hkn.le)
          (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))) 0 1)‖ ^ 2 ≤
      (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖ ^ 2 := by
  let f : Fin k → Fin n := Fin.castLE hkn.le
  let ti : Fin (n - k) → Fin n := dgkTailIndex hkn
  let K : Matrix (Fin k) (Fin k) ℝ := B.submatrix f f
  let u : Fin n → ℝ := dgkExpCurve B 0 1
  let v : Fin n → ℝ := dgkExpCurve (zeroExtendMatrix f K) 0 1
  let w : Fin n → ℝ := u - v
  have hheadvec : (fun i : Fin k => w (f i)) = fun i : Fin k =>
      dgkExpCurve B 0 1 (Fin.castLE hkn.le i) -
        dgkExpCurve (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) 0 1 i := by
    funext i
    simp only [w, u, v, Pi.sub_apply, f, K]
    rw [dgkExpCurve_zeroExtend_apply_castLE hkn.le B 1 i]
  have htailvec : (fun i : Fin (n - k) => w (ti i)) = fun i : Fin (n - k) =>
      dgkExpCurve B 0 1 (dgkTailIndex hkn i) := by
    funext i
    have hi : ti i ∉ Set.range f := by
      rintro ⟨a, ha⟩
      have hval := congrArg Fin.val ha
      simp only [ti, f, dgkTailIndex, Fin.val_castLE] at hval
      omega
    simp only [w, u, v, Pi.sub_apply, ti, f, K]
    rw [show dgkExpCurve (zeroExtendMatrix (Fin.castLE hkn.le)
        (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))) 0 1
          (dgkTailIndex hkn i) = 0 by
      exact dgkExpCurve_zeroExtend_eq_zero_of_not_range hkn.le
        (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)) hi 1]
    ring
  have hcutval : dgkCutoff hk hkn = ti (dgkTailFirst hkn) := rfl
  have hcut_sq : dgkExpCurve B 0 1 (dgkCutoff hk hkn) ^ 2 ≤
      ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖ ^ 2 := by
    rw [EuclideanSpace.norm_toLp_sq_eq_sum_sq, hcutval]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (dgkExpCurve B 0 1 (ti j)))
      (Finset.mem_univ (dgkTailFirst hkn))
  have hsplit := m355_norm_toLp_sq_eq_head_add_tail hkn w
  rw [hheadvec, htailvec] at hsplit
  change ‖WithLp.toLp 2 w‖ ^ 2 ≤ _
  rw [hsplit]
  have hcoef : 0 ≤ (1 : ℝ) + 2 * ρ := by linarith
  have hcut_mul := mul_le_mul_of_nonneg_left hcut_sq hcoef
  nlinarith [hhead, hcut_mul]

/-- The tail of the unit-time exponential is bounded by the degree `k - 1` defect. -/
theorem m355_tail_norm_le_polyDefectNat {k n : ℕ} [NeZero k] [NeZero n]
    (hkn : k < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hBh : B.IsHermitian) (hBtr : IsTridiagonal B) :
    ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
      dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖ ≤
      polyDefectNat B (Pi.single 0 1) Real.exp (k - 1) := by
  let ti : Fin (n - k) → Fin n := dgkTailIndex hkn
  let tail : Fin n → ℝ := Function.extend ti
    (fun i : Fin (n - k) => dgkExpCurve B 0 1 (ti i)) 0
  have hnorm_tail : ‖WithLp.toLp 2 tail‖ = ‖WithLp.toLp 2
      (fun i : Fin (n - k) => dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖ := by
    exact EuclideanSpace.norm_toLp_extend_zero (dgkTailIndex_injective hkn) _
  rw [← hnorm_tail]
  apply le_polyDefectNat
  intro p hp
  apply norm_toLp_le_of_eq_tail (m := k) tail _
  · intro i hi
    apply Function.extend_apply' _ _ _
    intro hir
    obtain ⟨j, hj⟩ := hir
    have hval := congrArg Fin.val hj
    simp only [ti, dgkTailIndex] at hval
    omega
  · intro i hi
    let j : Fin (n - k) := ⟨i.val - k, by omega⟩
    have hij : ti j = i := by
      apply Fin.ext
      simp only [ti, j, dgkTailIndex]
      omega
    rw [← hij]
    change Function.extend ti (fun j : Fin (n - k) => dgkExpCurve B 0 1 (ti j)) 0 (ti j) = _
    rw [(dgkTailIndex_injective hkn).extend_apply]
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.sub_apply]
    have hp0 : Polynomial.aeval B p (ti j) 0 = 0 := by
      have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hkm : k - 1 < k := Nat.sub_lt hk0 (by norm_num)
      have hdeg : p.natDegree < k + j.val :=
        hp.trans_lt (hkm.trans_le (Nat.le_add_right k j.val))
      exact hBtr.aeval_apply_zero_eq_zero (i := ti j) (q := p) hdeg
    rw [hp0, sub_zero]
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      congrFun (dgkExpCurve_one_eq_cfc hBh 0) (ti j)

/-- Take square roots after the M3.5.5 head/tail squared estimate. -/
theorem m355_norm_le_sqrt_of_full_norm_sq_le {k n : ℕ} [NeZero k] [NeZero n]
    (hk : 0 < k) (hkn : k < n) {B : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfull : ‖WithLp.toLp 2 (dgkExpCurve B 0 1 - dgkExpCurve
        (zeroExtendMatrix (Fin.castLE hkn.le)
          (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))) 0 1)‖ ^ 2 ≤
      (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖ ^ 2) :
    ‖WithLp.toLp 2 (dgkExpCurve B 0 1 - dgkExpCurve
        (zeroExtendMatrix (Fin.castLE hkn.le)
          (B.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le))) 0 1)‖ ≤
      Real.sqrt (2 + 2 * ρ) * ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
        dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖ := by
  let E := ‖WithLp.toLp 2 (fun i : Fin (n - k) =>
    dgkExpCurve B 0 1 (dgkTailIndex hkn i))‖
  have hE : 0 ≤ E := norm_nonneg _
  have hcoef : 0 ≤ (2 : ℝ) + 2 * ρ := by linarith
  have hs := (Real.le_sqrt (norm_nonneg _) (mul_nonneg hcoef (sq_nonneg E))).mpr hfull
  rwa [Real.sqrt_mul hcoef, Real.sqrt_sq hE] at hs

end NLAlib
