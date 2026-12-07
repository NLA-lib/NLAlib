/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.NewtonStability
public import NLAlib.Ops.Catalog.Scalar
public import NLAlib.Matrix.FinitePrecision.TriangularSolve

/-!
# Rounded matrix-sign projector in spectral subdivision

The QR factor of a well-conditioned stored Newton iterate remains nonsingular at sufficiently
small roundoff. This puts the checked triangular solve inside its success domain. The right
solve against the identity and multiplication by the stored adjoint give the computed inverse.

## Main results

* `NLAlib.SpectralSubdivision.inverseStep_kernel_accuracy` derives success and an inverse
  error bound from the input scale and the three native kernel contracts.
* `NLAlib.SpectralSubdivision.exists_signProjector_of_kernel_bounds` proves that every solve
  in the capped iteration succeeds and bounds the final projector on stored words.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

private theorem qr_factor_inverse_bound {m : ℕ} (Y V R : Matrix (Fin m) (Fin m) ℂ)
    {H q : ℝ} (hH : 1 ≤ H) (hq : 0 ≤ q) (hsmall : q * H ^ 2 ≤ 1 / 8)
    (hY : IsUnit Y) (hYnorm : specNorm Y ≤ H) (hYi : specNorm Y⁻¹ ≤ H)
    (hV : HasOrthonormalCols V) (hR : specNorm (Y - V * R) ≤ q * H) :
    IsUnit R ∧ specNorm R ≤ 2 * H ∧ specNorm R⁻¹ ≤ 2 * H := by
  let E := V * R - Y
  have hE : specNorm E ≤ q * H := by simpa only [E, specNorm_sub_comm (V * R)] using hR
  have hprod : specNorm (Y⁻¹ * E) ≤ 1 / 8 := (specNorm_mul_le _ _).trans
    ((mul_le_mul hYi hE (specNorm_nonneg _) (by linarith)).trans (by nlinarith))
  have hid : Y + E = V * R := by dsimp [E]; abel
  have hVR := isUnit_add_of_specNorm_inv_mul_lt_one hY (hprod.trans_lt (by norm_num))
  rw [hid] at hVR
  have hVstar : IsUnit Vᴴ := ⟨⟨Vᴴ, V, hV.conjTranspose_mul_self, hV.mul_conjTranspose_self⟩, rfl⟩
  have hvR : Vᴴ * (V * R) = R := by
    rw [← Matrix.mul_assoc, hV.conjTranspose_mul_self, Matrix.one_mul]
  have huR : IsUnit R := hvR ▸ hVstar.mul hVR
  have hq1 : q ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ H ^ 2 by nlinarith) hq]
  refine ⟨huR, ?_, ?_⟩
  · calc
      specNorm R = specNorm (V * R) := (hV.specNorm_mul_left _).symm
      _ = specNorm (Y + E) := by rw [hid]
      _ ≤ _ := (specNorm_add_le _ _).trans (add_le_add hYnorm hE)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hq1 (by linarith : 0 ≤ H)]
  · have hbound := specNorm_inv_add_le hY (hprod.trans_lt (by norm_num))
    rw [hid] at hbound
    have hunit : (V * R)⁻¹ * V = R⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, hV.inv_eq, hV.conjTranspose_mul_self,
        Matrix.mul_one]
    rw [← hunit, hV.specNorm_mul_right]
    refine hbound.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith only [hYi, hH, mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ H)]

/-- For a stored matrix whose norm and inverse norm are at most $H\ge1$, set $q=\mu(m)u$.
If $qH^2\le 1/8$ and the exponent range covers $16H$, the QR, checked right triangular solve
and multiplication in `inverseStep` return a successful flag and a decoded inverse within
$49qH^3$ in spectral norm. The identity and the copied conjugate transpose decode exactly.
[Colbrook2026, Section 3], for the native right-solve implementation. -/
theorem inverseStep_kernel_accuracy {K E : Type} (dec : E → ℂ) (ok : K → Prop)
    {m : ℕ} {u Ω H : ℝ} {μ : ℕ → ℝ} {qr : QRMap E} {mm : MatMulMap E}
    {trsm : Ops.RightUpperSolve K E} (hqr : IsQRErr dec u 0 Ω μ qr)
    (htr : IsTrsmErr dec ok u 0 Ω μ trsm) (hmul : IsMatMulErr dec u 0 Ω μ mm)
    (Y I Qh : Matrix (Fin m) (Fin m) E) (hI : I.map dec = 1)
    (hadj : Qh.map dec = ((qr Y).1.map dec)ᴴ) (hH : 1 ≤ H)
    (hY : IsUnit (Y.map dec)) (hYnorm : specNorm (Y.map dec) ≤ H)
    (hYi : specNorm (Y.map dec)⁻¹ ≤ H) (hq : 0 ≤ μ m * u)
    (hsmall : (μ m * u) * H ^ 2 ≤ 1 / 8) (hΩ : 16 * H ≤ Ω) :
    ∃ X flag, trsm (qr Y).2 I = some (X, flag) ∧ ok flag ∧
      specNorm ((mm X Qh).map dec - (Y.map dec)⁻¹) ≤ 49 * (μ m * u) * H ^ 3 := by
  let q := μ m * u
  let R := (qr Y).2.map dec
  have h0 : 0 ≤ H := by linarith
  have hq1 : q ≤ 1 := by
    dsimp [q]
    nlinarith only [hsmall, mul_le_mul_of_nonneg_left (show 1 ≤ H ^ 2 by nlinarith) hq]
  obtain ⟨ht, V, hV, hVQ, he⟩ := hqr Y (hYnorm.trans (by linarith))
  simp only [max_self, max_eq_left (specNorm_nonneg _)] at he hVQ
  have hQR := he.trans (mul_le_mul_of_nonneg_left hYnorm hq)
  obtain ⟨hR, hRn, hRi⟩ := qr_factor_inverse_bound _ V R hH hq hsmall hY hYnorm hYi hV hQR
  have hRc : q * specNorm R * specNorm R⁻¹ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hRn hq) hRi (specNorm_nonneg _) (by positivity)).trans
      (by nlinarith only [hsmall])
  obtain ⟨X, flag, hret, hok, hres⟩ := htr (qr Y).2 I
    (isUpperTrapezoidal_iff_isUpperTriangular.mp ht) hR (by
      rw [hI, add_zero]
      exact max_le (hRn.trans (by linarith)) (max_le (specNorm_one_le.trans (by linarith))
        ((mul_le_mul_of_nonneg_right specNorm_one_le (specNorm_nonneg _)).trans (by
          rw [one_mul]; exact hRi.trans (by linarith))))) (by simpa only [max_self] using hRc)
  rw [hI, max_self, add_zero] at hres
  let Z := X.map dec
  have hr : specNorm (Z * R - 1) ≤ q * (specNorm Z * specNorm R + 1) :=
    hres.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl specNorm_one_le) hq)
  have hxid : Z = (Z * R - 1) * R⁻¹ + R⁻¹ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),
      Matrix.mul_one, sub_add_cancel]
  have hx : specNorm Z ≤ 8 * H := by
    have h := (specNorm_add_le ((Z * R - 1) * R⁻¹) R⁻¹).trans
      (add_le_add_left ((specNorm_mul_le (Z * R - 1) R⁻¹).trans
        (mul_le_mul_of_nonneg_right hr (specNorm_nonneg _))) (specNorm R⁻¹))
    rw [← hxid] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hRc (specNorm_nonneg Z),
      mul_le_mul_of_nonneg_right hq1 (specNorm_nonneg R⁻¹), hRi, hH]
  have hh : specNorm (Qh.map dec - Vᴴ) ≤ q := by
    rw [hadj, ← Matrix.conjTranspose_sub, specNorm_conjTranspose, specNorm_sub_comm]
    exact hVQ
  have hh2 : specNorm (Qh.map dec) ≤ 2 := by
    have h := specNorm_add_le (Qh.map dec - Vᴴ) Vᴴ
    rw [sub_add_cancel, specNorm_conjTranspose] at h
    linarith [hV.specNorm_le_one]
  have hprod : specNorm Z * specNorm (Qh.map dec) ≤ 16 * H :=
    (mul_le_mul hx hh2 (specNorm_nonneg _) (by positivity)).trans_eq (by ring)
  have hm := hmul.specNorm_mul_sub_le X Qh (hprod.trans hΩ)
  rw [max_self, max_self, max_eq_left (mul_nonneg (specNorm_nonneg _) (specNorm_nonneg _)),
    specNorm_sub_comm] at hm
  have hres' := hr.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul hx hRn (specNorm_nonneg _) (by positivity)) _) hq)
  refine ⟨X, flag, hret, hok, (specNorm_sub_inv_le_of_qr_trsm _ V R _ Z _ hY hV hQR hh hres'
    (hm.trans (mul_le_mul_of_nonneg_left hprod hq))).trans ?_⟩
  change (q * (16 * H) * specNorm (Y.map dec) + specNorm Z *
    (q * specNorm (Y.map dec) + q * H) + q * (8 * H * (2 * H) + 1)) *
    specNorm (Y.map dec)⁻¹ ≤ 49 * q * H ^ 3
  calc
    _ ≤ (q * (16 * H) * H + (8 * H) * (q * H + q * H) + q * (8 * H * (2 * H) + 1)) * H := by
      gcongr
    _ ≤ _ := by
      have hpow : H ≤ H ^ 3 := by
        nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ H ^ 2 by nlinarith) h0]
      nlinarith only [mul_le_mul_of_nonneg_left hpow hq]

private theorem half_round_error {K : Type} {M : Ops.Machine K} {dec : K → ℝ}
    {u z : ℝ} (hM : Ops.StdModel u dec M) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (half w : K) (hh : dec half = 1 / 2) (hw : |dec w - z| ≤ u * |z|) :
    |dec (M.mul w half) - z / 2| ≤ 2 * u * |z| := by
  have ha := (abs_sub_le (dec (M.mul w half)) (dec w * dec half) (z / 2)).trans
    (add_le_add_left (hM.mul w half) _)
  rw [hh, show dec w * (1 / 2) - z / 2 = (dec w - z) * (1 / 2) by ring] at ha
  have hm : |dec w| ≤ |dec w - z| + |z| := by
    simpa only [sub_add_cancel] using abs_add_le (dec w - z) z
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at ha
  nlinarith only [ha, hw, mul_le_mul_of_nonneg_left (hm.trans (add_le_add_left hw _)) hu,
    mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu (abs_nonneg z)), mul_nonneg hu (abs_nonneg z)]

/-- Apply one real word operation and multiply by a stored half in each real and imaginary
component. These are the two scalar loops used for Newton averaging and for the final projector. -/
def halfCombine {K : Type} {m : ℕ} (M : Ops.Machine K) (op : K → K → K) (half : K)
    (Y X : Matrix (Fin m) (Fin m) (K × K)) : Matrix (Fin m) (Fin m) (K × K) :=
  fun i j => (M.mul (op (Y i j).1 (X i j).1) half, M.mul (op (Y i j).2 (X i j).2) half)

private theorem halfCombine_error {K : Type} {m : ℕ} {M : Ops.Machine K} {dec : K → ℝ}
    {u : ℝ} (hM : Ops.StdModel u dec M) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (op : K → K → K) (half : K) (hh : dec half = 1 / 2)
    (Y X : Matrix (Fin m) (Fin m) (K × K)) (Z : Matrix (Fin m) (Fin m) ℂ)
    (hr : ∀ i j, |dec (op (Y i j).1 (X i j).1) - (Z i j).re| ≤ u * |(Z i j).re|)
    (hi : ∀ i j, |dec (op (Y i j).2 (X i j).2) - (Z i j).im| ≤ u * |(Z i j).im|) :
    specNorm (decodeMatrix dec (halfCombine M op half Y X) - (2 : ℂ)⁻¹ • Z) ≤
      m * (4 * u * specNorm Z) := by
  let E := decodeMatrix dec (halfCombine M op half Y X) - (2 : ℂ)⁻¹ • Z
  let b := 4 * u * specNorm Z
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have he (i j : Fin m) : ‖E i j‖ ≤ b := by
    have hr' := half_round_error hM hu hu1 half _ hh (hr i j)
    have hi' := half_round_error hM hu hu1 half _ hh (hi i j)
    have hre := (Complex.abs_re_le_norm (Z i j)).trans (norm_apply_le_specNorm Z i j)
    have him := (Complex.abs_im_le_norm (Z i j)).trans (norm_apply_le_specNorm Z i j)
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |dec _ - ((2 : ℂ)⁻¹ * Z i j).re| + |dec _ - ((2 : ℂ)⁻¹ * Z i j).im| ≤ b
    simp only [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.normSq_ofNat, zero_mul, sub_zero, add_zero, neg_zero,
      zero_div]
    dsimp only [b]
    norm_num
    simp only [halfCombine, div_eq_inv_mul] at *
    norm_num at *
    nlinarith only [hr', hi', mul_le_mul_of_nonneg_left hre hu, mul_le_mul_of_nonneg_left him hu]
  change specNorm E ≤ m * b
  refine (specNorm_le_frobNorm E).trans ?_
  apply (pow_le_pow_iff_left₀ (frobNorm_nonneg _) (by positivity) two_ne_zero).mp
  rw [frobNorm_sq_eq_sum]
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, b ^ 2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (he i j) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- At a separated cut, a partial rounded Newton step can be iterated through its entire
cap. Its local error guarantee is required only on invertible inputs whose norm and inverse
norm are at most $S$. The initial resolvent bound and the roundoff budget ensure that every
step stays in that domain and returns words. [Colbrook2026, Section 3]. -/
theorem exists_signNewton_steps {W : Type*} {m : ℕ} (decode : W → Matrix (Fin m) (Fin m) ℂ)
    (step : W → Option W) (start : W) (c : ℕ) {H S e : ℝ} (hH : 0 ≤ H) (he : 0 ≤ e)
    (hinit : ∀ t : ℝ, IsUnit (decode start - ((t : ℂ) * Complex.I) • 1) ∧
      specNorm (decode start - ((t : ℂ) * Complex.I) • 1)⁻¹ ≤ H)
    (hstart : specNorm (decode start) ≤ S) (hroom : 4 ^ c * H + 2 * e ≤ S)
    (hsmall : 2 * (4 ^ c * H) * e ≤ 1 / 2)
    (hstep : ∀ w, IsUnit (decode w) → specNorm (decode w) ≤ S → specNorm (decode w)⁻¹ ≤ S →
      ∃ v, step w = some v ∧ specNorm (decode v - signNewtonIterate (decode w) 1) ≤ e) :
    ∃ Y : ℕ → W, Y 0 = start ∧ (∀ j < c, step (Y j) = some (Y (j + 1)) ∧
        specNorm (decode (Y (j + 1)) - signNewtonIterate (decode (Y j)) 1) ≤ e) ∧
      (∀ j ≤ c, specNorm (decode (Y j)) ≤ S) := by
  let f := fun w => (step w).getD w
  let Y := fun j => f^[j] start
  let A := fun j => decode (Y j)
  have hY (j : ℕ) : Y (j+1) = f (Y j) := Function.iterate_succ_apply' f j start
  have hJ (j : ℕ) (hj : j ≤ c) : (4 : ℝ) ^ j * H ≤ 4 ^ c * H :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hH
  have hhalf : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by rw [norm_inv]; norm_num
  have chain (k : ℕ) (hk : k ≤ c) : (∀ j < k, step (Y j) = some (Y (j+1)) ∧
      specNorm (A (j+1) - signNewtonIterate (A j) 1) ≤ e) ∧ ∀ j ≤ k, specNorm (A j) ≤ S := by
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hstart
    | succ k ih =>
      obtain ⟨hprev, hnorm⟩ := ih (by omega)
      have hk' : k ≤ c := by omega
      have hsm := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hJ k hk') (by norm_num : (0 : ℝ) ≤ 2)) he).trans hsmall
      have hinv := (specNorm_sub_signNewtonIterate_le_of_local_error A k hH he hinit
        (fun j hj => (hprev j hj).2) hsm).1 k le_rfl
      have hbound := hinv.2.trans (hJ k hk')
      obtain ⟨v, hv, hloc⟩ := hstep (Y k) hinv.1 (hnorm k le_rfl) (hbound.trans (by linarith))
      have hy : Y (k+1) = v := by rw [hY]; simp [f, hv]
      rw [← hy] at hv hloc
      have hsuc : specNorm (A (k+1)) ≤ S := by
        have hn := specNorm_add_le (A (k+1) - signNewtonIterate (A k) 1)
          (signNewtonIterate (A k) 1)
        rw [sub_add_cancel] at hn
        have hx : specNorm (signNewtonIterate (A k) 1) ≤ (1/2) * (S + 4 ^ c * H) := by
          change specNorm ((2 : ℂ)⁻¹ • (A k + (A k)⁻¹)) ≤ _
          rw [specNorm_smul, hhalf]
          exact mul_le_mul_of_nonneg_left ((specNorm_add_le _ _).trans
            (add_le_add (hnorm k le_rfl) hbound)) (by norm_num)
        exact hn.trans ((add_le_add hloc hx).trans (by linarith))
      constructor
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact hprev _ h
        · exact ⟨hv, hloc⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le hj with h | rfl
        · exact hnorm _ (Nat.le_of_lt_succ h)
        · exact hsuc
  exact ⟨Y, rfl, chain c le_rfl⟩

/-- Stored adjoint formed by transposing entries and negating their imaginary words. -/
def adjointWords {K : Type} {m : ℕ} (M : Ops.Machine K)
    (Y : Matrix (Fin m) (Fin m) (K × K)) : Matrix (Fin m) (Fin m) (K × K) :=
  fun i j => ((Y j i).1, M.neg (Y j i).2)

/-- One update of the matrix-sign iteration on stored words. The right triangular solve
returns both the matrix and a status word. An unsuccessful status ends the iteration. -/
def signNewtonWordStep {K : Type} {m : ℕ} (M : Ops.Machine K) (ok : K → Bool)
    (qr : QRMap (K × K)) (trsm : Ops.RightUpperSolve K (K × K)) (mm : MatMulMap (K × K))
    (I Y : Matrix (Fin m) (Fin m) (K × K)) : Option (Matrix (Fin m) (Fin m) (K × K)) := do
  let (Q, R) := qr Y
  let (X, flag) ← trsm R I
  if ok flag then
    return halfCombine M M.add (M.lit (1 / 2)) Y (mm X (adjointWords M Q))
  else none

private theorem signNewtonWordStep_accuracy {K : Type} {m : ℕ} {M : Ops.Machine K}
    {dec : K → ℝ} (ok : K → Bool) {qr : QRMap (K × K)} {mm : MatMulMap (K × K)}
    {trsm : Ops.RightUpperSolve K (K × K)} {μ : ℕ → ℝ} {u Ω S : ℝ}
    (hM : Ops.StdModel u dec M) (hqr : IsQRErr (decodeComplex dec) u 0 Ω μ qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun k => ok k = true) u 0 Ω μ trsm)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω μ mm)
    (I Y : Matrix (Fin m) (Fin m) (K × K)) (hI : decodeMatrix dec I = 1)
    (hh : dec (M.lit (1 / 2)) = 1 / 2) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hq : 0 ≤ μ m * u) (hS : 1 ≤ S) (hsmall : μ m * u * S ^ 2 ≤ 1 / 8) (hΩ : 16 * S ≤ Ω)
    (hY : IsUnit (decodeMatrix dec Y)) (hYn : specNorm (decodeMatrix dec Y) ≤ S)
    (hYi : specNorm (decodeMatrix dec Y)⁻¹ ≤ S) :
    ∃ Z, signNewtonWordStep M ok qr trsm mm I Y = some Z ∧
      specNorm (decodeMatrix dec Z - signNewtonIterate (decodeMatrix dec Y) 1) ≤
        36 * m * u * S + 25 * (μ m * u) * S ^ 3 := by
  let Qh := adjointWords M (qr Y).1
  have hadj : Qh.map (decodeComplex dec) = ((qr Y).1.map (decodeComplex dec))ᴴ := by
    ext i j : 1
    exact Complex.ext rfl (hM.neg _)
  obtain ⟨X, flag, hsolve, hok, herror⟩ := inverseStep_kernel_accuracy (decodeComplex dec)
    (fun k => ok k = true) hqr htr hmul Y I Qh hI hadj hS hY hYn hYi hq hsmall hΩ
  let B := mm X Qh
  let A := decodeMatrix dec Y
  let D := decodeMatrix dec B
  let Z := halfCombine M M.add (M.lit (1 / 2)) Y B
  refine ⟨Z, ?_, ?_⟩
  · simp [signNewtonWordStep, hsolve, hok, Z, B, Qh]
  have hi : specNorm (D - A⁻¹) ≤ 49 * (μ m * u) * S ^ 3 := herror
  have hnorm := specNorm_add_le (D - A⁻¹) A⁻¹
  rw [sub_add_cancel] at hnorm
  have hSn : 0 ≤ S := by linarith
  have hDn : specNorm D ≤ 8 * S := hnorm.trans ((add_le_add hi hYi).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right hsmall hSn, hS]))
  have ha := halfCombine_error hM hu hu1 M.add (M.lit (1 / 2)) hh Y B (A + D)
    (fun i j => hM.add _ _) (fun i j => hM.add _ _)
  have hAD : specNorm (A + D) ≤ 9 * S :=
    (specNorm_add_le _ _).trans ((add_le_add hYn hDn).trans_eq (by ring))
  have ha' : specNorm (decodeMatrix dec Z - (2 : ℂ)⁻¹ • (A + D)) ≤ 36 * m * u * S := by
    refine ha.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAD
      (by positivity)) (Nat.cast_nonneg m)).trans_eq (by ring))
  have hb : specNorm ((2 : ℂ)⁻¹ • (A + D) - signNewtonIterate A 1) ≤
      (1/2) * (49 * (μ m * u) * S ^ 3) := by
    change specNorm ((2 : ℂ)⁻¹ • (A + D) - (2 : ℂ)⁻¹ • (A + A⁻¹)) ≤ _
    rw [← smul_sub, add_sub_add_left_eq_sub, specNorm_smul, norm_inv]
    norm_num
    linarith only [hi]
  have ht := specNorm_add_le (decodeMatrix dec Z - (2 : ℂ)⁻¹ • (A + D))
    ((2 : ℂ)⁻¹ • (A + D) - signNewtonIterate A 1)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans ((add_le_add ha' hb).trans (by nlinarith only [mul_nonneg hq (pow_nonneg hSn 3)]))

/-- **Stored spectral projector at one subdivision cut.** Suppose the shifted diagonal
block has a diagonalizer and its eigenvalues have real parts of modulus at least $g$.
Set $H=\kappa_2(V)/g$, $J=2\cdot 4^cH$ and use a common norm bound $S$ for the kernels.
The initial shift can have error $e_0$. With the indicated precision and exponent range,
all $c$ triangular solves return success. The final stored subtraction and multiplication
give the negative-half-plane spectral projector to the stated accuracy. All budgets are
fixed before executing the iteration. [Colbrook2026, Section 3]. -/
theorem exists_signProjector_of_kernel_bounds {K : Type} {m : ℕ} {M : Ops.Machine K}
    {dec : K → ℝ} (ok : K → Bool) {qr : QRMap (K × K)} {mm : MatMulMap (K × K)}
    {trsm : Ops.RightUpperSolve K (K × K)} {μ : ℕ → ℝ} {u Ω S : ℝ}
    (hM : Ops.StdModel u dec M) (hqr : IsQRErr (decodeComplex dec) u 0 Ω μ qr)
    (htr : IsTrsmErr (decodeComplex dec) (fun k => ok k = true) u 0 Ω μ trsm)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω μ mm)
    (I Y₀ : Matrix (Fin m) (Fin m) (K × K)) (hI : decodeMatrix dec I = 1)
    (hh : dec (M.lit (1 / 2)) = 1 / 2) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hq : 0 ≤ μ m * u) (hS : 1 ≤ S) (hinv : μ m * u * S ^ 2 ≤ 1 / 8) (hΩ : 16 * S ≤ Ω)
    {A V : Matrix (Fin m) (Fin m) ℂ} {d : Fin m → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g B η e₀ : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hη : 0 < η) (hm : ∀ i, g ≤ |(d i).re|)
    (hsize : ∀ i, ‖d i‖ ≤ B) (c : ℕ)
    (hsteps : (B + 1) ^ 2 * Real.log (1 + pseudoConditionNumber V / η) ≤ 2 * g * 2 ^ c)
    (hshift : specNorm (decodeMatrix dec Y₀ - A) ≤ e₀)
    (hstart : specNorm (decodeMatrix dec Y₀) ≤ S) :
    let H := pseudoConditionNumber V / g
    let J := 4 ^ c * (2 * H)
    let e := 36 * m * u * S + 25 * (μ m * u) * S ^ 3
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    H * e₀ ≤ 1 / 2 → J + 2 * e ≤ S → 2 * J * e ≤ 1 / 2 →
      ∃ Y : ℕ → Matrix (Fin m) (Fin m) (K × K), Y 0 = Y₀ ∧
        (∀ j < c, signNewtonWordStep M ok qr trsm mm I (Y j) = some (Y (j + 1))) ∧
        specNorm (P - decodeMatrix dec (halfCombine M M.sub (M.lit (1 / 2)) I (Y c))) ≤
          η + (c * (2 ^ c * (max 1 (2 * J ^ 2) * e)) +
            2 ^ c * (max 1 (2 * H ^ 2) * e₀)) / 2 + m * (4 * u * (1 + S)) := by
  intro H J e P he₀ hroom hsmall
  have he : 0 ≤ e := by
    dsimp only [e]
    have : 0 ≤ S := by linarith
    positivity
  have hH : 0 ≤ H := div_nonneg (pseudoConditionNumber_nonneg _) hg.le
  have hi := specNorm_inv_sub_imaginary_le_of_stored_shift hV hd hg hm hshift he₀
  obtain ⟨Y, hY, hword, hn⟩ := exists_signNewton_steps (decodeMatrix dec)
    (signNewtonWordStep M ok qr trsm mm I) Y₀ c (by positivity : 0 ≤ 2 * H) he hi hstart
    hroom hsmall (fun w => signNewtonWordStep_accuracy ok hM hqr htr hmul I w hI hh hu
      hu1 hq hS hinv hΩ)
  have hproj := specNorm_sub_signProjector_le_of_local_error hV hd hg hB hη hm hsize c hsteps
    (fun j => decodeMatrix dec (Y j)) (hY.symm ▸ hshift) he (fun j hj => (hword j hj).2) he₀ hsmall
  let Z := decodeMatrix dec I - decodeMatrix dec (Y c)
  have hfinal := halfCombine_error hM hu hu1 M.sub (M.lit (1 / 2)) hh I (Y c) Z
    (fun i j => hM.sub _ _) (fun i j => hM.sub _ _)
  have hZn : specNorm Z ≤ 1 + S := by
    dsimp only [Z]
    rw [hI, sub_eq_add_neg]
    exact (specNorm_add_le _ _).trans (add_le_add specNorm_one_le
      (by rw [specNorm_neg]; exact hn c le_rfl))
  have hform := hfinal.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hZn (by positivity)) (Nat.cast_nonneg m))
  rw [specNorm_sub_comm] at hform
  dsimp only [Z] at hform
  rw [hI] at hform
  have ht := specNorm_add_le (P - (2 : ℂ)⁻¹ • (1 - decodeMatrix dec (Y c)))
    ((2 : ℂ)⁻¹ • (1 - decodeMatrix dec (Y c)) -
      decodeMatrix dec (halfCombine M M.sub (M.lit (1 / 2)) I (Y c)))
  rw [sub_add_sub_cancel] at ht
  exact ⟨Y, hY, fun j hj => (hword j hj).1, ht.trans (add_le_add hproj hform)⟩

end NLAlib.SpectralSubdivision
