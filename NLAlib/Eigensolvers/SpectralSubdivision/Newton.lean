/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.Machine
public import NLAlib.Matrix.Functions.SignNewton
public import NLAlib.Matrix.Perturbation.Inverse
public import NLAlib.Matrix.Pseudoinverse.ConditionNumber
public import NLAlib.Matrix.Spectral.EigenvectorPairing
public import NLAlib.Matrix.Subspaces.Oblique

/-!
# Inverse Newton at a separated subdivision cut

The sign iteration in `NLAlib.SpectralSubdivision.signProjector` uses inverse averaging.
In a diagonalizing basis the scalar Cayley coordinate is squared at every step.

## Main results

* `NLAlib.SpectralSubdivision.specNorm_sub_signProjector_le` bounds the error after a fixed
  number of inverse-Newton steps from a spectral margin and a diagonalizer condition number.
* `NLAlib.SpectralSubdivision.exists_selected_eigenvalue_of_child` locates each computed
  child eigenvalue near the selected parent spectrum from range and invariance residuals.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

private noncomputable def orientation (z : ℂ) : ℂ := if z.re < 0 then -1 else 1

private noncomputable def coordinate (z : ℂ) : ℂ :=
  (orientation z * z - 1) / (orientation z * z + 1)

private theorem re_oriented (z : ℂ) : (orientation z * z).re = |z.re| := by
  by_cases h : z.re < 0
  · simp [orientation, h, abs_of_neg h]
  · simp [orientation, h, abs_of_nonneg (le_of_not_gt h)]

private theorem norm_orientation (z : ℂ) : ‖orientation z‖ = 1 := by
  by_cases h : z.re < 0 <;> simp [orientation, h]

private theorem norm_coordinate_le {z : ℂ} {g B : ℝ} (hg : 0 < g)
    (hm : g ≤ |z.re|) (hB : ‖z‖ ≤ B) :
    ‖coordinate z‖ ≤ Real.sqrt (1 - 4 * g / (B + 1) ^ 2) := by
  let w := orientation z * z
  have hw : g ≤ w.re := (re_oriented z).symm ▸ hm
  have hwB : ‖w + 1‖ ≤ B + 1 := (norm_add_le _ _).trans
    (by simpa [w, norm_orientation] using add_le_add_right hB 1)
  have hdiff : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    simp
    ring
  have hden : 0 < ‖w + 1‖ ^ 2 := by nlinarith [sq_nonneg ‖w - 1‖]
  apply Real.le_sqrt_of_sq_le
  change ‖(w - 1) / (w + 1)‖ ^ 2 ≤ _
  rw [norm_div, div_pow, div_le_iff₀ hden, sub_mul, one_mul]
  have hratio : 4 * g / (B + 1) ^ 2 * ‖w + 1‖ ^ 2 ≤ 4 * g := by
    have hh : 0 < (B + 1) ^ 2 := hden.trans_le (pow_le_pow_left₀ (norm_nonneg _) hwB 2)
    calc
      _ ≤ 4 * g / (B + 1) ^ 2 * (B + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwB 2) (by positivity)
      _ = _ := div_mul_cancel₀ _ hh.ne'
  linarith

private theorem norm_coordinate_lt_one {z : ℂ} (hz : z.re ≠ 0) : ‖coordinate z‖ < 1 := by
  refine (norm_coordinate_le (abs_pos.mpr hz) le_rfl le_rfl).trans_lt ?_
  have hd : 0 < 4 * |z.re| / (‖z‖ + 1) ^ 2 := by positivity
  exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)

private noncomputable def scalarValue (z : ℂ) (k : ℕ) : ℂ :=
  let v := coordinate z ^ (2 ^ k)
  orientation z * ((1 + v) / (1 - v))

private theorem scalarValue_zero {z : ℂ} (hz : z.re ≠ 0) : scalarValue z 0 = z := by
  have hn : orientation z * z + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, re_oriented] at hh
    linarith [abs_pos.mpr hz]
  simp only [scalarValue, pow_zero, pow_one, coordinate]
  field_simp
  rcases lt_or_ge z.re 0 with h | h
  · simp [orientation, h]
    ring
  · simp [orientation, h.not_gt]
    ring

private theorem scalarValue_succ {z : ℂ} (hz : z.re ≠ 0) (k : ℕ) :
    scalarValue z (k + 1) = (2 : ℂ)⁻¹ * (scalarValue z k + (scalarValue z k)⁻¹) := by
  let v := coordinate z ^ (2 ^ k)
  have h : ‖v‖ < 1 := by
    rw [show ‖v‖ = _ from norm_pow _ _]
    exact pow_lt_one₀ (norm_nonneg _) (norm_coordinate_lt_one hz) (by positivity)
  have hminus : 1 - v ≠ 0 := fun he => (ne_of_lt h) (by rw [← sub_eq_zero.mp he, norm_one])
  have hplus : 1 + v ≠ 0 := fun he => (ne_of_lt h) (by
    rw [show v = -1 by linear_combination he, norm_neg, norm_one])
  have h₂ : 1 - v ^ 2 ≠ 0 := by
    rw [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
    exact mul_ne_zero hminus hplus
  change orientation z * ((1 + coordinate z ^ (2 ^ (k + 1))) /
      (1 - coordinate z ^ (2 ^ (k + 1)))) = (2 : ℂ)⁻¹ *
      (orientation z * ((1 + v) / (1 - v)) + (orientation z * ((1 + v) / (1 - v)))⁻¹)
  rw [pow_succ (2 : ℕ), pow_mul]
  change orientation z * ((1 + v ^ 2) / (1 - v ^ 2)) = _
  rcases lt_or_ge z.re 0 with hs | hs
  · rw [show orientation z = -1 by simp [orientation, hs]]
    field_simp
    ring
  · rw [show orientation z = 1 by simp [orientation, hs.not_gt]]
    field_simp
    ring

private theorem scalarValue_ne_zero {z : ℂ} (hz : z.re ≠ 0) (k : ℕ) : scalarValue z k ≠ 0 := by
  let v := coordinate z ^ (2 ^ k)
  have hv : ‖v‖ < 1 := (norm_pow _ _).trans_lt
    (pow_lt_one₀ (norm_nonneg _) (norm_coordinate_lt_one hz) (by positivity))
  have hm : 1 - v ≠ 0 := fun h => hv.ne (by rw [← sub_eq_zero.mp h, norm_one])
  have hp : 1 + v ≠ 0 := fun h => hv.ne
    (by rw [show v = -1 by linear_combination h, norm_neg, norm_one])
  exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_orientation]; norm_num)) (div_ne_zero hp hm)

private theorem scalarValue_error_le {z : ℂ} {q : ℝ} (hc : ‖coordinate z‖ ≤ q)
    (hq : q < 1) (k : ℕ) :
    ‖orientation z - scalarValue z k‖ ≤ 2 * q ^ (2 ^ k) / (1 - q ^ (2 ^ k)) := by
  let v := coordinate z ^ (2 ^ k)
  have hq0 := (norm_nonneg _).trans hc
  have hqk := pow_lt_one₀ hq0 hq (show 2 ^ k ≠ 0 by positivity)
  have hv : ‖v‖ ≤ q ^ (2 ^ k) := (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) hc _)
  have hden : 1 - v ≠ 0 := fun h => (hv.trans_lt hqk).ne (by rw [← sub_eq_zero.mp h, norm_one])
  have hcalc : orientation z - scalarValue z k = -(orientation z * (2 * v)) / (1 - v) := by
    change orientation z - orientation z * ((1 + v) / (1 - v)) = _
    field_simp
    ring
  have hmin : 1 - q ^ (2 ^ k) ≤ ‖1 - v‖ :=
    (sub_le_sub_left hv _).trans (by simpa using norm_sub_norm_le (1 : ℂ) v)
  rw [hcalc, norm_div, norm_neg, norm_mul, norm_orientation, one_mul, norm_mul]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hv (by norm_num))
    (sub_pos.mpr hqk) hmin

private theorem scalarValue_inv_le {z : ℂ} {q : ℝ} (hc : ‖coordinate z‖ ≤ q) (hq : q < 1)
    (k : ℕ) : ‖(scalarValue z k)⁻¹‖ ≤ (1 + q) / (1 - q) := by
  let v := coordinate z ^ (2 ^ k)
  have hq0 := (norm_nonneg _).trans hc
  have hv : ‖v‖ ≤ q := (norm_pow _ _).trans_le
    ((pow_le_pow_left₀ (norm_nonneg _) hc _).trans (pow_le_of_le_one hq0 hq.le (by positivity)))
  have hnum : ‖1 - v‖ ≤ 1 + q := (norm_sub_le _ _).trans (by simpa using add_le_add_left hv 1)
  have hden : 1 - q ≤ ‖1 + v‖ := (sub_le_sub_left hv _).trans (by
    simpa only [norm_one, norm_neg, sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-v))
  change ‖(orientation z * ((1 + v) / (1 - v)))⁻¹‖ ≤ _
  rw [norm_inv, norm_mul, norm_orientation, one_mul, norm_div, inv_div]
  exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hq) hden

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def inBasis (V : (Matrix n n ℂ)ˣ) (d : n → ℂ) : Matrix n n ℂ :=
  (V : Matrix n n ℂ) * Matrix.diagonal d * (↑(V⁻¹) : Matrix n n ℂ)

private theorem inBasis_one (V : (Matrix n n ℂ)ˣ) : inBasis V 1 = 1 := by
  simp [inBasis]

private theorem inBasis_mul (V : (Matrix n n ℂ)ˣ) (d e : n → ℂ) :
    inBasis V d * inBasis V e = inBasis V (d * e) := by
  have h : Matrix.diagonal (d * e) = Matrix.diagonal d * Matrix.diagonal e :=
    (Matrix.diagonal_mul_diagonal ..).symm
  simp only [inBasis, h, Matrix.mul_assoc, Units.inv_mul_cancel_left]

private theorem inBasis_inv (V : (Matrix n n ℂ)ˣ) {d : n → ℂ} (hd : ∀ i, d i ≠ 0) :
    (inBasis V d)⁻¹ = inBasis V d⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [inBasis_mul, ← inBasis_one V]
  congr 1
  ext i
  simp [hd i]

private theorem inBasis_add (V : (Matrix n n ℂ)ˣ) (d e : n → ℂ) :
    inBasis V (d + e) = inBasis V d + inBasis V e := by
  simp only [inBasis, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rfl

private theorem inBasis_smul (V : (Matrix n n ℂ)ˣ) (c : ℂ) (d : n → ℂ) :
    inBasis V (c • d) = c • inBasis V d := by
  simp [inBasis]

private theorem signNewtonIterate_inBasis (V : (Matrix n n ℂ)ˣ) {d : n → ℂ}
    (hd : ∀ i, (d i).re ≠ 0) (k : ℕ) :
    signNewtonIterate (inBasis V d) k = inBasis V (fun i => scalarValue (d i) k) := by
  induction k with
  | zero => simp [signNewtonIterate, scalarValue_zero, hd]
  | succ k ih =>
    rw [signNewtonIterate, ih, inBasis_inv V (fun i => scalarValue_ne_zero (hd i) k),
      ← inBasis_add, ← inBasis_smul]
    congr 1
    funext i
    exact (scalarValue_succ (hd i) k).symm

private theorem inBasis_sub (V : (Matrix n n ℂ)ˣ) (d e : n → ℂ) :
    inBasis V (d - e) = inBasis V d - inBasis V e := by
  simp only [inBasis, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rfl

private theorem specNorm_inBasis_le (V : (Matrix n n ℂ)ˣ) {d : n → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hd : ∀ i, ‖d i‖ ≤ c) :
    specNorm (inBasis V d) ≤ pseudoConditionNumber (↑V : Matrix n n ℂ) * c := by
  rw [pseudoConditionNumber_of_isUnit V.isUnit]
  exact (specNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((specNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (specNorm_diagonal_le hc hd) (specNorm_nonneg _)))
    (specNorm_nonneg _)).trans_eq (by rw [Matrix.coe_units_inv]; ring))

/-- **Finite inverse-Newton cap for a separated cut.** Suppose a shifted block is diagonalized
by $V$, every eigenvalue has modulus at most $B$, and the real part of every eigenvalue is
at least $g>0$ in absolute value. Set $q=\sqrt{1-4g/(B+1)^2}$. After $k$ exact inverse-Newton
steps the computed half-projector misses the negative-half-plane projector by at most
$\kappa_2(V) q^{2^k}/(1-q^{2^k})$. The exact iterate is invertible at every step.
[Colbrook2026, Section 3], [Higham2008, Section 5.3]. -/
theorem specNorm_sub_signProjector_le {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g B : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hm : ∀ i, g ≤ |(d i).re|) (hsize : ∀ i, ‖d i‖ ≤ B) (k : ℕ) :
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    let q := Real.sqrt (1 - 4 * g / (B + 1) ^ 2)
    IsIdempotentElem P ∧ Commute A P ∧ P.rank = Fintype.card {i // (d i).re < 0} ∧
      IsUnit (signNewtonIterate A k) ∧
      specNorm (P - (2 : ℂ)⁻¹ • (1 - signNewtonIterate A k)) ≤
        pseudoConditionNumber V * (q ^ (2 ^ k) / (1 - q ^ (2 ^ k))) := by
  obtain ⟨V, rfl⟩ := hV
  intro P q
  let cut := fun i => if (d i).re < 0 then (1 : ℂ) else 0
  have hP : P = inBasis V cut := by simp [P, inBasis, cut]
  have hA : A = inBasis V d := by
    simpa [inBasis, Matrix.mul_assoc] using congrArg (· * (↑(V⁻¹) : Matrix n n ℂ)) hd
  have hn (i : n) : (d i).re ≠ 0 := abs_pos.mp (hg.trans_le (hm i))
  let y := fun i => scalarValue (d i) k
  have hy : signNewtonIterate A k = inBasis V y := hA ▸ signNewtonIterate_inBasis V hn k
  have hu : IsUnit (inBasis V y) := (V.isUnit.mul (Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (scalarValue_ne_zero (hn i) k)))).mul
      (V⁻¹).isUnit
  have hq : q < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by
    have : 0 < 4 * g / (B + 1) ^ 2 := by positivity
    linarith)
  have hqk := pow_lt_one₀ (Real.sqrt_nonneg _) hq (show 2 ^ k ≠ 0 by positivity)
  rw [hP, hy]
  refine ⟨?_, ?_, ?_, hu, ?_⟩
  · change inBasis V cut * inBasis V cut = _
    rw [inBasis_mul]
    congr 1
    funext i
    by_cases hi : (d i).re < 0 <;> simp [cut, hi]
  · change A * inBasis V cut = inBasis V cut * A
    rw [hA, inBasis_mul, inBasis_mul, mul_comm]
  · change ((↑V : Matrix n n ℂ) * Matrix.diagonal cut * (↑(V⁻¹) : Matrix n n ℂ)).rank = _
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (V⁻¹).isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit),
      Matrix.rank_diagonal]
    simp [cut]
  · rw [← inBasis_one V, ← inBasis_sub, ← inBasis_smul, ← inBasis_sub]
    apply specNorm_inBasis_le V
      (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (sub_pos.mpr hqk).le)
    intro i
    have he := scalarValue_error_le (norm_coordinate_le hg (hm i) (hsize i)) hq k
    have hcut : cut i = (2 : ℂ)⁻¹ * (1 - orientation (d i)) := by
      by_cases hi : (d i).re < 0 <;> norm_num [cut, orientation, hi]
    change ‖cut i - (2 : ℂ)⁻¹ * (1 - y i)‖ ≤ _
    rw [hcut, show (2 : ℂ)⁻¹ * (1 - orientation (d i)) - 2⁻¹ * (1 - y i) =
      2⁻¹ * (y i - orientation (d i)) by ring, norm_mul, norm_inv, norm_sub_rev]
    norm_num
    dsimp only [y]
    linarith [show 2 * q ^ (2 ^ k) / (1 - q ^ (2 ^ k)) =
      2 * (q ^ (2 ^ k) / (1 - q ^ (2 ^ k))) by ring]

private theorem cayley_error_le_of_steps {g B K δ : ℝ} (hg : 0 < g) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hδ : 0 < δ) (j : ℕ) (hj : 0 < j)
    (hsteps : (B + 1) ^ 2 * Real.log (1 + K / δ) ≤ 2 * g * j) :
    let q := Real.sqrt (1 - 4 * g / (B + 1) ^ 2)
    K * (q ^ j / (1 - q ^ j)) ≤ δ := by
  intro q
  let c := 2 * g / (B + 1) ^ 2
  have hq : q < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by
    have : 0 < 4 * g / (B + 1) ^ 2 := by positivity
    linarith)
  have hqj := pow_lt_one₀ (Real.sqrt_nonneg _) hq hj.ne'
  have hqe : q ≤ Real.exp (-c) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul]
    have h := Real.add_one_le_exp (2 * -c)
    push_cast
    refine le_trans (le_of_eq ?_) h
    dsimp [c]
    ring
  have hlog : Real.log (1 + K / δ) ≤ (j : ℝ) * c := by
    dsimp [c]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have he : q ^ j ≤ δ / (K + δ) := by
    calc
      q ^ j ≤ Real.exp (-c) ^ j := pow_le_pow_left₀ (Real.sqrt_nonneg _) hqe _
      _ = Real.exp (-((j : ℝ) * c)) := by rw [← Real.exp_nat_mul, mul_neg]
      _ ≤ Real.exp (-Real.log (1 + K / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = _ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        ring
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hqj)]
  have hb := (le_div_iff₀ (by positivity : 0 < K + δ)).mp he
  nlinarith

/-- **Selecting the iteration cap in advance.** For a block with spectral radius bound $B$,
distance $g$ from the cut and diagonalizer condition number $K$, any cap $k$ satisfying
$2g\,2^k\ge(B+1)^2\log(1+K/\delta)$ brings the exact arithmetic half-projector within
$\delta$ in spectral norm. [Colbrook2026, Section 3]. -/
theorem specNorm_sub_signProjector_le_of_steps {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g B δ : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hδ : 0 < δ) (hm : ∀ i, g ≤ |(d i).re|)
    (hsize : ∀ i, ‖d i‖ ≤ B) (k : ℕ)
    (hsteps : (B + 1) ^ 2 * Real.log (1 + pseudoConditionNumber V / δ) ≤ 2 * g * 2 ^ k) :
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    specNorm (P - (2 : ℂ)⁻¹ • (1 - signNewtonIterate A k)) ≤ δ := by
  apply (specNorm_sub_signProjector_le hV hd hg hB hm hsize k).2.2.2.2.trans
  apply cayley_error_le_of_steps hg hB (pseudoConditionNumber_nonneg _) hδ (2 ^ k) (by positivity)
  exact_mod_cast hsteps

/-- Every exact inverse-Newton iterate at the separated cut has inverse norm at most
$\kappa_2(V)(1+q)/(1-q)$, including the starting matrix. This uniform bound determines
how much perturbation the QR solve can tolerate at any step. [Higham2008, Section 5.3]. -/
theorem specNorm_inv_signNewtonIterate_le {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g B : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hm : ∀ i, g ≤ |(d i).re|) (hsize : ∀ i, ‖d i‖ ≤ B) (k : ℕ) :
    let q := Real.sqrt (1 - 4 * g / (B + 1) ^ 2)
    specNorm (signNewtonIterate A k)⁻¹ ≤ pseudoConditionNumber V * ((1 + q) / (1 - q)) := by
  intro q
  obtain ⟨V, rfl⟩ := hV
  have hA : A = inBasis V d := by
    simpa [inBasis, Matrix.mul_assoc] using congrArg (· * (↑(V⁻¹) : Matrix n n ℂ)) hd
  have hn (i : n) : (d i).re ≠ 0 := abs_pos.mp (hg.trans_le (hm i))
  have hq : q < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by
    have : 0 < 4 * g / (B + 1) ^ 2 := by positivity
    linarith)
  rw [hA, signNewtonIterate_inBasis V hn, inBasis_inv V (fun i => scalarValue_ne_zero (hn i) k)]
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  exact specNorm_inBasis_le V (div_nonneg (by positivity) (sub_pos.mpr hq).le)
    (fun i => scalarValue_inv_le (norm_coordinate_le hg (hm i) (hsize i)) hq k)

/-- **The rounded QR has no zero pivot at a sufficiently accurate Newton iterate.**
Let $X$ be the exact nonsingular iterate with $\|X^{-1}\|_2\le H$. If the stored input
misses $X$ by at most $a$, the QR backward error is at most $b$, and $H(a+b)<1$, then every
stored diagonal pivot is nonzero. Its reciprocal magnitude and the inverse norm of the
stored triangular factor are bounded by $H/(1-H(a+b))$. These are input-side budgets for
the triangular solves in `NLAlib.SpectralSubdivision.inverseStep`. [Higham2002, Chapter 19]. -/
theorem specNorm_inv_qr_le_of_isUnit {K : Type*} {dec : K → ℂ} {u τ limit : ℝ} {μQ : ℕ → ℝ}
    {qr : QRMap K} (hqr : IsQRErr dec u τ limit μQ qr) {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : IsUnit X) (Y : Matrix (Fin m) (Fin m) K)
    {H a b : ℝ} (hH : specNorm X⁻¹ ≤ H) (ha : specNorm (X - Y.map dec) ≤ a)
    (hlim : specNorm (Y.map dec) ≤ limit)
    (hb : μQ m * u * max (specNorm (Y.map dec)) τ ≤ b) (hs : H * (a + b) < 1) :
    let R := (qr Y).2.map dec
    IsUnit R ∧ specNorm R⁻¹ ≤ H / (1 - H * (a + b)) ∧
      ∀ i, R i i ≠ 0 ∧ ‖R i i‖⁻¹ ≤ H / (1 - H * (a + b)) := by
  intro R
  obtain ⟨hR, V, hV, -, hres⟩ := hqr Y hlim
  have hback : specNorm (Y.map dec - V * R) ≤ b := hres.trans (by simpa using hb)
  let E := V * R - X
  have hE : specNorm E ≤ a + b := by
    have heq : E = -((X - Y.map dec) + (Y.map dec - V * R)) := by
      dsimp [E]
      abel
    rw [heq, specNorm_neg]
    exact (specNorm_add_le _ _).trans (add_le_add ha hback)
  have h0 := (specNorm_nonneg _).trans hH
  have hsmall := (specNorm_mul_le X⁻¹ E).trans (mul_le_mul hH hE (specNorm_nonneg _) h0)
  have hadd : X + E = V * R := by dsimp [E]; abel
  have hinv := isUnit_add_of_specNorm_inv_mul_lt_one hX (hsmall.trans_lt hs)
  rw [hadd] at hinv
  have hr := isUnit_of_mul_isUnit_right hinv
  have hbound := (specNorm_inv_add_le hX (hsmall.trans_lt hs)).trans
    (div_le_div₀ h0 hH (sub_pos.mpr hs) (sub_le_sub_left hsmall _))
  rw [hadd, Matrix.mul_inv_rev, hV.inv_eq, hV.conjTranspose.specNorm_mul_right] at hbound
  have htri := isUpperTrapezoidal_iff_isUpperTriangular.mp hR
  have hp (i : Fin m) : R i i ≠ 0 :=
    (htri.isUnit_det_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp hr) i).ne_zero
  refine ⟨hr, hbound, fun i => ⟨hp i, ?_⟩⟩
  have he := (norm_apply_le_specNorm R⁻¹ i i).trans hbound
  rwa [htri.inv_apply_self hp, norm_inv] at he

/-- Local inverse error for the Newton step. The four errors measure the QR residual,
the stored adjoint basis, the checked triangular solve against the identity, and the
final rounded matrix product. [Higham2002, Chapters 8 and 19]. -/
theorem specNorm_sub_inv_le_of_qr_trsm {m : ℕ}
    (Y V R H X C : Matrix (Fin m) (Fin m) ℂ) (hY : IsUnit Y) (hV : HasOrthonormalCols V)
    {eQR eQ eS eM : ℝ} (hQR : specNorm (Y - V * R) ≤ eQR)
    (hQ : specNorm (H - Vᴴ) ≤ eQ) (hS : specNorm (X * R - 1) ≤ eS)
    (hM : specNorm (C - X * H) ≤ eM) :
    specNorm (C - Y⁻¹) ≤
      (eM * specNorm Y + specNorm X * (eQ * specNorm Y + eQR) + eS) * specNorm Y⁻¹ := by
  have hid : H * Y - R = (H - Vᴴ) * Y + Vᴴ * (Y - V * R) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc Vᴴ V R,
      hV.conjTranspose_mul_self, Matrix.one_mul]
    abel
  have hh : specNorm (H * Y - R) ≤ eQ * specNorm Y + eQR := by
    rw [hid]
    apply (specNorm_add_le _ _).trans
    apply add_le_add
    · exact (specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hQ (specNorm_nonneg _))
    · rwa [hV.conjTranspose.specNorm_mul_left]
  have hres : C * Y - 1 = (C - X * H) * Y + X * (H * Y - R) + (X * R - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc X H Y]
    abel
  have hr : specNorm (C * Y - 1) ≤
      eM * specNorm Y + specNorm X * (eQ * specNorm Y + eQR) + eS := by
    rw [hres]
    apply (specNorm_add_le _ _).trans
    apply add_le_add _ hS
    apply (specNorm_add_le _ _).trans
    exact add_le_add
      ((specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hM (specNorm_nonneg _)))
      ((specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hh (specNorm_nonneg _)))
  have hback : (C * Y - 1) * Y⁻¹ = C - Y⁻¹ := by
    rw [Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hY),
      Matrix.mul_one, Matrix.one_mul]
  rw [← hback]
  exact (specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hr (specNorm_nonneg _))

private theorem restricted_inverse (V : (Matrix n n ℂ)ˣ) (d : n → ℂ) (selected : n → Bool)
    (z : ℂ) {r : ℝ} (hr : 0 < r) (hfar : ∀ i, selected i = true → r ≤ ‖d i - z‖) :
    let A := inBasis V d - z • 1
    let P := inBasis V (fun i => if selected i then (1 : ℂ) else 0)
    ∃ R, R * A = P ∧ A * R = P ∧ specNorm R ≤ pseudoConditionNumber (↑V : Matrix n n ℂ) / r := by
  intro A P
  let res := fun i => if selected i then (d i - z)⁻¹ else 0
  have hA : A = inBasis V (d - z • 1) := by rw [inBasis_sub, inBasis_smul, inBasis_one]
  have hl : inBasis V res * A = P := by
    rw [hA, inBasis_mul]
    congr 1
    funext i
    by_cases hi : selected i = true
    · simp [res, hi, norm_ne_zero_iff.mp (hr.trans_le (hfar i hi)).ne']
    · simp [res, hi]
  refine ⟨inBasis V res, hl, ?_, ?_⟩
  · rw [← hl, hA, inBasis_mul, inBasis_mul, mul_comm]
  · rw [div_eq_mul_inv]
    apply specNorm_inBasis_le _ (inv_nonneg.mpr hr.le)
    intro i
    by_cases hi : selected i = true
    · simpa [res, hi] using inv_anti₀ hr (hfar i hi)
    · simp [res, hi, hr.le]

/-- **Eigenvalue localization on the selected side of a subdivision cut.** Let $P$ be
the spectral projector for a selected subset of a diagonalized matrix. Suppose a computed
range is within projector distance $a$ of that subspace, and contains a unit vector with
eigenvalue residual at most $e$ at $z$. If $\kappa_2(V)e/r+(1+\kappa_2(V))a<1$, a
selected eigenvalue lies strictly within $r$ of $z$. This allows a child Ritz value to be
assigned to the selected side even for an oblique spectral projector.
[Colbrook2026, Section 8], via a resolvent restricted to the selected eigenspaces. -/
theorem exists_selected_eigenvalue_of_range_residual {k l : Type*} [Fintype k] [Fintype l]
    {A V : Matrix n n ℂ} {d : n → ℂ} (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d)
    (selected : n → Bool) (W : Matrix n k ℂ) (X : Matrix n l ℂ) (z : ℂ) {a e r : ℝ}
    (hr : 0 < r) (hX : specNorm X = 1) (hWX : rangeProjector W * X = X)
    (herr : specNorm ((A - z • 1) * X) ≤ e) :
    let K := pseudoConditionNumber V
    let P := V * Matrix.diagonal (fun i => if selected i then (1 : ℂ) else 0) * V⁻¹
    specNorm (rangeProjector W - rangeProjector P) ≤ a → K / r * e + (1 + K) * a < 1 →
      ∃ i, selected i = true ∧ ‖d i - z‖ < r := by
  classical
  obtain ⟨V, rfl⟩ := hV
  intro K P hangle hsmall
  by_contra! hfar
  let cut : n → ℂ := fun i => if selected i then 1 else 0
  have hP : P = inBasis V cut := by simp [P, cut, inBasis]
  have hA : A = inBasis V d := by
    simpa [inBasis, Matrix.mul_assoc] using congrArg (· * (↑(V⁻¹) : Matrix n n ℂ)) hd
  obtain ⟨R, hres, _, hRn⟩ := restricted_inverse V d selected z hr hfar
  rw [← hA, ← hP] at hres
  have hPn : specNorm P ≤ K := by
    rw [hP]
    simpa only [mul_one] using specNorm_inBasis_le V zero_le_one
      (d := cut) (fun i => by dsimp [cut]; split <;> simp)
  have hPP : IsIdempotentElem P := by
    change P * P = P
    rw [hP, inBasis_mul]
    congr 1
    funext i
    dsimp [cut]
    split <;> simp
  have hfix : P * rangeProjector P = rangeProjector P :=
    hPP.mul_eq_of_range_le (range_rangeProjector P).le
  have hneg : specNorm (1 - P) ≤ 1 + K := by
    rw [sub_eq_add_neg]
    exact (specNorm_add_le _ _).trans (add_le_add specNorm_one_le (by rw [specNorm_neg]; exact hPn))
  have hleft : specNorm (P * X) ≤ K / r * e := by
    rw [← hres, Matrix.mul_assoc]
    exact (specNorm_mul_le _ _).trans (mul_le_mul hRn herr (specNorm_nonneg _)
      ((specNorm_nonneg _).trans hRn))
  have hperp : (1 - P) * X = (1 - P) * (rangeProjector W - rangeProjector P) * X := by
    rw [Matrix.mul_sub, Matrix.sub_mul 1 P (rangeProjector P), one_mul, hfix, sub_self, sub_zero,
      Matrix.mul_assoc, hWX]
  have hright : specNorm ((1 - P) * X) ≤ (1 + K) * a := by
    rw [hperp]
    apply (specNorm_mul_le _ _).trans
    rw [hX, mul_one]
    exact (specNorm_mul_le _ _).trans (mul_le_mul hneg hangle (specNorm_nonneg _)
      ((specNorm_nonneg _).trans hneg))
  have h := (specNorm_add_le (P * X) ((1 - P) * X)).trans (add_le_add hleft hright)
  rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel, hX] at h
  linarith

/-- Each eigenvalue of the computed child block is near a selected eigenvalue of its parent.
The hypotheses bound the gap between the computed and ideal ranges and the residual
$\|AW-WC\|_2$ of the orthonormal child frame $W$ and its computed block $C$.
[Colbrook2026, Section 8]. -/
theorem exists_selected_eigenvalue_of_child {k : Type*} [Fintype k] [DecidableEq k]
    {A V : Matrix n n ℂ} {d : n → ℂ} (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d)
    (selected : n → Bool) {W : Matrix n k ℂ} (hW : HasOrthonormalCols W) (C : Matrix k k ℂ)
    {a e r : ℝ} (hr : 0 < r) (herr : specNorm (A * W - W * C) ≤ e) :
    let K := pseudoConditionNumber V
    let P := V * Matrix.diagonal (fun i => if selected i then (1 : ℂ) else 0) * V⁻¹
    specNorm (rangeProjector W - rangeProjector P) ≤ a → K / r * e + (1 + K) * a < 1 →
      ∀ z ∈ spectrum ℂ C, ∃ i, selected i = true ∧ ‖d i - z‖ < r := by
  intro K P ha hsmall z hz
  obtain ⟨v, hv, hev⟩ := exists_mulVec_eq_smul_of_mem_spectrum hz
  let B := Matrix.replicateCol (Fin 1) v
  have hBn : specNorm B ≠ 0 := fun hn => hv ((Matrix.replicateCol_eq_zero v).mp
    (specNorm_eq_zero_iff.mp hn))
  let X := (specNorm B)⁻¹ • B
  have hx : specNorm X = 1 := by
    rw [show X = _ from rfl, specNorm_real_smul, abs_of_nonneg (inv_nonneg.mpr (specNorm_nonneg _)),
      inv_mul_cancel₀ hBn]
  have hBX : C * B = z • B := by
    rw [show B = Matrix.replicateCol (Fin 1) v from rfl, ← Matrix.replicateCol_mulVec, hev,
      Matrix.replicateCol_smul]
  have hCX : C * X = z • X := by
    dsimp only [X]
    rw [Matrix.mul_smul, hBX, smul_comm]
  apply exists_selected_eigenvalue_of_range_residual hV hd selected W (W * X) z hr
    ((hW.specNorm_mul_left _).trans hx)
    (by rw [← Matrix.mul_assoc, rangeProjector_mul_self]) _ ha hsmall
  have hres : (A - z • 1) * (W * X) = (A * W - W * C) * X := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, hCX,
      Matrix.mul_smul]
  rw [hres]
  exact (specNorm_mul_le _ _).trans (by rw [hx, mul_one]; exact herr)

/-- Eigenvalues of the trailing child are near the complementary parent spectrum.
Here $W$ spans the computed leading space and $Z$ is its orthogonal trailing frame.
The trailing block has a left eigenvector, so the relevant residual is that of the
rows of the trailing frame. This works when the parent spectral projector is oblique.
[Colbrook2026, Section 8]. -/
theorem exists_unselected_eigenvalue_of_trailing_child {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq l] {A V : Matrix n n ℂ} {d : n → ℂ} (hV : IsUnit V)
    (hd : A * V = V * Matrix.diagonal d) (selected : n → Bool) (W : Matrix n k ℂ)
    {Z : Matrix n l ℂ} (hZ : HasOrthonormalCols Z) (hZW : Zᴴ * W = 0) (C : Matrix l l ℂ)
    {a e r : ℝ} (hr : 0 < r) (herr : specNorm (Zᴴ * A - C * Zᴴ) ≤ e) :
    let K := pseudoConditionNumber V
    let P := V * Matrix.diagonal (fun i => if selected i then (1 : ℂ) else 0) * V⁻¹
    specNorm (rangeProjector W - rangeProjector P) ≤ a → K / r * e + K * a < 1 →
      ∀ z ∈ spectrum ℂ C, ∃ i, selected i = false ∧ ‖d i - z‖ < r := by
  classical
  obtain ⟨V, rfl⟩ := hV
  intro K P ha hsmall z hz
  by_contra! hfar
  let cut : n → ℂ := fun i => if selected i then 1 else 0
  have hP : P = inBasis V cut := by simp [P, cut, inBasis]
  have hA : A = inBasis V d := by
    simpa [inBasis, Matrix.mul_assoc] using congrArg (· * (↑(V⁻¹) : Matrix n n ℂ)) hd
  obtain ⟨R, _, hres, hRn⟩ := restricted_inverse V d (fun i => !selected i) z hr (by
    intro i hi
    exact hfar i (by simpa using hi))
  have hcomp : inBasis V (fun i => if !selected i then (1 : ℂ) else 0) = 1 - P := by
    rw [hP, ← inBasis_one V, ← inBasis_sub]
    congr 1
    funext i
    cases h : selected i <;> simp [cut, h]
  rw [← hA, hcomp] at hres
  have hPn : specNorm P ≤ K := by
    rw [hP]
    simpa only [mul_one] using specNorm_inBasis_le V zero_le_one
      (d := cut) (fun i => by dsimp [cut]; split <;> simp)
  obtain ⟨v, hv, hev⟩ := exists_vecMul_eq_smul_of_mem_spectrum hz
  let B := Matrix.replicateRow (Fin 1) v
  have hBn : specNorm B ≠ 0 := fun hn => hv ((Matrix.replicateRow_eq_zero v).mp
    (specNorm_eq_zero_iff.mp hn))
  let X := (specNorm B)⁻¹ • B
  have hx : specNorm X = 1 := by
    rw [show X = _ from rfl, specNorm_real_smul, abs_of_nonneg (inv_nonneg.mpr (specNorm_nonneg _)),
      inv_mul_cancel₀ hBn]
  have hBC : B * C = z • B := by
    rw [show B = Matrix.replicateRow (Fin 1) v from rfl, ← Matrix.replicateRow_vecMul, hev,
      Matrix.replicateRow_smul]
  have hXC : X * C = z • X := by dsimp only [X]; rw [Matrix.smul_mul, hBC, smul_comm]
  let Y := X * Zᴴ
  have hY : specNorm Y = 1 := (hZ.specNorm_mul_conjTranspose_right _).trans hx
  have hYE : Y * (A - z • 1) = X * (Zᴴ * A - C * Zᴴ) := by
    dsimp only [Y]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hXC, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  have hcompn : specNorm (Y * (1 - P)) ≤ e * (K / r) := by
    rw [← hres, ← Matrix.mul_assoc, hYE]
    exact (specNorm_mul_le _ _).trans (mul_le_mul ((specNorm_mul_le _ _).trans
      (by rw [hx, one_mul]; exact herr)) hRn (specNorm_nonneg _) ((specNorm_nonneg _).trans herr))
  obtain ⟨T, hT⟩ := range_le_iff_exists_mul.mp (range_rangeProjector W).le
  have hyw : Y * rangeProjector W = 0 := by
    change X * Zᴴ * rangeProjector W = 0
    rw [hT, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZW, Matrix.zero_mul, Matrix.mul_zero]
  have hyP : Y * P = Y * (rangeProjector P - rangeProjector W) * P := by
    rw [Matrix.mul_sub, hyw, sub_zero, Matrix.mul_assoc Y (rangeProjector P) P,
      rangeProjector_mul_self]
  have hyPn : specNorm (Y * P) ≤ a * K := by
    rw [hyP]
    have hg : specNorm (rangeProjector P - rangeProjector W) ≤ a := by rwa [specNorm_sub_comm]
    exact (specNorm_mul_le _ _).trans (mul_le_mul ((specNorm_mul_le _ _).trans
      (by rw [hY, one_mul]; exact hg)) hPn (specNorm_nonneg _) ((specNorm_nonneg _).trans hg))
  have h := (specNorm_add_le (Y * P) (Y * (1 - P))).trans (add_le_add hyPn hcompn)
  rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel, hY] at h
  nlinarith only [h, hsmall]

/-- After a cut each eigenvalue of a computed child is close to a parent eigenvalue on
the selected side. The conclusion retains the parent witness for tracking root labels
across levels. [Colbrook2026, Section 8]. -/
theorem child_spectra_near_parent_of_separated_cut {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g a s t : ℝ} (hg : 0 < g)
    {W : Matrix n k ℂ} {Z : Matrix n l ℂ}
    (hW : HasOrthonormalCols W) (hZ : HasOrthonormalCols Z) (hZW : Zᴴ * W = 0)
    (hframe : W * Wᴴ + Z * Zᴴ = 1) (C : Matrix k k ℂ) (D : Matrix l l ℂ)
    (hc : specNorm (Wᴴ * A * W - C) ≤ s) (hd' : specNorm (Zᴴ * A * Z - D) ≤ s)
    (hcpl : specNorm (Zᴴ * A * W) ≤ t) :
    let K := pseudoConditionNumber V
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    specNorm (rangeProjector W - rangeProjector P) ≤ a → K / g * (s + t) + (1 + K) * a < 1 →
      (∀ z ∈ spectrum ℂ C, ∃ i, (d i).re < 0 ∧ ‖d i - z‖ < g) ∧
      (∀ z ∈ spectrum ℂ D, ∃ i, 0 ≤ (d i).re ∧ ‖d i - z‖ < g) := by
  intro K P ha hs
  let sel := fun i => decide ((d i).re < 0)
  have h₁ : A * W = W * (Wᴴ * A * W) + Z * (Zᴴ * A * W) := by
    simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] using
      (congrArg (fun B => B * (A * W)) hframe).symm
  have h₂ : Zᴴ * A = (Zᴴ * A * W) * Wᴴ + (Zᴴ * A * Z) * Zᴴ := by
    simpa only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc] using
      (congrArg (fun B => (Zᴴ * A) * B) hframe).symm
  have hC : specNorm (A * W - W * C) ≤ s + t := by
    have heq : A * W - W * C = W * (Wᴴ * A * W - C) + Z * (Zᴴ * A * W) := by
      rw [Matrix.mul_sub, h₁]
      abel
    rw [heq]
    exact (specNorm_add_le _ _).trans (by
      rw [hW.specNorm_mul_left, hZ.specNorm_mul_left]; exact add_le_add hc hcpl)
  have hD : specNorm (Zᴴ * A - D * Zᴴ) ≤ s + t := by
    have heq : Zᴴ * A - D * Zᴴ = (Zᴴ * A * Z - D) * Zᴴ + (Zᴴ * A * W) * Wᴴ := by
      rw [Matrix.sub_mul]
      calc
        _ = ((Zᴴ * A * W) * Wᴴ + (Zᴴ * A * Z) * Zᴴ) - D * Zᴴ :=
          congrArg (· - D * Zᴴ) h₂
        _ = _ := by abel
    rw [heq]
    exact (specNorm_add_le _ _).trans (by
      rw [hZ.specNorm_mul_conjTranspose_right, hW.specNorm_mul_conjTranspose_right]
      exact add_le_add hd' hcpl)
  have hsel : (fun i => if sel i then (1 : ℂ) else 0) =
      (fun i => if (d i).re < 0 then 1 else 0) := by simp [sel]
  have ha' : specNorm (rangeProjector W - rangeProjector
      (V * Matrix.diagonal (fun i => if sel i then (1 : ℂ) else 0) * V⁻¹)) ≤ a := hsel ▸ ha
  constructor
  · intro z hz
    obtain ⟨i, hi, hnear⟩ := exists_selected_eigenvalue_of_child hV hd sel hW C hg hC ha' hs z hz
    have hir : (d i).re < 0 := of_decide_eq_true hi
    exact ⟨i, hir, hnear⟩
  · intro z hz
    have ha0 := (specNorm_nonneg _).trans ha
    obtain ⟨i, hi, hnear⟩ := exists_unselected_eigenvalue_of_trailing_child hV hd sel W hZ
      hZW D hg hD ha' (by nlinarith only [hs, ha0]) z hz
    have hir : 0 ≤ (d i).re := le_of_not_gt (of_decide_eq_false hi)
    exact ⟨i, hir, hnear⟩

/-- **Spectra of both children of a finite-precision half-plane cut.** Let the exact
parent spectrum avoid the imaginary axis by $g$. In an orthonormal split frame $(W,Z)$,
suppose the leading space approximates the negative spectral range to within $a$, the
lower-left coupling has norm at most $t$, and both computed diagonal blocks are within
$s$ of their exact compressions. With $K$ the parent eigenbasis condition number, the
inequality $K(s+t)/g+(1+K)a<1$ puts every eigenvalue of the leading child in the open
left half-plane and every eigenvalue of the trailing child in the open right half-plane.
[Colbrook2026, Section 8], by localization of right and left Ritz vectors. -/
theorem child_spectra_of_separated_cut {k l : Type*} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g a s t : ℝ} (hg : 0 < g)
    (hgap : ∀ i, g ≤ |(d i).re|) {W : Matrix n k ℂ} {Z : Matrix n l ℂ}
    (hW : HasOrthonormalCols W) (hZ : HasOrthonormalCols Z) (hZW : Zᴴ * W = 0)
    (hframe : W * Wᴴ + Z * Zᴴ = 1) (C : Matrix k k ℂ) (D : Matrix l l ℂ)
    (hc : specNorm (Wᴴ * A * W - C) ≤ s) (hd' : specNorm (Zᴴ * A * Z - D) ≤ s)
    (hcpl : specNorm (Zᴴ * A * W) ≤ t) :
    let K := pseudoConditionNumber V
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    specNorm (rangeProjector W - rangeProjector P) ≤ a → K / g * (s + t) + (1 + K) * a < 1 →
      (∀ z ∈ spectrum ℂ C, z.re < 0) ∧ (∀ z ∈ spectrum ℂ D, 0 < z.re) := by
  intro K P ha hs
  obtain ⟨hleft, hright⟩ := child_spectra_near_parent_of_separated_cut hV hd hg hW hZ hZW
    hframe C D hc hd' hcpl ha hs
  constructor
  · intro z hz
    obtain ⟨i, hir, hnear⟩ := hleft z hz
    have gap := hgap i
    rw [abs_of_neg hir] at gap
    have hh := (Complex.abs_re_le_norm (d i - z)).trans_lt hnear
    rw [Complex.sub_re] at hh
    linarith [(abs_lt.mp hh).1]
  · intro z hz
    obtain ⟨i, hir, hnear⟩ := hright z hz
    have gap := hgap i
    rw [abs_of_nonneg hir] at gap
    have hh := (Complex.abs_re_le_norm (d i - z)).trans_lt hnear
    rw [Complex.sub_re] at hh
    linarith [(abs_lt.mp hh).2]

end NLAlib.SpectralSubdivision
