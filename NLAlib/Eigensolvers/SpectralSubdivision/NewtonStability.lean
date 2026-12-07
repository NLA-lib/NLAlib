/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Newton
public import NLAlib.Matrix.Spectral.Diagonalizable

/-!
# Stability of capped inverse Newton iteration

At a separated cut the resolvents along the imaginary axis are uniformly bounded.
A partial fraction identity propagates this bound through all rounded Newton updates.
The amplification may grow exponentially in the cap, which is logarithmic in the
dimension and the two requested tolerances.

## Main results

* `NLAlib.SpectralSubdivision.specNorm_sub_signNewtonIterate_le_of_local_error`
  controls every inverse and the final forward error from the one-step errors.
* `NLAlib.SpectralSubdivision.specNorm_sub_signProjector_le_of_local_error` gives the
  projector error at a separated cut with a cap chosen before the iteration.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Shift by a point on the imaginary axis. -/
private def imagShift (X : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  X - ((t : ℂ) * Complex.I) • 1

/-- The shifted inverse after one Newton step is a positive weighted sum of two shifted
inverses before the step. Both poles lie on the imaginary axis and the weights sum to two. -/
private theorem resolvent_step (t : ℝ) :
    ∃ a b α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 2 ∧
      ∀ (X : Matrix n n ℂ), (∀ s, IsUnit (imagShift X s)) →
      IsUnit (imagShift (signNewtonIterate X 1) t) ∧
      (imagShift (signNewtonIterate X 1) t)⁻¹ =
        (α : ℂ) • (imagShift X a)⁻¹ + (β : ℂ) • (imagShift X b)⁻¹ := by
  let h := Real.sqrt (1 + t ^ 2)
  have hpos : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hsq : h ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have ht : -h < t ∧ t < h := abs_lt.mp (Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith))
  let a := t + h
  let b := t - h
  let α := a / h
  let β := -b / h
  have hw : α + β = 2 := by dsimp only [α, β, a, b]; field_simp [hpos.ne']; ring
  have hwz : α * b + β * a = 0 := by dsimp [α, β]; ring
  refine ⟨a, b, α, β, div_nonneg (by dsimp [a]; linarith [ht.1]) hpos.le,
    div_nonneg (by dsimp [b]; linarith [ht.2]) hpos.le, hw, ?_⟩
  intro X hx
  let A := imagShift X a
  let B := imagShift X b
  let S := imagShift (signNewtonIterate X 1) t
  let C := (α : ℂ) • A⁻¹ + (β : ℂ) • B⁻¹
  have hx0 : IsUnit X := by simpa [imagShift] using hx 0
  have hi : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx0)
  have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hx a))
  have hBi : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hx b))
  have hsy : A * B = B * A := by
    dsimp [A, B, imagShift]
    simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hfact : A * B = (2 : ℂ) • (S * X) := by
    have hab : a * b = -1 := by dsimp [a, b]; nlinarith
    have hsum : a + b = 2 * t := by dsimp [a, b]; ring
    have hp : ((a : ℂ) * Complex.I) * ((b : ℂ) * Complex.I) = 1 := by
      rw [mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, hab]; norm_num
    have hs : (a : ℂ) * Complex.I + (b : ℂ) * Complex.I = 2 * (t * Complex.I) := by
      rw [← add_mul, ← Complex.ofReal_add, hsum]; push_cast; ring
    dsimp only [A, B, S, imagShift, signNewtonIterate]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, mul_one, smul_smul, hi, smul_add, smul_sub]
    match_scalars <;> first
      | (ring; done)
      | linear_combination hs
      | linear_combination -hs
      | linear_combination hp
  have hc : C * (A * B) = (2 : ℂ) • X := by
    have h1 : A⁻¹ * (A * B) = B := by rw [← Matrix.mul_assoc, hAi, one_mul]
    have h2 : B⁻¹ * (A * B) = A := by rw [hsy, ← Matrix.mul_assoc, hBi, one_mul]
    have hc1 : (α : ℂ) + (β : ℂ) = 2 := by exact_mod_cast hw
    have hc2 : (α : ℂ) * ((b : ℂ) * Complex.I) + (β : ℂ) * ((a : ℂ) * Complex.I) = 0 := by
      have hc0 : (α : ℂ) * b + β * a = 0 := by exact_mod_cast hwz
      linear_combination Complex.I * hc0
    dsimp only [C]
    rw [Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, h1, h2]
    dsimp only [A, B, imagShift]
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    match_scalars <;> first
      | (ring; done)
      | linear_combination hc1
      | linear_combination -hc1
      | linear_combination hc2
      | linear_combination -hc2
  rw [hfact, mul_smul_comm, ← Matrix.mul_assoc] at hc
  have hCX : C * S * X = X := by
    simpa using congrArg ((2 : ℂ)⁻¹ • ·) hc
  have hCS : C * S = 1 := hx0.mul_right_cancel (hCX.trans (one_mul X).symm)
  refine ⟨?_, Matrix.inv_eq_left_inv hCS⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hCS)

/-- Stability of a capped inverse-Newton composition under a change of input. Uniform
imaginary-axis inverse bounds for the two starting matrices suffice. The amplification
is at most $2^k\max(1,H_X H_Y)$ after $k$ steps. -/
theorem specNorm_sub_signNewtonIterate_le_of_resolvent
    (X Y : Matrix n n ℂ) {H J : ℝ}
    (hX : ∀ t : ℝ, IsUnit (X - ((t : ℂ) * Complex.I) • 1) ∧
      specNorm (X - ((t : ℂ) * Complex.I) • 1)⁻¹ ≤ H)
    (hY : ∀ t : ℝ, IsUnit (Y - ((t : ℂ) * Complex.I) • 1) ∧
      specNorm (Y - ((t : ℂ) * Complex.I) • 1)⁻¹ ≤ J) (k : ℕ) :
    specNorm (signNewtonIterate X k - signNewtonIterate Y k) ≤
      2 ^ k * (max 1 (H * J) * specNorm (X - Y)) := by
  let d := max 1 (H * J) * specNorm (X - Y)
  have hd : 0 ≤ d := mul_nonneg (le_max_of_le_left zero_le_one) (specNorm_nonneg _)
  have aux (j : ℕ) :
      let A := signNewtonIterate X j
      let B := signNewtonIterate Y j
      specNorm (A - B) ≤ 2 ^ j * d ∧
        ∀ t, IsUnit (imagShift A t) ∧ IsUnit (imagShift B t) ∧
          specNorm ((imagShift A t)⁻¹ - (imagShift B t)⁻¹) ≤ 2 ^ j * d := by
    induction j with
    | zero =>
      simp only [signNewtonIterate, pow_zero, one_mul]
      constructor
      · exact le_mul_of_one_le_left (specNorm_nonneg _) (le_max_left ..)
      · intro t
        refine ⟨(hX t).1, (hY t).1, ?_⟩
        rw [Matrix.inv_sub_inv (A := imagShift X t) (B := imagShift Y t)
          (iff_of_true (hX t).1 (hY t).1)]
        have hs : imagShift Y t - imagShift X t = Y - X := by simp [imagShift]
        rw [hs]
        have hJ := (specNorm_nonneg _).trans (hY t).2
        have hH := (specNorm_nonneg _).trans (hX t).2
        calc
          _ ≤ specNorm (imagShift X t)⁻¹ * specNorm (Y - X) * specNorm (imagShift Y t)⁻¹ :=
            (specNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (specNorm_mul_le _ _) (specNorm_nonneg _))
          _ ≤ H * specNorm (Y - X) * J := by
            gcongr
            · exact (hX t).2
            · exact (hY t).2
          _ = (H * J) * specNorm (X - Y) := by rw [specNorm_sub_comm Y X]; ring
          _ ≤ d := mul_le_mul_of_nonneg_right (le_max_right ..) (specNorm_nonneg _)
    | succ j ih =>
      let A := signNewtonIterate X j
      let B := signNewtonIterate Y j
      obtain ⟨hab, hr⟩ := ih
      change specNorm (signNewtonIterate A 1 - signNewtonIterate B 1) ≤ _ ∧ _
      constructor
      · have hi : specNorm (A⁻¹ - B⁻¹) ≤ 2 ^ j * d := by simpa [imagShift] using (hr 0).2.2
        have hs : signNewtonIterate A 1 - signNewtonIterate B 1 =
            (2 : ℂ)⁻¹ • ((A - B) + (A⁻¹ - B⁻¹)) := by
          dsimp [signNewtonIterate]
          rw [← smul_sub]; congr 1; abel
        rw [hs, specNorm_smul, norm_inv]
        have h := (specNorm_add_le (A - B) (A⁻¹ - B⁻¹)).trans (add_le_add hab hi)
        norm_num
        rw [pow_succ]
        nlinarith [show 0 ≤ (2 : ℝ) ^ j * d by positivity]
      · intro t
        obtain ⟨a, b, α, β, ha, hb, hw, hf⟩ := resolvent_step (n := n) t
        obtain ⟨hu, hx⟩ := hf A (fun s => (hr s).1)
        obtain ⟨hv, hy⟩ := hf B (fun s => (hr s).2.1)
        refine ⟨hu, hv, ?_⟩
        change specNorm ((imagShift (signNewtonIterate A 1) t)⁻¹ -
          (imagShift (signNewtonIterate B 1) t)⁻¹) ≤ _
        rw [hx, hy, add_sub_add_comm, ← smul_sub, ← smul_sub]
        apply (specNorm_add_le _ _).trans
        rw [specNorm_smul, specNorm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        calc
          _ ≤ α * (2 ^ j * d) + β * (2 ^ j * d) :=
            add_le_add (mul_le_mul_of_nonneg_left (hr a).2.2 ha)
              (mul_le_mul_of_nonneg_left (hr b).2.2 hb)
          _ = 2 ^ (j + 1) * d := by rw [← add_mul, hw, pow_succ]; ring
  exact (aux k).1

/-- One exact step at most doubles a uniform bound on all shifted inverses. -/
private theorem resolvent_bound_step (A : Matrix n n ℂ) {H : ℝ}
    (hA : ∀ s, IsUnit (imagShift A s) ∧ specNorm (imagShift A s)⁻¹ ≤ H) (t : ℝ) :
    IsUnit (imagShift (signNewtonIterate A 1) t) ∧
      specNorm (imagShift (signNewtonIterate A 1) t)⁻¹ ≤ 2 * H := by
  obtain ⟨a, b, α, β, ha, hb, hw, hf⟩ := resolvent_step (n := n) t
  obtain ⟨hu, he⟩ := hf A (fun s => (hA s).1)
  refine ⟨hu, ?_⟩
  rw [he]
  apply (specNorm_add_le _ _).trans
  rw [specNorm_smul, specNorm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hA a).2 ha)
    (mul_le_mul_of_nonneg_left (hA b).2 hb)).trans_eq (by rw [← add_mul, hw])

/-- A sufficiently small local error at most doubles the pre-rounding inverse bound. -/
private theorem resolvent_bound_perturb (A B : Matrix n n ℂ) {H e : ℝ} (hH : 0 ≤ H)
    (hA : ∀ s, IsUnit (imagShift A s) ∧ specNorm (imagShift A s)⁻¹ ≤ H)
    (herr : specNorm (B - A) ≤ e) (hsmall : H * e ≤ 1 / 2) (t : ℝ) :
    IsUnit (imagShift B t) ∧ specNorm (imagShift B t)⁻¹ ≤ 2 * H := by
  have hprod := (specNorm_mul_le (imagShift A t)⁻¹ (B - A)).trans
    (mul_le_mul (hA t).2 herr (specNorm_nonneg _) hH)
  have hlt : specNorm ((imagShift A t)⁻¹ * (B - A)) < 1 := hprod.trans_lt (by linarith)
  have heq : imagShift B t = imagShift A t + (B - A) := by dsimp [imagShift]; abel
  rw [heq]
  refine ⟨isUnit_add_of_specNorm_inv_mul_lt_one (hA t).1 hlt,
    (specNorm_inv_add_le (hA t).1 hlt).trans ?_⟩
  apply (div_le_iff₀ (by linarith)).2
  have hhalf := mul_le_mul_of_nonneg_left (hprod.trans hsmall) hH
  nlinarith only [(hA t).2, hhalf]

/-- Advancing the first step advances the total iteration count. -/
private theorem signNewtonIterate_one_left (A : Matrix n n ℂ) (r : ℕ) :
    signNewtonIterate (signNewtonIterate A 1) r = signNewtonIterate A (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => change _ • (_ + _) = _ • (_ + _); rw [ih]

/-- Forward error of a sequence of rounded inverse-Newton updates. Suppose each local
update has absolute error at most $e$ and the initial imaginary-axis resolvents have
norm at most $H$. Set $J=4^c H$ for a cap of $c$ steps. When $2Je\le1/2$, each
computed iterate is invertible and the total error is at most
$c\,2^c\max(1,2J^2)e$. With logarithmically many steps both amplification factors
are polynomial in the request parameters. [Colbrook2026, Section 3]. -/
theorem specNorm_sub_signNewtonIterate_le_of_local_error
    (Y : ℕ → Matrix n n ℂ) (c : ℕ) {H e : ℝ} (hH : 0 ≤ H) (he : 0 ≤ e)
    (hinit : ∀ t : ℝ, IsUnit (Y 0 - ((t : ℂ) * Complex.I) • 1) ∧
      specNorm (Y 0 - ((t : ℂ) * Complex.I) • 1)⁻¹ ≤ H)
    (hloc : ∀ j < c, specNorm (Y (j + 1) - signNewtonIterate (Y j) 1) ≤ e)
    (hsmall : 2 * (4 ^ c * H) * e ≤ 1 / 2) :
    (∀ j ≤ c, IsUnit (Y j) ∧ specNorm (Y j)⁻¹ ≤ 4 ^ j * H) ∧
      specNorm (Y c - signNewtonIterate (Y 0) c) ≤
        c * (2 ^ c * (max 1 (2 * (4 ^ c * H) ^ 2) * e)) := by
  let J := 4 ^ c * H
  let M := max 1 (2 * J ^ 2)
  have hJ (j : ℕ) (hj : j ≤ c) : (4 : ℝ) ^ j * H ≤ J :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hH
  have hs (j : ℕ) (hj : j ≤ c) (s : ℝ) :
      IsUnit (imagShift (Y j) s) ∧ specNorm (imagShift (Y j) s)⁻¹ ≤ 4 ^ j * H := by
    induction j generalizing s with
    | zero => simpa [imagShift] using hinit s
    | succ j ih =>
      have hjc : j < c := hj
      have hpre := resolvent_bound_step (Y j) (ih hjc.le)
      have hm : 2 * (4 ^ j * H) * e ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hJ j hjc.le) (by norm_num)) he).trans hsmall
      obtain ⟨hu, hh⟩ := resolvent_bound_perturb _ _ (by positivity) hpre (hloc j hjc) hm s
      exact ⟨hu, hh.trans_eq (by rw [pow_succ]; ring)⟩
  refine ⟨fun j hj => by simpa [imagShift] using hs j hj 0, ?_⟩
  have acc (j r : ℕ) (hjr : j + r ≤ c) :
      specNorm (signNewtonIterate (Y j) r - signNewtonIterate (Y 0) (j + r)) ≤
        j * (2 ^ c * (M * e)) := by
    induction j generalizing r with
    | zero => simp
    | succ j ih =>
      have hj : j < c := by omega
      have hsj := hs j hj.le
      have hsj1 := hs (j + 1) hj
      have h1 (s : ℝ) := resolvent_bound_step _ hsj s
      have htail := specNorm_sub_signNewtonIterate_le_of_resolvent
        (Y (j + 1)) (signNewtonIterate (Y j) 1)
        (H := J) (J := 2 * J)
        (fun s => ⟨(hsj1 s).1, (hsj1 s).2.trans (hJ _ hj)⟩)
        (fun s => ⟨(h1 s).1, (h1 s).2.trans
          (mul_le_mul_of_nonneg_left (hJ j hj.le) (by norm_num))⟩) r
      have hprop : specNorm (signNewtonIterate (Y (j + 1)) r -
          signNewtonIterate (Y j) (r + 1)) ≤ 2 ^ c * (M * e) := by
        rw [← signNewtonIterate_one_left]
        apply htail.trans
        rw [show J * (2 * J) = 2 * J ^ 2 by ring]
        apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ c))
          (mul_le_mul_of_nonneg_left (hloc j hj) (le_max_of_le_left zero_le_one))
          (by positivity) (by positivity)
      have hi := ih (r + 1) (by omega)
      rw [show j + (r + 1) = j + 1 + r by omega] at hi
      have htri := (specNorm_add_le
        (signNewtonIterate (Y (j + 1)) r - signNewtonIterate (Y j) (r + 1))
        (signNewtonIterate (Y j) (r + 1) - signNewtonIterate (Y 0) (j + 1 + r))).trans
          (add_le_add hprop hi)
      rw [sub_add_sub_cancel] at htri
      simpa only [Nat.cast_succ, add_mul, one_mul, add_comm] using htri
  simpa only [Nat.add_zero, signNewtonIterate] using acc c 0 le_rfl

/-- A diagonalized block separated by $g$ from the cut has all imaginary-axis
inverse norms at most $\kappa_2(V)/g$. [Higham2008, Chapter 5]. -/
theorem specNorm_inv_sub_imaginary_le_of_margin {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ j, g ≤ |(d j).re|) (t : ℝ) :
    IsUnit (A - ((t : ℂ) * Complex.I) • 1) ∧
      specNorm (A - ((t : ℂ) * Complex.I) • 1)⁻¹ ≤ pseudoConditionNumber V / g := by
  let z := (t : ℂ) * Complex.I
  have hsep (j : n) : g ≤ ‖d j - z‖ :=
    (hgap j).trans (by simpa [z, Complex.sub_re] using Complex.abs_re_le_norm (d j - z))
  have hn (j : n) : d j ≠ z := sub_ne_zero.mp (norm_pos_iff.mp (hg.trans_le (hsep j)))
  have hu := isUnit_aeval_of_forall_eval_ne_zero hV hd (p := Polynomial.X - Polynomial.C z)
    (fun j => by simpa using sub_ne_zero.mpr (hn j))
  refine ⟨by simpa only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] using hu, ?_⟩
  have hi := inv_sub_smul_one_pow_eq_mul_diagonal_mul_inv hV hd hn 1
  simp only [pow_one] at hi
  change specNorm (A - z • 1)⁻¹ ≤ _
  rw [hi, pseudoConditionNumber_of_isUnit hV]
  have hb : specNorm (Matrix.diagonal (fun j => (d j - z)⁻¹)) ≤ g⁻¹ :=
    specNorm_diagonal_le (by positivity) (fun j => by rw [norm_inv]; exact inv_anti₀ hg (hsep j))
  exact (specNorm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right ((specNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left hb (specNorm_nonneg _))) (specNorm_nonneg _)).trans_eq (by
      rw [div_eq_mul_inv]; ring))

/-- Resolvent bound for the stored shifted block at the start of a cut. A formation
error of at most $e_0$ doubles the exact resolvent bound when $He_0\le1/2$.
[Colbrook2026, Section 3]. -/
theorem specNorm_inv_sub_imaginary_le_of_stored_shift {A V Y : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g e₀ : ℝ} (hg : 0 < g)
    (hm : ∀ i, g ≤ |(d i).re|) (hy : specNorm (Y - A) ≤ e₀)
    (he : (pseudoConditionNumber V / g) * e₀ ≤ 1 / 2) (t : ℝ) :
    IsUnit (Y - ((t : ℂ) * Complex.I) • 1) ∧
      specNorm (Y - ((t : ℂ) * Complex.I) • 1)⁻¹ ≤ 2 * (pseudoConditionNumber V / g) :=
  resolvent_bound_perturb A Y (div_nonneg (pseudoConditionNumber_nonneg _) hg.le)
    (specNorm_inv_sub_imaginary_le_of_margin hV hd hg hm) hy he t

/-- A priori error of the half-projector after the prescribed number of rounded Newton
steps. The shift may already contain error $e_0$, and each computed update may add
error $e$. The first term is the exact iteration error for the selected cap. The final
half-projector is formed exactly from the stored final iterate. [Colbrook2026, Section 3]. -/
theorem specNorm_sub_signProjector_le_of_local_error {A V : Matrix n n ℂ} {d : n → ℂ}
    (hV : IsUnit V) (hd : A * V = V * Matrix.diagonal d) {g B η e₀ e : ℝ}
    (hg : 0 < g) (hB : 0 ≤ B) (hη : 0 < η) (hm : ∀ i, g ≤ |(d i).re|)
    (hsize : ∀ i, ‖d i‖ ≤ B) (c : ℕ)
    (hsteps : (B + 1) ^ 2 * Real.log (1 + pseudoConditionNumber V / η) ≤ 2 * g * 2 ^ c)
    (Y : ℕ → Matrix n n ℂ) (hstart : specNorm (Y 0 - A) ≤ e₀) (he : 0 ≤ e)
    (hloc : ∀ j < c, specNorm (Y (j + 1) - signNewtonIterate (Y j) 1) ≤ e) :
    let H := pseudoConditionNumber V / g
    let J := 4 ^ c * (2 * H)
    let P := V * Matrix.diagonal (fun i => if (d i).re < 0 then (1 : ℂ) else 0) * V⁻¹
    H * e₀ ≤ 1 / 2 → 2 * J * e ≤ 1 / 2 →
      specNorm (P - (2 : ℂ)⁻¹ • (1 - Y c)) ≤
        η + (c * (2 ^ c * (max 1 (2 * J ^ 2) * e)) +
          2 ^ c * (max 1 (2 * H ^ 2) * e₀)) / 2 := by
  intro H J P h₀ hsmall
  have hH : 0 ≤ H := div_nonneg (pseudoConditionNumber_nonneg _) hg.le
  have hA := specNorm_inv_sub_imaginary_le_of_margin hV hd hg hm
  have hY := resolvent_bound_perturb A (Y 0) hH hA hstart h₀
  have hr := (specNorm_sub_signNewtonIterate_le_of_local_error Y c (by positivity) he hY
    hloc hsmall).2
  have hi := specNorm_sub_signNewtonIterate_le_of_resolvent (Y 0) A hY hA c
  have hi' : specNorm (signNewtonIterate (Y 0) c - signNewtonIterate A c) ≤
      2 ^ c * (max 1 (2 * H ^ 2) * e₀) := by
    apply hi.trans
    change 2 ^ c * (max 1 ((2 * H) * H) * _) ≤ _
    rw [show 2 * H * H = 2 * H ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstart
      (le_max_of_le_left zero_le_one)) (by positivity)
  have hn := (specNorm_add_le (Y c - signNewtonIterate (Y 0) c)
    (signNewtonIterate (Y 0) c - signNewtonIterate A c)).trans (add_le_add hr hi')
  rw [sub_add_sub_cancel] at hn
  have htail := specNorm_sub_signProjector_le_of_steps hV hd hg hB hη hm hsize c hsteps
  have hp : P - (2 : ℂ)⁻¹ • (1 - Y c) =
      (P - (2 : ℂ)⁻¹ • (1 - signNewtonIterate A c)) +
        (2 : ℂ)⁻¹ • (Y c - signNewtonIterate A c) := by
    simp only [smul_sub]; abel
  rw [hp]
  apply (specNorm_add_le _ _).trans
  apply add_le_add htail
  rw [specNorm_smul, norm_inv]
  norm_num
  linarith

end NLAlib.SpectralSubdivision
