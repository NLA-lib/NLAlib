/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.FinitePrecision.StoredMatrix
public import NLAlib.Matrix.FinitePrecision.BinaryFloatMachine
public import NLAlib.Eigensolvers.SpectralSubdivision.Grid
public import NLAlib.Eigensolvers.SpectralSubdivision.Regularization
public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduleAccuracy

/-!
# Explicit spectral separation of the perturbed root

The gap and condition tails are evaluated at fixed powers of the scale of the
conservative schedule. This avoids relying on the scale chosen by tail inversion.

## Main results

* `NLAlib.SpectralSubdivision.measureReal_not_ideal_root_le_of_hasLaw_complexGaussianMatrix` gives
  simultaneous conditioning and gap bounds before rounding.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-- The input-error budget in the root theorem follows from componentwise rounding
of the original real and imaginary parts, even when the stored norm exceeds one. -/
theorem root_input_error_of_rounding {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : specNorm A ≤ 1) (round : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hr : ∀ x, |round x - x| ≤ u * |x|) :
    specNorm ((A.map fun z => (⟨round z.re, round z.im⟩ : ℂ)) - A) ≤ 2 * n * u := by
  rw [specNorm_sub_comm]
  have h := specNorm_sub_map_le hu (τ := 0) le_rfl (R := round)
    (fun x => by rw [max_eq_left (abs_nonneg x),abs_sub_comm]; exact hr x) le_rfl le_rfl A
  rw [max_eq_left (specNorm_nonneg A)] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) hA)

private theorem root_log_factor {s x : ℝ} (hs : 256 ≤ s) (hx : x ≤ 1) {k : ℕ} (hk : k ≤ 96) :
    (x + 4 * (1 / s ^ 4)) / (1 / s ^ 4) + Real.log (s ^ k) ≤ 2 * s ^ 4 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hk' : (k : ℝ) ≤ 96 := by exact_mod_cast hk
  have hlog := Real.log_le_sub_one_of_pos hs0
  rw [Real.log_pow]
  have h := mul_le_mul hk' hlog (Real.log_nonneg hs1) (by norm_num)
  have he : (x + 4 * (1 / s ^ 4)) / (1 / s ^ 4) = x * s ^ 4 + 4 := by field_simp
  rw [he]
  have hs2 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by decide)
  nlinarith only [h, hs2, mul_nonneg hs0.le (show 0 ≤ s - 96 by linarith),
    mul_le_mul_of_nonneg_right hx (pow_nonneg hs0.le 4)]

/-- For every normalized matrix, perturbation amplitude $s^{-4}$ gives a root gap of
at least $s^{-100}$ and eigenbasis condition at most $s^{30}$ before word rounding,
with total exception probability at most $2s^{-40}$. [Colbrook2026, Section 4]. -/
theorem measureReal_not_ideal_root_le_of_hasLaw_complexGaussianMatrix
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 256 ≤ s) (hnS : (n : ℝ) ≤ s)
    {G : Ω → Matrix (Fin n) (Fin n) ℂ} (hG : HasLaw G (complexGaussianMatrix (Fin n) (Fin n)) μ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : specNorm A ≤ 1) :
    μ.real {ω | ¬∃ (V : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), IsUnit V ∧
      (A + ((1 / s ^ 4) / √(n : ℝ)) • G ω) * V = V * Matrix.diagonal d ∧
      pseudoConditionNumber V ≤ s ^ 30 ∧ ∀ i j, i ≠ j → 1 / s ^ 100 ≤ ‖d i - d j‖} ≤
      2 / s ^ 40 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := measureReal_not_exists_class_le_of_hasLaw_complexGaussianMatrix
    boundsGinibreGap_ginibreGapTail boundsGinibreCondition_ginibreConditionTail hG A
    (γ := 1 / s ^ 4) (t₁ := 1 / s ^ 100) (t₂ := 1 / s ^ 30) (by positivity) (by positivity)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs1 (by decide))) (by positivity)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hs1))
  have he := Real.exp_one_lt_d9
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hg : 1 / s ^ 4 / (1 / s ^ 100) = s ^ 96 := by field_simp
  have hi : 1 / s ^ 100 / (1 / s ^ 4) = 1 / s ^ 96 := by field_simp
  have hfrac : (1 / s ^ 96) ^ (2 / 3 : ℝ) = 1 / s ^ 64 := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hs0.le]
    norm_num
  have hgap := root_log_factor hs hA (by decide : 96 ≤ 96)
  have hcond := root_log_factor hs hA (by decide : 30 ≤ 96)
  have hn4 : (n : ℝ) ^ (11 / 3 : ℝ) ≤ s ^ 4 := by
    refine (Real.rpow_le_rpow (by positivity) hnS (by norm_num)).trans ?_
    rw [← Real.rpow_natCast s 4]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have gapRec : ginibreGapTail.normalize = ⟨2048 * Real.exp 1, 11/3, 2/3, 2⟩ := by
    norm_num [ginibreGapTail, PolyLogTail.normalize, max_eq_left (by
      linarith only [he1] : 1 ≤ 2048 * Real.exp 1)]
  have condRec : ginibreConditionTail.normalize = ⟨128 * Real.exp 1, 3, 2, 2⟩ := by
    norm_num [ginibreConditionTail, PolyLogTail.normalize, max_eq_left (by
      linarith only [he1] : 1 ≤ 128 * Real.exp 1)]
  have hi30 : (1 / s ^ 30)⁻¹ = s ^ 30 := by simp
  simp only [Fintype.card_fin, gapRec, condRec, hi30, hg, hi, hfrac,
    Real.rpow_ofNat] at h
  apply h.trans
  have hcoeff : 2048 * Real.exp 1 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 256)]
  have hcoeff' : 128 * Real.exp 1 ≤ s ^ 2 := by nlinarith [sq_nonneg (s - 256)]
  have hnon (k : ℕ) : 0 ≤ (specNorm A + 4 * (1 / s ^ 4)) / (1 / s ^ 4) + Real.log (s ^ k) :=
    add_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ hs1))
  have h₁ := pow_le_pow_left₀ (hnon 96) hgap 2
  have h₂ := pow_le_pow_left₀ (hnon 30) hcond 2
  calc
    _ ≤ s ^ 2 * s ^ 4 * (1 / s ^ 64) * (2 * s ^ 4) ^ 2 +
        s ^ 2 * s ^ 3 * (1 / s ^ 30) ^ 2 * (2 * s ^ 4) ^ 2 := by
      gcongr <;> exact sq_nonneg _
    _ = 4 / s ^ 50 + 4 / s ^ 47 := by field_simp; ring
    _ ≤ 1 / s ^ 40 + 1 / s ^ 40 := by
      apply add_le_add <;> rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      · calc
          4 * s ^ 40 ≤ s * s ^ 40 := by gcongr; linarith
          _ = s ^ 41 := by ring
          _ ≤ s ^ 50 := pow_le_pow_right₀ hs1 (by decide)
      · calc
          4 * s ^ 40 ≤ s * s ^ 40 := by gcongr; linarith
          _ = s ^ 41 := by ring
          _ ≤ s ^ 47 := pow_le_pow_right₀ hs1 (by decide)
    _ = _ := by ring

private theorem root_roundoff_budget {s u N : ℝ} (hs : 256 ≤ s) (hn : 1 ≤ N) (hnS : N ≤ s)
    (hu : 0 ≤ u) (huS : u ≤ 1 / s ^ 2500) :
    let β := 1 / s ^ 4 / √N
    let C := √2 * (√N + √N + s / 4)
    let v := 2 * u * √N * C
    let e := 20 * N * u * (2 + β * (C + v)) + β * v + 2 * N * u
    e ≤ (1 / s ^ 100) / (16 * N * s ^ 30) ∧ β * C + e ≤ 2 / s := by
  intro β C v e
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hN0 : 0 < N := by linarith
  have hr1 : 1 ≤ √N := by simpa using Real.sqrt_le_sqrt hn
  have hr8 : √N ≤ s / 8 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [hnS, mul_nonneg hs0.le (show 0 ≤ s - 64 by linarith)]
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hC : C ≤ s := by
    have h2 : Real.sqrt 2 ≤ 2 := by norm_num
    calc
      C ≤ 2 * (√N + √N + s/4) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ s := by linarith
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβ : β ≤ 1 / s ^ 4 := div_le_self (by positivity) hr1
  have hβ1 : β ≤ 1 := hβ.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hs1))
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv : v ≤ s ^ 3 * u := by
    calc
      v ≤ s * u * s * s := by dsimp only [v]; gcongr <;> linarith
      _ = _ := by ring
  have hscale {k : ℕ} (hk : k ≤ 2500) : s ^ k * u ≤ 1 := by
    calc
      _ ≤ s ^ 2500 * (1 / s ^ 2500) := by gcongr
      _ = _ := by field_simp
  have hv1 := hv.trans (hscale (by decide))
  have hβCv : β * (C + v) ≤ 1 := by
    calc
      _ ≤ (1 / s ^ 4) * (s + 1) := by gcongr
      _ ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        have h := pow_le_pow_right₀ hs1 (by decide : 2 ≤ 4)
        nlinarith only [h, mul_nonneg (show 0 ≤ s - 2 by linarith) hs0.le, hs]
  have he : e ≤ s ^ 4 * u := by
    calc
      e ≤ 20 * s * u * (2 + 1) + 1 * (s ^ 3 * u) + 2 * s * u := by dsimp only [e]; gcongr
      _ ≤ s ^ 4 * u := by
        have h2 : 62 * s ≤ s ^ 3 := by
          have h := pow_le_pow_right₀ hs1 (by decide : 2 ≤ 3)
          nlinarith only [h, mul_nonneg (show 0 ≤ s - 62 by linarith) hs0.le]
        nlinarith only [mul_le_mul_of_nonneg_right h2 hu,
          mul_nonneg (mul_nonneg (show 0 ≤ s - 2 by linarith) (pow_nonneg hs0.le 3)) hu]
  have he' : e ≤ 1 / s ^ 2496 := he.trans (calc
    _ ≤ s ^ 4 * (1 / s ^ 2500) := by gcongr
    _ = _ := by field_simp)
  constructor
  · apply he'.trans
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ s ^ 100 * (s * s * s ^ 30) := by gcongr; linarith
      _ = s ^ 132 := by ring
      _ ≤ _ := pow_le_pow_right₀ hs1 (by decide)
  · have hδ : 1 / s ^ 2496 ≤ 1 / s := one_div_le_one_div_of_le hs0 <|
      by simpa using pow_le_pow_right₀ hs1 (by decide : 1 ≤ 2496)
    have hpert : β * C ≤ 1 / s := by
      calc
        _ ≤ (1 / s ^ 4) * s := by gcongr
        _ = 1 / s ^ 3 := by field_simp
        _ ≤ 1 / s := one_div_le_one_div_of_le hs0 <|
          by simpa using pow_le_pow_right₀ hs1 (by decide : 1 ≤ 3)
    exact (add_le_add hpert (he'.trans hδ)).trans_eq (by ring)

private theorem norm_tail_at_scale {s p : ℝ} (hs : 256 ≤ s) (hsp : 128 ≤ s * p) :
    2 * Real.exp (-(s / 4) ^ 2 / 2) ≤ p / 8 := by
  have hs0 : 0 < s := by linarith
  have hx : s ≤ (s/4)^2/2 := by
    nlinarith only [mul_nonneg hs0.le (show 0 ≤ s - 32 by linarith)]
  have hexp : s ≤ Real.exp ((s/4)^2/2) := by linarith [Real.add_one_le_exp ((s/4)^2/2)]
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_left (by norm_num) hs0 hexp).trans
  rw [div_le_div_iff₀ hs0 (by norm_num)]
  linarith

/-- With the conservative schedule the actual rounded perturbation returns a root
within $\delta/4$ of its stored normalized input. With probability at least
$1-p/8-2s^{-40}$ it has eigenbasis condition at most $s^{31}$ and gap at least
$s^{-101}$. The event includes successful execution and the exact next tape position.
[Colbrook2026, Section 4]. -/
theorem measureReal_not_conservative_root_execution_le
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ}
    (htape : Ops.IsTapeLaw law ν ξ) {n sG : ℕ} (hlaw : law sG = gaussianReal 0 1)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : specNorm A ≤ 1)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (M : Ops.Machine ℝ)
    {u : ℝ} (hM : Ops.StdModel u id M) (hu : 0 ≤ u)
    (round : ℝ → ℝ) (hr : ∀ y, |round y - y| ≤ u * |y|)
    {O T : Type} [Ops.Has Ops.ScalarOp O] [Ops.Has Ops.IndexOp O] [Ops.Has Ops.SampleOp O]
    {I : Ops.Interp O T ℝ} (hscalar : Ops.IsScalar M I) (hcast : Ops.IsDimensionCast M I)
    (hsample : Ops.IsSample I) (m : Ops.Mem ℝ) {a q : ℕ × ℕ} (hlive : m.Live [a, q])
    (hinput : HoldsMatrix a B m.store) (hBA : specNorm (B - A) ≤ 2 * (n + 1 : ℕ) * u) :
    let N := n + 1
    let s : ℝ := 2 ^ schedule?.ceilLog (64 * N / (δ * p))
    u ≤ 1 / s ^ 2500 → m.store.get q.1 q.2 = some (1 / s ^ 4) →
    ν.real {ω | ¬Ops.Writes .total I (fun j k => round (ξ ω j k))
      (SmallEig.ginibrePerturb (O := O) (Q := T) sG) (Ops.Env.frame [N, 2] [a, q, a])
      (Ops.Store.inBlock a.1 a.2 (2 * (N * N))) (fun out =>
        out.pos = m.pos + 2 * (N * N) ∧ ∃ S : Matrix (Fin N) (Fin N) ℂ,
        HoldsMatrix a S out.store ∧ specNorm (S - A) ≤ (δ : ℝ) / 4 ∧
        ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
          S * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ s ^ 31 ∧
          ∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖d i - d j‖) m} ≤ 2 / s ^ 40 + (p : ℝ) / 8 := by
  intro N s huS hscale
  have hn : 0 < N := Nat.succ_pos _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨hs, hnS, hsp, hsδ, _⟩ := conservativeSchedule_scale_bounds hn hδ hδ' hp hp'
  change 256 ≤ s at hs
  change (N : ℝ) ≤ s at hnS
  change 128 * (N : ℝ) ≤ s * p at hsp
  change 128 * (N : ℝ) ≤ s * δ at hsδ
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hu1 : u ≤ 1 / 100 := huS.trans (one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith : (100 : ℝ) ≤ s) (by
      simpa using pow_le_pow_right₀ hs1 (by decide : 1 ≤ 2500))))
  have bud := root_roundoff_budget hs hNr hnS hu huS
  have hG := Computation.hasLaw_complexGaussianMatrix_windowFn htape hlaw m.pos N
  have raw := measureReal_not_ideal_root_le_of_hasLaw_complexGaussianMatrix hn hs hnS hG A hA
  have hsmall : 2 * (N : ℝ) * u ≤ 1 := by
    calc
      _ ≤ s * s * (1/s^2500) := by gcongr; linarith
      _ = 1/s^2498 := by field_simp
      _ ≤ 1 := by simpa using one_div_le_one_div_of_le one_pos (one_le_pow₀ (n := 2498) hs1)
  have hBn : specNorm B ≤ 2 := by
    have h := specNorm_add_le (B - A) A
    rw [sub_add_cancel] at h
    linarith only [h,hBA,hsmall,hA]
  have hroot := measureReal_not_rounded_input_root_of_ideal htape hlaw A B hBn hBA M hM hu hu1
    round hr
    (pos := m.pos) (γ := 1 / s ^ 4) (g := 1 / s ^ 100) (K := s ^ 30) (t := s / 4)
    (by positivity) (by positivity) (by positivity) (by positivity) raw bud.1
  have := htape.isProbabilityMeasure
  refine (measureReal_mono ?_).trans (hroot.trans (add_le_add le_rfl
    (norm_tail_at_scale (p := (p : ℝ)) hs (by linarith only [hsp,hNr]))))
  intro ω hfail hgood
  apply hfail
  obtain ⟨herr,V,d,hV,hVd,hκ,hgap⟩ := hgood
  refine (SmallEig.ginibrePerturb_writes_word hscalar hcast hsample (sG := sG) (nq := 2)
    (τ := fun j k => round (ξ ω j k)) hlive hinput hscale).mono le_rfl ?_
  intro out _ hout
  refine ⟨hout.1, _, hout.2, herr.trans (bud.2.trans ?_), V, d, hV, hVd, hκ.trans ?_, ?_⟩
  · rw [div_le_div_iff₀ hs0 (by norm_num)]
    linarith only [hsδ,hNr]
  · rw [pow_succ s 30]
    calc
      2 * s ^ 30 ≤ s * s ^ 30 := by gcongr; linarith
      _ = _ := mul_comm _ _
  · intro i j hij
    apply le_trans _ (hgap i j hij)
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ s 100]
    gcongr
    linarith

/-- After the last Gaussian perturbation word the two actual uniform tape positions
separate the spectrum of the stored root from every translated grid line. Countability
is needed only for the rounded Gaussian words, even when the arithmetic acts on reals. -/
theorem measureReal_close_grid_of_perturbWords {Ω W : Type} [MeasurableSpace Ω]
    [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ω}
    {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (ht : Ops.IsTapeLaw law μ ξ)
    {n pos gstream ustream : ℕ} (hunif : law ustream = volume.restrict (Set.Ioc 0 1))
    (M : Ops.Machine ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (round : ℝ → W) (hr : Measurable round) (dec : W → ℝ) {s : ℝ} (hs : 0 < s) :
    let q := pos + 2 * (n * n)
    let h := 8 / s ^ 102
    let root := fun ω => M.perturbWords γ A (fun j => dec (round (ξ ω (pos + j) gstream)))
    μ.real {ω | ∃ z ∈ spectrum ℂ (root ω), ∃ k : ℤ,
      |h * (ξ ω q ustream - k) - z.re| ≤ 2 / s ^ 105 ∨
      |h * (ξ ω (q + 1) ustream - k) - z.im| ≤ 2 / s ^ 105} ≤ n / s ^ 3 := by
  intro q h root
  let X := fun (ω : Ω) (j : Fin (2 * (n * n))) => round (ξ ω (pos + j) gstream)
  have hm : Measurable[Ops.Tape.past ξ q] X := by
    apply @measurable_pi_lambda _ _ _ (Ops.Tape.past ξ q) _ _
    intro j
    exact hr.comp (Ops.Tape.measurable_entry (S := Set.Iio q)
      (Nat.add_lt_add_left j.isLt pos) gstream)
  let extend := fun (w : Fin (2 * (n * n)) → W) (i : ℕ) =>
    if hi : i < 2 * (n * n) then dec (w ⟨i,hi⟩) else 0
  let decode := fun w => M.perturbWords γ A (extend w)
  have eq (ω : Ω) : decode (X ω) = root ω := by
    ext i j : 1
    have hij := Ops.Idx.add_lt_mul j.isLt i.isLt
    simp [decode, X, root, extend, Ops.Machine.perturbWords, hij,
      show 2 * (j.val * n + i.val) + 1 < 2 * (n * n) by omega]
  let r := (2 / s ^ 105) / h
  have hh : 0 < h := by dsimp [h]; positivity
  have hmarg : h * r = 2 / s ^ 105 := by dsimp only [r]; field_simp
  have bound := measureReal_exists_close_stored_spectrum_le ht hunif decode hm
    (a := fun ω => ξ ω q ustream) (b := fun ω => ξ ω (q+1) ustream) (g := h) hh
    (r := r) (by dsimp [r]; positivity) (e := 0) le_rfl (fun _ => by simp) (fun _ => by simp)
  simp only [eq, hmarg, add_zero] at bound
  refine bound.trans_eq ?_
  dsimp only [r,h]
  field_simp
  ring

/-- The native perturbation and the next two uniform draws jointly establish the
root invariant: successful completion, closeness to the input, a conditioned separated
eigenbasis and separation of those same eigenvalues from every ideal cut line.
[Colbrook2026, Sections 4–5]. -/
theorem measureReal_not_conservative_root_and_grid_le
    {Ω W : Type} [MeasurableSpace Ω] [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {ν : Measure Ω} {law : ℕ → Measure ℝ} {ξ : Ω → Ops.Tape ℝ} (ht : Ops.IsTapeLaw law ν ξ)
    {n gs us : ℕ} (hg : law gs = gaussianReal 0 1) (hunif : law us = volume.restrict (Set.Ioc 0 1))
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : specNorm A ≤ 1)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (M : Ops.Machine ℝ)
    {u : ℝ} (hM : Ops.StdModel u id M) (hu : 0 ≤ u)
    (round : ℝ → W) (hr : Measurable round) (dec : W → ℝ)
    (herr : ∀ y, |dec (round y) - y| ≤ u * |y|)
    {O T : Type} [Ops.Has Ops.ScalarOp O] [Ops.Has Ops.IndexOp O] [Ops.Has Ops.SampleOp O]
    {I : Ops.Interp O T ℝ} (hscalar : Ops.IsScalar M I) (hcast : Ops.IsDimensionCast M I)
    (hsample : Ops.IsSample I) (m : Ops.Mem ℝ) {a q : ℕ × ℕ} (hlive : m.Live [a, q])
    (hinput : HoldsMatrix a B m.store) (hBA : specNorm (B - A) ≤ 2 * (n + 1 : ℕ) * u) :
    let N := n + 1
    let s : ℝ := 2 ^ schedule?.ceilLog (64 * N / (δ * p))
    let h := 8 / s ^ 102
    let pos := m.pos + 2 * (N * N)
    u ≤ 1 / s ^ 2500 → m.store.get q.1 q.2 = some (1 / s ^ 4) →
    ν.real {ω | ¬Ops.Writes .total I (fun j k => dec (round (ξ ω j k)))
      (SmallEig.ginibrePerturb (O := O) (Q := T) gs) (Ops.Env.frame [N, 2] [a, q, a])
      (Ops.Store.inBlock a.1 a.2 (2 * (N * N))) (fun out =>
        out.pos = pos ∧ ∃ S : Matrix (Fin N) (Fin N) ℂ,
        HoldsMatrix a S out.store ∧ specNorm (S - A) ≤ (δ : ℝ) / 4 ∧
        ∃ (V : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℂ), IsUnit V ∧
          S * V = V * Matrix.diagonal d ∧ pseudoConditionNumber V ≤ s ^ 31 ∧
          (∀ i j, i ≠ j → 1 / s ^ 101 ≤ ‖d i - d j‖) ∧
          ∀ i (k : ℤ), 2 / s ^ 105 < |h * (ξ ω pos us - k) - (d i).re| ∧
            2 / s ^ 105 < |h * (ξ ω (pos + 1) us - k) - (d i).im|) m} ≤
      (2 / s ^ 40 + (p : ℝ) / 8) + N / s ^ 3 := by
  intro N s h pos huS hscale
  have hroot := measureReal_not_conservative_root_execution_le ht hg hδ hδ' hp hp' A hA B M hM hu
    (fun y => dec (round y)) herr hscalar hcast hsample m hlive hinput hBA huS hscale
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hgrid := measureReal_close_grid_of_perturbWords ht hunif (pos := m.pos) (gstream := gs) M B
    (1 / s ^ 4) round hr dec hs0
  have := ht.isProbabilityMeasure
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hroot hgrid))
  intro ω hfail
  by_contra h
  have hw := not_not.mp (fun h₁ => h (Or.inl h₁))
  have goodGrid := fun h₂ => h (Or.inr h₂)
  apply hfail
  have actual := SmallEig.ginibrePerturb_writes_word hscalar hcast hsample (sG := gs) (nq := 2)
    (τ := fun j k => dec (round (ξ ω j k))) hlive hinput hscale
  refine (hw.and actual).mono le_rfl ?_
  intro out _ ⟨⟨pp,S,hstore,herr',V,d,hV,hVd,hκ,hgap⟩,_,stored⟩
  refine ⟨pp,S,hstore,herr',V,d,hV,hVd,hκ,hgap,fun i k => ?_⟩
  have heq := hstore.eq_storedMatrix.trans stored.eq_storedMatrix.symm
  have heig := mem_spectrum_of_mul_eq_mul_diagonal hV hVd i
  rw [heq] at heig
  constructor
  · exact lt_of_not_ge fun hle => goodGrid ⟨d i, heig, k, Or.inl hle⟩
  · exact lt_of_not_ge fun hle => goodGrid ⟨d i, heig, k, Or.inr hle⟩

end NLAlib.SpectralSubdivision
