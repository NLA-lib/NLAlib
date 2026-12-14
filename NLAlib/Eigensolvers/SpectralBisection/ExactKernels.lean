/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Relative
public import NLAlib.Matrix.FinitePrecision.GridMachine

/-!
# Relative spectral bisection with exact kernels and rounded random words

Use the real scalar machine, exact matrix products and QR in the required range, and
round both random streams to a binary grid with unbounded exponents. The precision of the
random words can depend on the dimensions and tolerances. The interpretation and tape
law work simultaneously for all Hermitian inputs of the selected size.

## Main results

* `NLAlib.SpectralBisection.exists_relativeBisection_success` realizes the relative driver.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops MeasureTheory ProbabilityTheory Filter Topology FrobeniusScaling

private theorem grid_accuracy {t : ℕ} (ht : 0 < t)
    (hs : (1 + 3) * ((2 : ℝ)⁻¹ ^ t) ≤ 1 / 10) {B : ℝ}
    {F : FloatMachine ℝ ℝ ℂ} (hF : F.IsAccurate id 0 0 B (fun _ => 0) (fun _ => 0) 0) :
    (Ops.exactMachine.toFloatMachine id F.mm F.qr
      (Ops.exactMachine.uniformSample (Real.roundNearest t))
      (Ops.exactMachine.normalSample (Real.roundNearest t))).IsAccurate id
      ((1 + 1) * (2⁻¹ ^ t)) 0 B (fun _ => 0) (fun _ => 0) (2 * (1 + 3)) := by
  have hu : 0 ≤ (2 : ℝ)⁻¹ ^ t := by positivity
  have hr (x : ℝ) : |id (Real.roundNearest t x) - x| ≤ 1 * (2⁻¹ ^ t) * |x| := by
    rw [id, abs_sub_comm, one_mul]
    exact Real.abs_sub_roundNearest_le t x
  refine (stdModel_exact hu).isAccurate_toFloatMachine hu zero_le_one zero_le_one hs
    (exactModel_exactMachine.isExactNatLit 2) _ _ (fun v _ => hr v) ?_ ?_
    (fun x _ => hr x) F.mm F.qr _ _ ?_ ?_
  · intro v hv
    have h := (isTapeRounding_roundNearest ht () B).2 0 v hv
    change Real.roundNearest t (Real.roundNearest t v) ∈ Set.Icc (-1 : ℝ) 1 at h
    rwa [Real.roundNearest_roundNearest ht] at h
  · intro x y hy
    change |x * y| ≤ |x|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  · exact ⟨fun A C h => by simpa only [zero_mul] using hF.isMatMulErr.specNorm_mul_sub_le A C h,
      fun A hA h => by simpa only [zero_mul] using
        hF.isMatMulErr.specNorm_square_sub_complete_le A hA h⟩
  · intro m n A hA
    simpa only [zero_mul] using hF.isQRErr A hA

private theorem eventually_grid_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℕ in atTop, a * ((1 + 1) * (2⁻¹ ^ t)) ≤ b := by
  have ht : Tendsto (fun t : ℕ => a * ((1 + 1) * ((2 : ℝ)⁻¹ ^ t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul (1 + 1)).const_mul a
  exact ht.eventually (ge_mem_nhds hb)

/-- For every admissible depth, sign parameter and step count, there is a single dense
interpretation and a grid precision for the random words giving success probability at least
$1-p$ for each Hermitian input. The scalar arithmetic and in-range matrix kernels are exact.
No printed source. -/
private theorem exists_relativeBisection_success_of_depth (d : Fin 3 → ℕ) (hn : 1 ≤ d 0)
    {δ : ℚ} (hδ : 0 < δ) (small : δ ≤ 1)
    {p β : ℝ} (hp : 0 < p) (hpMax : p ≤ 1)
    (hDepth : bisectionDepth (bisectionTolerance (d 0) δ) ≤ d 1) (hBeta : 0 < β)
    (hBetaMax : β ≤ ((d 1 : ℝ) - 1) ^ 2 * (bisectionTolerance (d 0) δ) * √p /
      (52 * (d 1 : ℝ) ^ 2 * (2 * d 1 - 1) *
        √(d 0 * min (d 0 : ℝ) (d 1 + 1) * min (d 0 : ℝ) (Real.exp 1)) *
        (2 * √2 * √(d 0 : ℝ) + √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p)))))
    {steps : ℝ}
    (hSteps : steps = newtonSchulzSteps (p / (12 * d 0 * d 1 * (d 1 + 1)))
      (β / (16 * d 0)))
    (hFuel : steps ≤ d 2) :
    ∃ (t : ℕ) (F : FloatMachine ℝ ℝ ℂ) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ideal : Ω → Tape ℝ)
      (law : ℕ → Measure ℝ),
      0 < t ∧
      F.IsAccurate id 0 0 (16 * ((2 : ℝ) + d 0 + 2 * d 1 + 2 * √2 * √(d 0 : ℝ) +
        √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p)))) (fun _ => 0) (fun _ => 0) 0 ∧
      (∀ x, (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) Ops.exactMachine id
        (EntryCodec.pair ℝ) F.mm F.qr
        (Dense.resources (fun _ ds => ds.foldr max 0) (fun _ _ => 0))).contracts d x I) ∧
      IsTapeLaw law P ideal ∧
      (∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) ∧
      ∀ A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ, A.IsHermitian →
        1 - p ≤ P.real {ω | ∃ Q v, relativeBisection d I
          (Dense.resources (fun _ ds => ds.foldr max 0) (fun _ _ => 0))
          (roundTape (Real.roundNearest t) (Real.roundNearest t) (ideal ω))
          id A δ β = some (Q,v) ∧
          IsApproxDiagonalization A Q v ((δ : ℝ) * specNorm A) ((δ : ℝ) / 3)} := by
  have hd : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let N : ℝ := d 0
  let L : ℝ := d 1
  let c := 4 * (0 : ℝ) + 10 + 10 * √N
  let B := 16 * (2 + N + 2 * L + 2 * √2 * √N +
    √(Real.log (96 * N * min N (L + 1) / p)))
  obtain ⟨t, ht, hs, hnorm, hload, hsig, hstop, hdef⟩ := ((eventually_gt_atTop 0).and
    ((eventually_grid_le 2 (show (0 : ℝ) < 1 / 10 by norm_num)).and
    ((eventually_grid_le (2 * N ^ 2 + 2) (show (0 : ℝ) < 1 / 2 by norm_num)).and
    ((eventually_grid_le (2 * N) (half_pos hd)).and
    ((eventually_grid_le (146 * N * L * (L + 1) * c) (mul_pos hp hBeta)).and
    ((eventually_grid_le (2048 * (N + steps + 1) * c) hBeta).and
      (eventually_grid_le (16 * (4 * 0 + 4 * √N * (2 * (1 + 3) + 1) + 2 * 0 + 1))
        hBeta))))))).exists
  obtain ⟨F, hF⟩ := exists_floatMachine_isAccurate 0 B
    (μM := fun _ => 0) (μQ := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) 0
  have ha := grid_accuracy ht (by linarith) hF
  let model := Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) Ops.exactMachine
    id (EntryCodec.pair ℝ) F.mm F.qr
    (Dense.resources (fun _ ds => ds.foldr max 0) (fun _ _ => 0))
  obtain ⟨I, hI⟩ := model.realize d rfl (unitRadiusInput d 0 0 β)
  obtain ⟨law, hlaw, hStream⟩ := exists_law_distributionStream
  obtain ⟨Ω, mΩ, P, ideal, hTape⟩ := exists_isTapeLaw law
  have := hTape.isProbabilityMeasure
  refine ⟨t, F, I, Ω, mΩ, P, ideal, law, ht, hF, fun _ => hI, hTape, hStream, ?_⟩
  intro A hA
  have hu : 0 ≤ (1 + 1) * ((2 : ℝ)⁻¹ ^ t) := by positivity
  have hr := measurable_roundNearest t
  have hc := Real.countable_range_roundNearest t
  refine relativeBisection_success Ops.exactMachine F.mm F.qr _ _ id d
    (exactModel_exactMachine.isExactNatLit _) hn monotone_id (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) _ _ ha hr hr hc hc monotone_const monotone_const le_rfl le_rfl
    (by norm_num) id (stdModel_exact hu) hu (fun x => ?_) A hA hδ small
    hnorm (Or.inr ⟨fun _ => rfl, hload⟩) hp hpMax hDepth hBeta hBetaMax
    hSteps hsig hstop hdef hFuel le_rfl ?_
    le_rfl I (fun _ => hI) hTape hStream
  · simp only [id_eq, sub_self, abs_zero]
    positivity
  · rw [zero_mul]
    exact le_min (Real.sqrt_nonneg _) (le_min (by exact_mod_cast (tolerance_pos _ hδ).le)
      (by positivity))

/-- For each size $n\ge 1$, relative tolerance $0<\delta\le1$ and failure budget
$0<p\le1$, there are a depth, step budget, positive sign parameter and grid precision
that work for every Hermitian input. With exact scalar arithmetic, exact kernels in the
stated range and rounded tape words, the driver returns a diagonalization with residual
at most $\delta\|\mathbf{A}\|_2$ and basis error at most $\delta/3$ with probability
at least $1-p$ for each input. The matrix work charge is the largest dimension.
No printed source. -/
theorem exists_relativeBisection_success {n : ℕ} (hn : 1 ≤ n)
    {δ : ℚ} (hδ : 0 < δ) (small : δ ≤ 1) {p : ℝ} (hp : 0 < p) (hpMax : p ≤ 1) :
    ∃ (depth fuel : ℕ) (β : ℝ), 0 < β ∧
    let d : Fin 3 → ℕ := ![n, depth, fuel]
    ∃ (t : ℕ) (F : FloatMachine ℝ ℝ ℂ) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ideal : Ω → Tape ℝ)
      (law : ℕ → Measure ℝ),
      0 < t ∧
      F.IsAccurate id 0 0 (16 * ((2 : ℝ) + d 0 + 2 * d 1 + 2 * √2 * √(d 0 : ℝ) +
        √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p)))) (fun _ => 0) (fun _ => 0) 0 ∧
      (∀ x, (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) Ops.exactMachine id
        (EntryCodec.pair ℝ) F.mm F.qr
        (Dense.resources (fun _ ds => ds.foldr max 0) (fun _ _ => 0))).contracts d x I) ∧
      IsTapeLaw law P ideal ∧
      (∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) ∧
      ∀ A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ, A.IsHermitian →
        1 - p ≤ P.real {ω | ∃ Q v, relativeBisection d I
          (Dense.resources (fun _ ds => ds.foldr max 0) (fun _ _ => 0))
          (roundTape (Real.roundNearest t) (Real.roundNearest t) (ideal ω))
          id A δ β = some (Q,v) ∧
          IsApproxDiagonalization A Q v ((δ : ℝ) * specNorm A) ((δ : ℝ) / 3)} := by
  let ε := bisectionTolerance n δ
  let L := bisectionDepth ε
  have he : 0 < ε := lt_min (by exact_mod_cast tolerance_pos n hδ) (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (5 : ℝ) ≤ L := by
    exact_mod_cast (show 5 ≤ L from Nat.le_add_left _ _)
  have hL' : (0 : ℝ) < L := by linarith
  let β := ((L : ℝ) - 1) ^ 2 * ε * √p /
    (52 * (L : ℝ) ^ 2 * (2 * L - 1) *
      √(n * min (n : ℝ) (L + 1) * min (n : ℝ) (Real.exp 1)) *
      (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * min (n : ℝ) (L + 1) / p))))
  have hb : 0 < β := by
    have ha : 0 < (L : ℝ) - 1 := by linarith
    have hc : 0 < 2 * (L : ℝ) - 1 := by linarith
    unfold β
    positivity
  let s := newtonSchulzSteps (p / (12 * n * L * (L + 1))) (β / (16 * n))
  refine ⟨L, ⌈s⌉₊, β, hb, ?_⟩
  exact exists_relativeBisection_success_of_depth ![n, L, ⌈s⌉₊] hn hδ small hp hpMax
    le_rfl hb le_rfl (steps := s) rfl (Nat.le_ceil s)

end NLAlib.SpectralBisection
