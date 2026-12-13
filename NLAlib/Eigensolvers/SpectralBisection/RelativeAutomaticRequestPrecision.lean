/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequestSearch

/-!
# Precision for search-selected request indices

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.ParameterPrecision.of_le` transfers a precision
  budget stated at upper bounds for the searches to the two actual indices.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic

/-- The numerical hypotheses at upper bounds for the two request indices suffice at any
smaller indices, for nonnegative unit roundoff and failure probability. -/
theorem ParameterPrecision.of_le {n a b A B : ℕ} {δ p u bound cN : ℝ}
    {muM muQ : ℕ → ℝ} (h : ParameterPrecision n A B δ p u bound cN muM muQ)
    (ha : a ≤ A) (hb : b ≤ B) (hu : 0 ≤ u) (hp : 0 ≤ p) :
    ParameterPrecision n a b δ p u bound cN muM muQ := by
  have hm := h.multiplication_nonneg
  have he : ((2 : ℝ) ^ (thresholdBits n A B))⁻¹ ≤
      ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ one_le_two
    unfold thresholdBits orderBits
    gcongr
  refine ⟨h.norm, h.scaling, ?_, hm, ?_, ?_, h.subspace.trans he, ?_⟩
  · apply le_trans _ h.selection
    gcongr
  · apply le_trans _ (h.shift.trans (mul_le_mul_of_nonneg_left he hp))
    gcongr
  · apply le_trans _ (h.iterations.trans he)
    gcongr
  · apply le_trans _ h.magnitude
    gcongr

-- The six polynomial comparisons share the same roundoff envelope.
set_option maxHeartbeats 800000 in
-- The proof normalizes each comparison before applying the shared bound.
/-- One roundoff bound suffices for all six numerical inequalities of the automatic driver.
The kernel magnitude range is a separate hypothesis. -/
theorem ParameterPrecision.of_roundoff {n a b : ℕ} {δ p u bound cN : ℝ}
    {muM muQ : ℕ → ℝ} (hu : 0 ≤ u) (hp1 : p ≤ 1)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hm : 0 ≤ muM n) (hq : 0 ≤ muQ n) (hc : 0 ≤ cN)
    (roundoff : let S : ℝ := n + a + b + 16
                let K := 1 + muM n + muQ n + √(n : ℝ) * (cN + 1)
                u ≤ p * ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ / (2^14 * S^3 * K))
    (range : let L : ℝ := n + a + 32
             16 * (2 + n + 2 * L + 2 * √2 * √(n : ℝ) + √(Real.log (96 * n * n / p))) ≤ bound) :
    ParameterPrecision n a b δ p u bound cN muM muQ := by
  let S : ℝ := n + a + b + 16
  let K := 1 + muM n + muQ n + √(n : ℝ) * (cN + 1)
  let t := ((2 : ℝ) ^ (thresholdBits n a b))⁻¹
  have s : 1 ≤ S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have k : 1 ≤ K := by
    dsimp [K]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (by linarith : 0 ≤ cN + 1)]
  have ks : √(n : ℝ) ≤ K := by dsimp [K]; nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hc]
  have nS : (n : ℝ) ≤ S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have L : (n : ℝ) + a + 32 ≤ 2*S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have C : (n : ℝ) + (16*a + 32*n + 8*b + 512) + 1 ≤ 34*S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have g : 4*muM n + 10 + 10*√(n : ℝ) ≤ 10*K := by
    dsimp [K] at *; nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hc, Real.sqrt_nonneg (n : ℝ)]
  have sub : 4*muQ n + 4*√(n : ℝ)*(cN+1) + 2*muM n + 1 ≤ 4*K := by dsimp [K]; linarith
  have tδ : t ≤ δ :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two
      (by unfold thresholdBits; omega : a ≤ thresholdBits n a b))).trans hδ
  have t1 : t ≤ 1 := by dsimp [t]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  have R : (2^14 * S^3 * K) * u ≤ p*t := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)^14*S^3*K)).mp roundoff
  have P := (mul_le_mul_of_nonneg_right hp1 t0)
  rw [one_mul] at P
  have r := R.trans P
  have s2 : S ≤ S^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr s) (by linarith only [s] : 0 ≤ S)]
  have s3 : S^2 ≤ S^3 := by linarith only [mul_nonneg (sub_nonneg.mpr s) (sq_nonneg S)]
  have w : S^3 ≤ S^3*K := by linarith only [mul_nonneg (sub_nonneg.mpr k) (by positivity : 0 ≤ S^3)]
  have wK : K ≤ S^3*K := by
    linarith only [mul_nonneg (by linarith only [s,s2,s3] : 0 ≤ S^3-1)
      (by linarith only [k] : 0 ≤ K)]
  have sk : S*K ≤ S^3*K := mul_le_mul_of_nonneg_right (s2.trans s3) (by linarith)
  have s16 : 16 ≤ S := by
    dsimp [S]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have absorb : 256 * (S*K) ≤ S^3*K := by
    have square := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) s16 2
    have cubic := mul_le_mul_of_nonneg_right square (show 0 ≤ S by linarith)
    have weighted := mul_le_mul_of_nonneg_right cubic (show 0 ≤ K by linarith)
    linarith only [weighted]
  refine ⟨?_, ?_, ?_, hm, ?_, ?_, ?_, range⟩
  · have N := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) nS 2
    have h : (2*(n:ℝ)^2+2)*2 ≤ 2^14*S^3*K := by linarith only [N,s,s2,s3,w]
    linarith only [mul_le_mul_of_nonneg_right h hu, r.trans t1]
  · apply (le_div_iff₀ (by positivity)).mpr
    have h : 1024*(√(n:ℝ)+1) ≤ 2^14*S^3*K := by linarith only [ks,k,wK]
    simpa [mul_comm u] using (mul_le_mul_of_nonneg_right h hu).trans (r.trans tδ)
  · push_cast
    change (32*S+10)*u ≤ 1/64
    have h : 64*(32*S+10) ≤ 2^14*S^3*K := by linarith only [s,s2,s3,w]
    linarith only [mul_le_mul_of_nonneg_right h hu, r.trans t1]
  · dsimp only
    have h : 146*(n:ℝ)*(n+a+32)*(n+a+32+1)*(4*muM n+10+10*√(n:ℝ)) ≤
        146*S*(2*S)*(3*S)*(10*K) := by gcongr; linarith
    apply le_trans (mul_le_mul_of_nonneg_right (h.trans ?_) hu) R
    linarith only [show 0 ≤ S^3*K by positivity]
  · dsimp only
    have h : 2048*((n:ℝ)+(16*a+32*n+8*b+512)+1)*(4*muM n+10+10*√(n:ℝ)) ≤
        2048*(34*S)*(10*K) := by gcongr
    apply le_trans (mul_le_mul_of_nonneg_right (h.trans ?_) hu) r
    linarith only [absorb, sk, wK, k]
  · apply le_trans (mul_le_mul_of_nonneg_right
      (show 16*_ ≤ 2^14*S^3*K by linarith only [sub,k,wK]) hu) r

/-- A sufficient significand precision for the automatic routine, in bits. -/
noncomputable def precisionBits (n : ℕ) (ε δ m q cN : ℝ) : ℝ :=
  let S : ℕ := n + 4 * ⌈Real.logb 2 ε⁻¹⌉₊ + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 16
  let K := 1 + m + q + √(n : ℝ) * (cN + 1)
  (thresholdBits n (4*⌈Real.logb 2 ε⁻¹⌉₊) (4*⌈Real.logb 2 δ⁻¹⌉₊) : ℝ) + 14 +
    Real.logb 2 (K * (S : ℝ)^3 / δ)

/-- Magnitude through which the product, QR and Gaussian error laws must apply. -/
noncomputable def requiredRange (n : ℕ) (ε δ : ℝ) : ℝ :=
  let L : ℝ := n + 4 * (⌈Real.logb 2 ε⁻¹⌉₊ : ℝ) + 32
  16 * (2 + n + 2 * L + 2 * √2 * √(n : ℝ) + √(Real.log (96 * n * n / δ)))

/-- The single log-roundoff condition implies the numerical budget at the internal search
capacities. At zero roundoff the logarithmic premise is vacuous. -/
theorem ParameterPrecision.of_logRoundoff {n : ℕ} {δ p u bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hu : 0 ≤ u) (hδ : 0 < δ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : 0 ≤ muM n) (hq : 0 ≤ muQ n) (hc : 0 ≤ cN)
    (bits : 0 < u → precisionBits n δ p (muM n) (muQ n) cN ≤ Real.logb 2 u⁻¹)
    (range : requiredRange n δ p ≤ bound) :
    ParameterPrecision n (4 * ⌈Real.logb 2 δ⁻¹⌉₊) (4 * ⌈Real.logb 2 p⁻¹⌉₊)
      δ p u bound cN muM muQ := by
  apply ParameterPrecision.of_roundoff hu hp1 _ hm hq hc
  · let S := n + 4 * ⌈Real.logb 2 δ⁻¹⌉₊ + 4 * ⌈Real.logb 2 p⁻¹⌉₊ + 16
    let K := 1 + muM n + muQ n + √(n : ℝ) * (cN + 1)
    have hK : 0 < K := by dsimp [K]; positivity
    have hS : 0 < (S : ℝ) := by dsimp [S]; positivity
    have castS : (S : ℝ) = (n : ℝ) + (4 * ⌈Real.logb 2 δ⁻¹⌉₊ : ℕ) +
        (4 * ⌈Real.logb 2 p⁻¹⌉₊ : ℕ) + 16 := by simp [S]
    dsimp only
    rw [← castS]
    let E := thresholdBits n (4*⌈Real.logb 2 δ⁻¹⌉₊) (4*⌈Real.logb 2 p⁻¹⌉₊)
    change u ≤ p * ((2 : ℝ)^E)⁻¹ / (2^14 * (S : ℝ)^3 * K)
    rcases hu.eq_or_lt with h | h
    · rw [← h]; positivity
    · apply (Real.logb_le_logb one_lt_two h (by positivity)).mp
      have H := bits h
      change (E : ℝ)+14+Real.logb 2 (K*(S : ℝ)^3/p) ≤ Real.logb 2 u⁻¹ at H
      simp (disch := positivity) only [Real.logb_div, Real.logb_mul, Real.logb_inv,
        Real.logb_pow, Real.logb_self_eq_one one_lt_two] at H ⊢
      push_cast at H ⊢
      linarith only [H]
  · simpa [requiredRange] using range
  · exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two
      (by omega : ⌈Real.logb 2 δ⁻¹⌉₊ ≤ 4 * ⌈Real.logb 2 δ⁻¹⌉₊))).trans (request_dyadic_capacity hδ)

/-- A deterministic crossing index for a stored request. Its existence and its value depend
only on the machine and the request, so selecting it never conditions on a random tape. -/
structure RequestCrossing (M : Ops.Machine ℝ) (x : ℝ) (j : ℕ) : Prop where
  /-- Every earlier guard requests another doubling. -/
  before : ∀ i < j, requestPower M x i < 1
  /-- The terminal guard stops. -/
  reached : 1 ≤ requestPower M x j
  /-- Passing twice the crossing index to the solver admits the original request. -/
  admits : ((2 : ℝ) ^ (2 * j))⁻¹ ≤ x
  /-- Actual rounds are bounded in terms of the input alone. -/
  rounds : j ≤ 2 * ⌈Real.logb 2 x⁻¹⌉₊

/-- Positive inputs and a precision budget in the original requests give two tape-independent
search counts. The resulting capacities satisfy the inner solver's numerical hypotheses. -/
theorem ParameterPrecision.crossings {u : ℝ} (F : Arithmetic u) {n : ℕ}
    {δ p bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (prec : ParameterPrecision n (4 * ⌈Real.logb 2 δ⁻¹⌉₊) (4 * ⌈Real.logb 2 p⁻¹⌉₊)
      δ p u bound cN muM muQ) (hδ : 0 < δ) (hp : 0 < p) :
    ∃ i j, RequestCrossing F.machine δ i ∧ RequestCrossing F.machine p j ∧
      ParameterPrecision n (2*i) (2*j) δ p u bound cN muM muQ := by
  have hu : u ≤ 1/4 := by
    have h := prec.norm
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) F.nonnegative]
  obtain ⟨i, hi, iearly, istep, irange⟩ := request_search_stops F.accurate hu hδ
  obtain ⟨j, hj, jearly, jstep, jrange⟩ := request_search_stops F.accurate hu hp
  exact ⟨i, j, ⟨iearly, istep, irange, hi⟩, ⟨jearly, jstep, jrange, hj⟩,
    prec.of_le (by omega) (by omega) F.nonnegative hp.le⟩

end NLAlib.SpectralBisection.RelativeAutomatic
