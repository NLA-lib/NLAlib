/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticThreshold
public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticCertified

/-!
# Schedule guarantees from the input requests

The five bounded searches terminate under explicit bounds on the public request and relative
roundoff. Their scalar results give the tolerance, sign threshold and two integer budgets
stored by the actual parameter routine.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.parameters` certifies the five words
  returned by the request program.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

private theorem eval_row {M : Machine ℝ} {N : ℕ} {r : Request.Row} {xs : List Request.Row}
    {w : Request.Words} {P : Request.Words → Prop} {v : ℝ}
    (row : r.expr.value M N w = some v)
    (rest : ∃ out, Request.evalRows M N xs (Function.update w r.dest (some v)) = some out ∧ P out) :
    ∃ out, Request.evalRows M N (r :: xs) w = some out ∧ P out := by
  simpa only [Request.evalRows,row,Option.bind_eq_bind,Option.bind_some] using rest

attribute [local irreducible] logValue

-- Unfolding the 61 register updates in the schedule requires additional reduction depth and fuel.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
-- Reducing the full register schedule checks every arithmetic row before the five log reads.
/-- Five successful log searches specify the final words of the request computation. -/
theorem compute_of_logs (M : Machine ℝ) (n a b : ℕ) (δ p v₁ v₂ v₃ v₄ v₅ : ℝ) :
    let fuel := 32 * (n + a + b + 16)
    let ε := toleranceWord M n δ
    let l := M.add v₁ (M.lit 5)
    let β := thresholdWord M n l ε p v₂
    logValue M fuel (M.div (M.lit 1) ε) = some v₁ →
    logValue M fuel (M.div (M.mul (M.lit 96) (M.mul (M.lit n)
      (min (M.lit n) (M.add l (M.lit 1))))) p) = some v₂ →
    logValue M fuel (M.div (M.mul (M.mul (M.mul (M.lit 12) (M.lit n)) l)
      (M.add l (M.lit 1))) p) = some v₃ →
    logValue M fuel (M.div (M.mul (M.lit 16) (M.lit n)) β) = some v₄ →
    logValue M fuel v₄ = some v₅ →
    ∃ w, Request.compute M n a b δ p = some w ∧ w .radius = some (M.lit 1) ∧
      w .eps = some ε ∧ w .beta = some β ∧ w .depth = some l ∧
      w .steps = some (stepWord M v₃ v₅) := by
  dsimp only
  intro r₁ r₂ r₃ r₄ r₅
  unfold Request.compute Request.rows
  repeat first
    | apply eval_row (by rfl)
    | apply eval_row (v := v₁) (by exact r₁)
    | apply eval_row (v := v₂) (by exact r₂)
    | apply eval_row (v := v₃) (by exact r₃)
    | apply eval_row (v := v₄) (by exact r₄)
    | apply eval_row (v := v₅) (by exact r₅)
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem threshold_le_one {n D : ℕ} {ε p : ℝ} (hn : 2 ≤ n)
    (hd : 16 ≤ D) (he : 0 < ε) (he1 : ε ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) :
    signThresholdBound n D ε p ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (16 : ℝ) ≤ D := by exact_mod_cast hd
  have e1 : 1 ≤ Real.exp 1 := by
    exact le_of_eq_of_le Real.exp_zero.symm (Real.exp_le_exp.mpr zero_le_one)
  have m1 : (1 : ℝ) ≤ min (n : ℝ) (D + 1) := le_min (by linarith) (by linarith)
  have m2 : (1 : ℝ) ≤ min (n : ℝ) (Real.exp 1) := le_min (by linarith) e1
  have dim : 1 ≤ √((n : ℝ) * min (n : ℝ) (D + 1) * min (n : ℝ) (Real.exp 1)) := by
    apply (Real.le_sqrt zero_le_one (by positivity)).2
    calc (1 : ℝ) ^ 2 = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have rn : 1 ≤ √(n : ℝ) := (Real.le_sqrt zero_le_one (by positivity)).2 (by linarith)
  have rt : 1 ≤ √(2 : ℝ) := by norm_num
  have sum : 1 ≤ 2 * √2 * √(n : ℝ) + √(Real.log (96 * n * min (n : ℝ) (D + 1)/p)) := by
    nlinarith [mul_le_mul rt rn zero_le_one (Real.sqrt_nonneg _),
      Real.sqrt_nonneg (Real.log (96 * n * min (n : ℝ) (D + 1)/p))]
  have root : √p ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one,by linarith⟩
  have factor : 0 ≤ 2 * (D : ℝ) - 1 := by linarith
  have den : (D : ℝ) ^ 2 ≤ 52 * (D : ℝ) ^ 2 * (2 * D-1)*
      √(n * min (n : ℝ) (D + 1) * min (n : ℝ) (Real.exp 1))*
      (2 * √2 * √(n : ℝ) + √(Real.log (96 * n * min (n : ℝ) (D + 1)/p))) := by
    calc (D : ℝ) ^ 2 = 1 * (D : ℝ) ^ 2 * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> first | positivity | linarith
  unfold signThresholdBound
  apply (div_le_one (lt_of_lt_of_le (by positivity : 0 < (D : ℝ) ^ 2) den)).mpr
  apply le_trans _ den
  calc ((D : ℝ)-1) ^ 2 * ε * √p ≤ (D : ℝ) ^ 2 * 1 * 1 := by gcongr <;> linarith
    _ = _ := by ring

/-- The numerical threshold bound fits the larger capacity used for the step search. -/
theorem thresholdFuel_lower (n a b : ℕ) :
    ((2 : ℝ)^(16*(n+a+b+16)))⁻¹ ≤ ((2 : ℝ)^thresholdBits n a b)⁻¹ := by
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ one_le_two
  have cap : orderBits n a b ≤ n+a+b+8 := by
    apply Nat.clog_le_of_le_pow
    have h : n + a + b < 2 ^ (n + a + b) := Nat.lt_two_pow_self
    rw [pow_add]; norm_num; omega
  unfold thresholdBits; omega

/-- From the dyadic request domain and a bound on scalar roundoff, the entire schedule
terminates, fits both index capacities, and supplies an admissible inner tolerance, threshold,
depth and iteration budget. All five words are obtained from the actual request calculation. -/
theorem parameters {M : Machine ℝ} {u δ p : ℝ} {n a b : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (lit : IsExactNatLit id M (max n 4)) (hn : 2 ≤ n)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64) :
    ∃ w ε β l c, Request.compute M n a b δ p = some w ∧
      w .radius = some 1 ∧ w .eps = some ε ∧ w .beta = some β ∧
      w .depth = some l ∧ w .steps = some c ∧
      LimitsFit n a b l c ∧ ScheduleAccuracy n δ p ε β l c ∧
      ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ ≤ β := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ap : 0 ≤ (a : ℝ) * u := by positivity
  have bp : 0 ≤ (b : ℝ) * u := by positivity
  have np : 0 ≤ (n : ℝ) * u := by positivity
  have raw := prec
  push_cast at raw
  have tight : u ≤ 1 / 10000 := by nlinarith
  have quarter : u ≤ 1 / 4 := by linarith
  have one : M.lit 1 = 1 := by simpa using lit 1 (by omega)
  let ε := toleranceWord M n δ
  have he := toleranceWord_bounds (n := n) hM quarter hδ
  have he0 : 0 < ε := he.1
  have heHi : ε ≤ (2 : ℝ)⁻¹ ^ 15 := he.2.1
  have he1 : ε ≤ 1 := heHi.trans (by norm_num)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  let fuel := 32 * (n + a + b + 16)
  obtain ⟨v₁,rv₁,hl0,hdepth,hlhi⟩ := depth_capacity (n := n) (b := b) hM hu hδ (by nlinarith)
  let l := M.add v₁ (M.lit 5)
  have hd : 16 ≤ ⌊l⌋₊ := thresholdDepth_min he0 heHi hdepth
  have hl : 6 ≤ l := by
    have f : (16 : ℝ) ≤ ⌊l⌋₊ := by exact_mod_cast hd
    linarith [Nat.floor_le (show 0 ≤ l from hl0)]
  have hl' : l ≤ (n : ℝ) + a + 33 := by
    have ht : (⌊l⌋₊ : ℝ) ≤ ((n + a + 32:ℕ) : ℝ) := by exact_mod_cast hlhi
    push_cast at ht
    linarith [Nat.lt_floor_add_one l]
  obtain ⟨v₂,rv₂,v₂lo,v₂hi⟩ := threshold_log_capacity (a := a) (n := n) hM hu hl0 hp
    (by nlinarith)
  let β := thresholdWord M n l ε p v₂
  have hlo : ((2 : ℝ) ^ (thresholdBits n a b))⁻¹ ≤ β :=
    thresholdWord_lower hM quarter (by omega) hl hl' v₂lo v₂hi hδ hp hp1
  have hhi : β ≤ signThresholdBound n ⌊l⌋₊ ε p :=
    thresholdWord_upper (fuel := fuel) hM hu tight (by dsimp [fuel]; push_cast; nlinarith)
      (by omega) hl0 hd he0 hp0 hp1 rv₂
  have hβ1 := hhi.trans (threshold_le_one hn hd he0 he1 hp0 hp1)
  obtain ⟨v₃,v₄,v₅,rv₃,rv₄,rv₅,hc0,hchi,hfuel⟩ :=
    steps_capacity hM hu hn (by linarith : 5 ≤ l) hl' hp hp1
      ((thresholdFuel_lower n a b).trans hlo) hβ1 prec
  obtain ⟨w,hw,hr,heps,hbeta,hlr,hcr⟩ :=
    compute_of_logs M n a b δ p v₁ v₂ v₃ v₄ v₅ rv₁ rv₂ rv₃ rv₄ rv₅
  exact ⟨w, ε, β, l, stepWord M v₃ v₅, hw, one ▸ hr, heps, hbeta, hlr, hcr,
    ⟨hl0,hlhi,hc0,hchi⟩,
    ⟨he0,heHi,toleranceWord_request hM (by linarith) n hδ0.le,hdepth,
      lt_of_lt_of_le (by positivity) hlo,hhi,hfuel⟩,hlo⟩

end NLAlib.SpectralBisection.RelativeAutomatic
