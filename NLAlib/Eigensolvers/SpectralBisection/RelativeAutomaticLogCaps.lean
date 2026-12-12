/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticParameters

/-!
# Logarithmic bounds for the stored bisection budgets

The first rounded doubling search sees a reciprocal tolerance polynomial in the order
and in the reciprocal request. The shift search sees a polynomial in the order, depth
and reciprocal failure probability. The last search takes the logarithm of a word already
bounded by the search fuel.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.parameters_logCaps` bounds the two stored
  index words obtained by the actual request program at unit roundoff `u`.
-/
@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- Bound on the recursion depth in terms of the order and the tolerance request bits. -/
def requestDepthCap (n a : ℕ) : ℕ := a + Nat.clog 2 (n + 1) + 34

/-- Bound on Newton–Schulz steps in terms of the order and the two request bit counts. -/
def requestStepCap (n a b : ℕ) : ℕ :=
  2 * b + 7 * Nat.clog 2 (n + a + b + 16) + 54

private theorem word_range {M : Machine ℝ} {u x v : ℝ} {f : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (prec : ((f : ℝ) + 10) * u ≤ 1 / 64)
    (run : logValue M f x = some v) : 0 ≤ v ∧ v ≤ (f : ℝ) + 3 := by
  classical
  unfold logValue at run
  split at run
  next h =>
    obtain rfl := Option.some.inj run
    have hj : (Nat.find h : ℝ) ≤ f := by exact_mod_cast (Nat.find_spec h).1
    have close : ((Nat.find h : ℝ) + 2) * u ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (Nat.find h : ℝ) + 2 ≤ f + 10) hu
      linarith
    constructor
    · linarith [logBudget_margin hM hu (Nat.find h) close, Nat.cast_nonneg (Nat.find h) (α := ℝ)]
    · linarith [logBudget_upper hM hu (Nat.find h) close]
  next => contradiction

attribute [local irreducible] logValue

private theorem word_le_exponent {M : Machine ℝ} {u x v : ℝ} {f e : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (prec : ((f : ℝ) + 10) * u ≤ 1 / 64)
    (run : logValue M f x = some v) (hx : x ≤ 2 ^ e) : v ≤ (e : ℝ) + 4 := by
  by_cases fits : e + 1 ≤ f
  · have hef : (e : ℝ) ≤ f := by exact_mod_cast (show e ≤ f by omega)
    have close := mul_le_mul_of_nonneg_right (add_le_add_left hef 10) hu
    obtain ⟨z, hz, -, hi⟩ := exists_logValue_eq_some_and_le hM hu hx fits (by linarith)
    rwa [Option.some.inj (hz.symm.trans run)] at hi
  · have hef : (f : ℝ) ≤ e := by exact_mod_cast (show f ≤ e by omega)
    linarith [(word_range hM hu prec run).2]

private theorem depth_word_le {M : Machine ℝ} {u δ v : ℝ} {n a f : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (prec : ((f : ℝ) + 10) * u ≤ 1 / 64)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ)
    (run : logValue M f (M.div (M.lit 1) (toleranceWord M n δ)) = some v)
    (hv : 0 ≤ v) : M.add v (M.lit 5) ≤ requestDepthCap n a := by
  have hfu : 0 ≤ (f : ℝ) * u := by positivity
  have u4 : u ≤ 1 / 4 := by nlinarith
  have e := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
  have hx := (toleranceWord_bounds_of_order hM u4 hδ e).2.2
  have bound := word_le_exponent hM hu prec run hx
  have budget := (word_range hM hu prec run).2
  have h5 := lit_interval hM u4 5 (by norm_num)
  norm_num at h5
  have sum : 0 ≤ v + M.lit 5 := by linarith [h5.1]
  have r := hM.add v (M.lit 5)
  simp only [id_eq, abs_of_nonneg sum, abs_le] at r
  have close := mul_le_mul_of_nonneg_left (by linarith [h5.2] : v + M.lit 5 ≤ f + 13) hu
  unfold requestDepthCap
  push_cast at bound ⊢
  nlinarith [r.2, h5.2]

private theorem shift_word_le {M : Machine ℝ} {u l p v : ℝ} {n a b : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (hl : 0 ≤ l) (hl' : l ≤ (n : ℝ) + a + 33)
    (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    (run : logValue M (32 * (n + a + b + 16))
      (M.div (M.mul (M.mul (M.mul (M.lit 12) (M.lit n)) l) (M.add l (M.lit 1))) p)
      = some v) : v ≤ 3 * (Nat.clog 2 (n + a + b + 16) : ℝ) + b + 19 := by
  let m := n + a + b + 16
  let q := Nat.clog 2 m
  have qm : (m : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) m
  have m16 : (16 : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
  have nm : (n : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
  have lm : l ≤ m + (17 : ℝ) := by dsimp [m]; push_cast; linarith
  change (32 * (m : ℝ) + 10) * u ≤ 1 / 64 at prec
  have mu : 0 ≤ (m : ℝ) * u := by positivity
  have u4 : u ≤ 1 / 4 := by nlinarith
  have litN := lit_interval hM u4 n (by positivity)
  have lit12 := lit_interval hM u4 12 (by norm_num)
  have lit1 := lit_interval hM u4 1 (by norm_num)
  push_cast at litN
  norm_num at lit12 lit1
  have N : Below (q + 1) (M.lit n) := by
    refine ⟨(by positivity : 0 ≤ (n : ℝ) / 2).trans litN.1, ?_⟩
    rw [pow_succ]; linarith [litN.2]
  have C : Below 5 (M.lit 12) := ⟨by linarith [lit12.1], by norm_num; linarith [lit12.2]⟩
  have L : Below (q + 2) l := by refine ⟨hl, ?_⟩; rw [pow_add]; norm_num; linarith
  have plus := relative_interval (hM.add l (M.lit 1)) (by simp; linarith [lit1.1]) u4
  simp only [id_eq] at plus
  have L1 : Below (q + 3) (M.add l (M.lit 1)) := by
    refine ⟨by linarith [plus.1, lit1.1], ?_⟩
    rw [pow_add]; norm_num; linarith [plus.2, lit1.2]
  have hx := (below_div hM u4 (below_mul hM u4 (below_mul hM u4
    (below_mul hM u4 C N) L) L1) hp).2
  have out := word_le_exponent hM hu (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using prec)
    run hx
  change v ≤ 3 * (q : ℝ) + b + 19
  push_cast at out
  linarith

private theorem nested_word_le {M : Machine ℝ} {u x t w : ℝ} {m : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (hm : 16 ≤ m)
    (prec : (32 * (m : ℝ) + 10) * u ≤ 1 / 64)
    (r1 : logValue M (32 * m) x = some t) (r2 : logValue M (32 * m) t = some w) :
    w ≤ (Nat.clog 2 m : ℝ) + 10 := by
  have hp : (((32 * m : ℕ) : ℝ) + 10) * u ≤ 1 / 64 := by simpa using prec
  have hi := (word_range hM hu hp r1).2
  have m16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have qm : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 m) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) m
  have H : t ≤ (2 : ℝ) ^ (Nat.clog 2 m + 6) := by
    rw [pow_add]; norm_num; push_cast at hi; linarith
  have res := word_le_exponent hM hu hp r2 H
  push_cast at res
  linarith

/-- The rounded request computation succeeds and stores a depth and Newton–Schulz step
count bounded by the two input-only logarithmic caps. -/
theorem parameters_logCaps {M : Machine ℝ} {u δ p : ℝ} {n a b : ℕ}
    (hM : StdModel u id M) (hu : 0 ≤ u) (hn : 2 ≤ n)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64) :
    ∃ w l c, Request.compute M n a b δ p = some w ∧
      w .depth = some l ∧ w .steps = some c ∧
      l ≤ (requestDepthCap n a : ℝ) ∧ c ≤ (requestStepCap n a b : ℝ) := by
  let m := n + a + b + 16
  let f := 32 * m
  have raw := prec
  push_cast at raw
  have au : 0 ≤ (a : ℝ) * u := by positivity
  have bu : 0 ≤ (b : ℝ) * u := by positivity
  have nu : 0 ≤ (n : ℝ) * u := by positivity
  have u4 : u ≤ 1 / 4 := by nlinarith
  have mp : 16 ≤ m := by dsimp [m]; omega
  have fp : ((f : ℝ) + 10) * u ≤ 1 / 64 := by simpa [f, m] using prec
  let ε := toleranceWord M n δ
  obtain ⟨v₁, r₁, l0, ld, lh⟩ := depth_capacity (n := n) (b := b) hM hu hδ (by nlinarith)
  let l := M.add v₁ (M.lit 5)
  have tol := toleranceWord_bounds (n := n) hM u4 hδ
  have hd := thresholdDepth_min tol.1 tol.2.1 ld
  have l6 : 6 ≤ l := by
    have hD : (16 : ℝ) ≤ ⌊l⌋₊ := by exact_mod_cast hd
    linarith [Nat.floor_le (show 0 ≤ l from l0)]
  have lhi : l ≤ (n : ℝ) + a + 33 := by
    have hD : (⌊l⌋₊:ℝ) ≤ ((n + a + 32 : ℕ) : ℝ) := by exact_mod_cast lh
    push_cast at hD
    linarith [Nat.lt_floor_add_one l]
  obtain ⟨v₂, r₂, v₂lo, v₂hi⟩ := threshold_log_capacity (a := a) (n := n) hM hu l0 hp
    (by nlinarith)
  let β := thresholdWord M n l ε p v₂
  have βlo : ((2 : ℝ) ^ (16 * m))⁻¹ ≤ β := (thresholdFuel_lower n a b).trans
    (thresholdWord_lower hM u4 (by omega) l6 lhi v₂lo v₂hi hδ hp hp1)
  obtain ⟨v₃, r₃, v₃lo, v₃hi⟩ := shift_log_capacity hM hu l0 lhi hp (by nlinarith)
  obtain ⟨t, w, r₄, r₅, -, wlo, whi⟩ := nested_log_capacity hM hu
    (show n ≤ m by dsimp [m]; omega) mp βlo prec
  obtain ⟨out, run, -, -, -, rDepth, rSteps⟩ :=
    compute_of_logs M n a b δ p v₁ v₂ v₃ t w r₁ r₂ r₃ r₄ r₅
  have vlo := (word_range hM hu fp r₁).1
  have vhi := shift_word_le hM hu l0 lhi hp prec r₃
  have wsh := nested_word_le hM hu mp prec r₄ r₅
  have step := stepWord_bounds_at_logs hM hu mp v₃lo
    (by dsimp [m]; push_cast; linarith) wlo whi prec
  refine ⟨out, l, stepWord M v₃ w, run, rDepth, rSteps, depth_word_le hM hu fp hδ r₁ vlo, ?_⟩
  unfold requestStepCap
  dsimp only [m] at wsh
  push_cast
  linarith [step.2]

/-- The index conversions used by a successful run satisfy the logarithmic input bounds. -/
theorem index_logCaps_of_compute {M : Machine ℝ} {u δ p l c : ℝ} {n a b : ℕ}
    {w : Request.Words} (hM : StdModel u id M) (hu : 0 ≤ u) (hn : 2 ≤ n)
    (hδ : ((2 : ℝ) ^ a)⁻¹ ≤ δ) (hp : ((2 : ℝ) ^ b)⁻¹ ≤ p) (hp1 : p ≤ 1)
    (prec : (32 * ((n + a + b + 16 : ℕ) : ℝ) + 10) * u ≤ 1 / 64)
    (run : Request.compute M n a b δ p = some w) (depth : w .depth = some l)
    (steps : w .steps = some c) :
    ⌊l⌋₊ ≤ requestDepthCap n a ∧ ⌊c⌋₊ ≤ requestStepCap n a b := by
  obtain ⟨w', l', c', hw, hl, hc, boundL, boundC⟩ :=
    parameters_logCaps hM hu hn hδ hp hp1 prec
  obtain rfl := Option.some.inj (hw.symm.trans run)
  obtain rfl := Option.some.inj (hl.symm.trans depth)
  obtain rfl := Option.some.inj (hc.symm.trans steps)
  exact ⟨Nat.floor_le_of_le boundL, Nat.floor_le_of_le boundC⟩

end NLAlib.SpectralBisection.RelativeAutomatic
