/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticRequestPrecision

/-!
# Growth of the sufficient precision for automatic Shah diagonalization

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.precisionBits_le_log_request` bounds the
  search-length contribution by a logarithm of the requested bits.
* `NLAlib.SpectralBisection.RelativeAutomatic.precisionBits_le_log` gives a uniform affine
  bound in the logarithms of the input requests and the kernel error coefficients.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic

/-- A ceiling-free precision bound that retains logarithmic dependence on the search
length inside the dimension term. The same estimate applies to both kernel models. -/
theorem precisionBits_le_log_request {n : ℕ} {ε δ m q cN : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 ≤ m) (hq : 0 ≤ q) (hc : 0 ≤ cN) :
    let L := Real.logb 2 (ε * δ)⁻¹
    let K := 1 + m + q + √(n : ℝ) * (cN + 1)
    precisionBits n ε δ m q cN ≤
      86 + 4*Real.logb 2 ε⁻¹ + 3*Real.logb 2 δ⁻¹ +
        9*Real.logb 2 (2*n + 4*L + 72) + Real.logb 2 K := by
  intro L K
  let A := 4 * ⌈Real.logb 2 ε⁻¹⌉₊
  let B := 4 * ⌈Real.logb 2 δ⁻¹⌉₊
  let D := 2*n + A + B + 64
  let S := n + A + B + 16
  let H : ℝ := 2*n + 4*L + 72
  have ceilBound (v : ℝ) (hv : 1 ≤ v) :
      (⌈Real.logb 2 v⌉₊ : ℝ) ≤ Real.logb 2 v + 1 :=
    (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hv)).le
  have sumLogs : L = Real.logb 2 ε⁻¹ + Real.logb 2 δ⁻¹ := by
    simp [L, Real.logb_mul hε.ne' hδ.ne', Real.logb_inv, add_comm]
  have ab : (A : ℝ) + B ≤ 4*L + 8 := by
    dsimp only [A, B]
    push_cast
    linarith only [sumLogs, ceilBound _ ((one_le_inv₀ hε).mpr hε1),
      ceilBound _ ((one_le_inv₀ hδ).mpr hδ1)]
  have dH : (D : ℝ) ≤ H := by
    dsimp only [D, H]
    push_cast
    linarith
  have d1 : 1 ≤ D := by dsimp [D]; omega
  have ds : S ≤ D := by dsimp [S, D]; omega
  have order : (orderBits n A B : ℝ) ≤ Real.logb 2 H + 1 := by
    change (Nat.clog 2 D : ℝ) ≤ _
    rw [← Real.natCeil_logb_natCast]
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast d1
    have hd0 : 0 < (D : ℝ) := by linarith
    norm_num only [Nat.cast_ofNat] at *
    exact (ceilBound _ hd).trans (add_le_add (Real.logb_le_logb_of_le one_lt_two hd0 dH) le_rfl)
  have hs : 0 < (S : ℝ) := by dsimp [S]; positivity
  have sD : (S : ℝ) ≤ D := by exact_mod_cast ds
  have size := Real.logb_le_logb_of_le one_lt_two hs (sD.trans dH)
  have hk : 0 < K := by dsimp [K]; positivity
  let y := ⌈Real.logb 2 δ⁻¹⌉₊
  have half : (B+1)/2 = 2*y := by dsimp [B, y]; omega
  change ((A + (B+1)/2 + 6 * orderBits n A B + 60 : ℕ) : ℝ) + 14 +
    Real.logb 2 (K * (S : ℝ)^3 / δ) ≤ _
  rw [half]
  dsimp only [A, y]
  simp (disch := positivity) only [Real.logb_div, Real.logb_mul, Real.logb_pow, Real.logb_inv]
  push_cast
  have ex := ceilBound _ ((one_le_inv₀ hε).mpr hε1)
  have de := ceilBound _ ((one_le_inv₀ hδ).mpr hδ1)
  dsimp only [A] at order
  simp only [Real.logb_inv] at ex de order
  change _ ≤ 86 + 4*(-Real.logb 2 ε) + 3*(-Real.logb 2 δ) + 9*Real.logb 2 H + Real.logb 2 K
  linarith only [order, size, ex, de]

/-- A single logarithm of the input order and requests bounds the schedule contribution
to the bit threshold. The kernel and sampling coefficient contributes additively in bits. -/
theorem precisionBits_le_log {n : ℕ} (hn : 2 ≤ n) {ε δ m q cN : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 ≤ m) (hq : 0 ≤ q) (hc : 0 ≤ cN) :
    precisionBits n ε δ m q cN ≤ 220 + 16 * Real.logb 2 (n / (ε * δ)) +
      Real.logb 2 (1 + m + q + √(n : ℝ) * (cN + 1)) := by
  let x := ⌈Real.logb 2 ε⁻¹⌉₊
  let y := ⌈Real.logb 2 δ⁻¹⌉₊
  let z := Nat.clog 2 n
  let J := z + (x + y) + 7
  have dim : n ≤ 2^z := Nat.le_pow_clog (by decide) n
  have requests : x+y ≤ 2^(x+y) := (Nat.lt_two_pow_self).le
  have cap : 2*n + 4*x + 4*y + 64 ≤ 2^J := by
    let t := 2^z * 2^(x+y)
    have a : 1 ≤ (2:ℕ)^z := Nat.one_le_pow _ _ (by decide)
    have b : 1 ≤ (2:ℕ)^(x+y) := Nat.one_le_pow _ _ (by decide)
    have nt : n ≤ t := dim.trans (by simpa [t] using Nat.mul_le_mul_left (2^z) b)
    have rt : x+y ≤ t := requests.trans (by simpa [t] using Nat.mul_le_mul_right (2^(x+y)) a)
    change _ ≤ 2^(z+(x+y)+7)
    rw [pow_add, pow_add]
    change _ ≤ t * 128
    omega
  have ord : orderBits n (4*x) (4*y) ≤ J := Nat.clog_le_of_le_pow cap
  let S := n + 4*x + 4*y + 16
  have size : S ≤ 2^J := le_trans (by dsimp [S]; omega) cap
  have hs : 0 < (S : ℝ) := by dsimp [S]; positivity
  have sized : (S : ℝ) ≤ (2 : ℝ)^J := by exact_mod_cast size
  have ls := Real.logb_le_logb_of_le one_lt_two hs sized
  simp only [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at ls
  have bounded (v : ℝ) (hv : 1 ≤ v) :
      (⌈Real.logb 2 v⌉₊ : ℝ) ≤ Real.logb 2 v + 1 :=
    (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hv)).le
  have ln := Real.logb_nonneg one_lt_two (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  have lx := Real.logb_nonneg one_lt_two ((one_le_inv₀ hε).mpr hε1)
  have ly := Real.logb_nonneg one_lt_two ((one_le_inv₀ hδ).mpr hδ1)
  have bx := bounded ε⁻¹ ((one_le_inv₀ hε).mpr hε1)
  have by' := bounded δ⁻¹ ((one_le_inv₀ hδ).mpr hδ1)
  have bz := bounded n (by exact_mod_cast (by omega : 1 ≤ n))
  rw [show ⌈Real.logb 2 (n : ℝ)⌉₊ = z from Real.natCeil_logb_natCast 2 n] at bz
  let K := 1 + m + q + √(n : ℝ) * (cN+1)
  have hK : 0 < K := by dsimp [K]; positivity
  change ((4*x + (4*y+1)/2 + 6 * orderBits n (4*x) (4*y) + 60 : ℕ) : ℝ) + 14 +
    Real.logb 2 (K * (S : ℝ)^3 / δ) ≤ 220 + 16 * Real.logb 2 (n / (ε*δ)) + Real.logb 2 K
  rw [show (4*y+1)/2 = 2*y by omega]
  have o : (orderBits n (4*x) (4*y) : ℝ) ≤ J := by exact_mod_cast ord
  change (x : ℝ) ≤ _ at bx
  change (y : ℝ) ≤ _ at by'
  dsimp only [J] at o ls
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  simp (disch := positivity) only [Real.logb_div, Real.logb_mul, Real.logb_pow,
    Real.logb_inv] at bx by' lx ly ⊢
  push_cast at ls o ⊢
  linarith only [o, ls, bx, by', bz, ln, lx, ly]

/-- The scalar model has a logarithmic precision budget uniformly in the dimension,
accuracy request, failure probability, and Gaussian error coefficient. -/
theorem scalarPrecisionBits_le_log {n : ℕ} (hn : 2 ≤ n) {ε δ cN : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ cN) :
    precisionBits n ε δ (24 * ((n : ℝ)+1)^2) (48 * (n : ℝ)^2) cN ≤
      228 + 18 * Real.logb 2 (n / (ε*δ)) + Real.logb 2 (1+cN) := by
  have base := precisionBits_le_log (m := 24 * ((n : ℝ)+1)^2) (q := 48 * (n : ℝ)^2)
    hn hε hε1 hδ hδ1 (by positivity) (by positivity) hc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs : √(n : ℝ) ≤ n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), sq_nonneg (√(n : ℝ) - 1)]
  have hs' := mul_le_mul_of_nonneg_right hs (show 0 ≤ cN+1 by linarith)
  have hsq : (n : ℝ) ≤ (n : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn1) (Nat.cast_nonneg (α := ℝ) n)]
  have cap : 1 + 24*((n : ℝ)+1)^2 + 48*(n : ℝ)^2 + √(n : ℝ)*(cN+1) ≤
      (2:ℝ)^8 * (n : ℝ)^2 * (1+cN) := by
    nlinarith only [hs', hsq, hn1, hc, mul_nonneg (sub_nonneg.mpr hsq) hc,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hc]
  have coeff := Real.logb_le_logb_of_le one_lt_two (by positivity) cap
  have order : (n : ℝ) ≤ n / (ε*δ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hε1 hδ.le hδ1)
  have hn0 : 0 < (n : ℝ) := by linarith
  have logs := Real.logb_le_logb_of_le one_lt_two hn0 order
  simp (disch := positivity) only [Real.logb_mul, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at coeff
  norm_num at coeff
  linarith only [base, coeff, logs]

end NLAlib.SpectralBisection.RelativeAutomatic
