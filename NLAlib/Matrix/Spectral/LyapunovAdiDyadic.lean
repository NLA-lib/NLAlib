/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Spectral.LyapunovAdiConvergence
public import Mathlib.Data.Nat.Find

/-!
# Dyadic shifts for Lyapunov ADI

For a Hermitian matrix with spectrum in $[-a2^m,-a]$ and $a>0$, one cycle of the
positive shifts $a,2a,\ldots,2^m a$ contracts the Cayley product by at least a factor
of nine. Evaluating every factor at the same spectral point keeps the gain from the
two adjacent shifts that bracket its magnitude. At a shift itself the product vanishes.

## Main results

* `NLAlib.abs_adiDyadicProduct_le` bounds the scalar product on the full interval.
* `NLAlib.adiCayleyProduct_eq_cfc` evaluates a sequence of shifts by spectral calculus.
* `NLAlib.specNorm_adiCayleyProduct_le_of_dyadic` gives the contraction after any
  number of complete cycles.
-/

@[expose] public section

open Finset
open scoped Matrix MatrixOrder

namespace NLAlib

/-- The scalar Cayley product at $-x$ for the $m+1$ shifts $a,2a,\ldots,2^m a$. -/
noncomputable def adiDyadicProduct (a x : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range (m + 1), (x - a * 2 ^ i) / (x + a * 2 ^ i)

private theorem abs_div_le_third {x u : ℝ} (hx : 0 < x) (hlo : x ≤ 2 * u) (hhi : u ≤ 2 * x) :
    |(x - u) / (x + u)| ≤ 1 / 3 := by
  have h : 0 < x + u := by linarith
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_le]
  constructor <;> linarith

/-- For $0<a\le x\le a2^m$, the absolute scalar Cayley product at $-x$ over
the $m+1$ dyadic shifts is at most $1/9$. No printed source. -/
theorem abs_adiDyadicProduct_le {a x : ℝ} {m : ℕ} (ha : 0 < a) (hax : a ≤ x)
    (hxm : x ≤ a * 2 ^ m) : |adiDyadicProduct a x m| ≤ 1 / 9 := by
  have hx := ha.trans_le hax
  let f := fun i : ℕ => (x - a * 2 ^ i) / (x + a * 2 ^ i)
  change |∏ i ∈ range (m + 1), f i| ≤ 1 / 9
  rw [abs_prod]
  let s := Nat.findGreatest (fun i => a * 2 ^ i ≤ x) m
  have hlo : a * 2 ^ s ≤ x :=
    Nat.findGreatest_spec (P := fun i => a * 2 ^ i ≤ x) (Nat.zero_le m) (by simpa using hax)
  have hs : s ≤ m := Nat.findGreatest_le m
  have hmem : s ∈ range (m + 1) := mem_range.mpr (by omega)
  rcases hs.eq_or_lt with heq | hlt
  · rw [← heq] at hxm
    have hz : |f s| = 0 := by simp [f, le_antisymm hxm hlo]
    rw [prod_eq_zero hmem hz]
    norm_num
  have hmem' : s + 1 ∈ (range (m + 1)).erase s :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hhi : x < a * 2 ^ (s + 1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := fun i => a * 2 ^ i ≤ x) (Nat.lt_succ_self s) hlt)
  have hd : a * 2 ^ (s + 1) = 2 * (a * 2 ^ s) := by rw [pow_succ]; ring
  have hl : |f s| ≤ 1 / 3 := abs_div_le_third hx (by linarith) (by linarith)
  have hr : |f (s + 1)| ≤ 1 / 3 := abs_div_le_third hx (by linarith) (by linarith)
  have hrest : ∏ i ∈ ((range (m + 1)).erase s).erase (s + 1), |f i| ≤ 1 := by
    refine prod_le_one (fun _ _ => abs_nonneg _) ?_
    intro i _
    have hp : 0 < a * 2 ^ i := by positivity
    dsimp only [f]
    rw [abs_div, abs_of_pos (by positivity : 0 < x + a * 2 ^ i), div_le_one (by positivity)]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem']
  calc
    _ ≤ 1 / 3 * (1 / 3 * 1) :=
      mul_le_mul hl (mul_le_mul hr hrest (by positivity) (by norm_num)) (by positivity)
        (by norm_num)
    _ = 1 / 9 := by norm_num

/-- For $0<a\le x\le a2^m$, repeating the dyadic cycle $k$ times at $-x$
gives absolute product at most $(1/9)^k$. No printed source. -/
theorem abs_adiDyadicProduct_pow_le {a x : ℝ} {m : ℕ} (ha : 0 < a) (hax : a ≤ x)
    (hxm : x ≤ a * 2 ^ m) (k : ℕ) : |adiDyadicProduct a x m| ^ k ≤ (1 / 9) ^ k :=
  pow_le_pow_left₀ (abs_nonneg _) (abs_adiDyadicProduct_le ha hax hxm) k

/-- For $0<a\le x\le a2^m$, any number $k$ of cycles with $1\le\tau 9^k$
suffices for an absolute product at most $\tau$. No printed source. -/
theorem abs_adiDyadicProduct_pow_le_of_one_le_mul {a x τ : ℝ} {m k : ℕ}
    (ha : 0 < a) (hax : a ≤ x) (hxm : x ≤ a * 2 ^ m) (h : 1 ≤ τ * 9 ^ k) :
    |adiDyadicProduct a x m| ^ k ≤ τ := by
  refine (abs_adiDyadicProduct_pow_le ha hax hxm k).trans ?_
  rwa [div_pow, one_pow, div_le_iff₀ (by positivity)]

/-- A single cycle count gives absolute product at most $\tau>0$ simultaneously for
all $m$ and all $0<a\le x\le a2^m$. No printed source. -/
theorem exists_abs_adiDyadicProduct_pow_le {τ : ℝ} (hτ : 0 < τ) :
    ∃ k : ℕ, ∀ {a x : ℝ} {m : ℕ}, 0 < a → a ≤ x → x ≤ a * 2 ^ m →
      |adiDyadicProduct a x m| ^ k ≤ τ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / τ) (y := (9 : ℝ)) (by norm_num)
  rw [div_lt_iff₀ hτ] at hk
  exact ⟨k, fun ha hax hxm => abs_adiDyadicProduct_pow_le_of_one_le_mul ha hax hxm
    (by linarith)⟩

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- For Hermitian $\mathbf{A}$ with nonpositive spectrum, the product of $k$ admissible
Cayley transforms is the continuous functional calculus of the product of their scalar
factors. No printed source. -/
theorem adiCayleyProduct_eq_cfc {A : Matrix n n 𝕜} (s : AdiShift A) (hA : A.IsHermitian)
    (hspec : ∀ x ∈ spectrum ℝ A, x ≤ 0) (k : ℕ) :
    adiCayleyProduct A s k =
      cfc (fun x : ℝ => ∏ i ∈ range k, (x + s.shift i) / (x - s.shift i)) A := by
  have hsa : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hn (i : ℕ) : ∀ x ∈ spectrum ℝ A, x - s.shift i ≠ 0 :=
    fun x hx => (sub_neg.mpr ((hspec x hx).trans_lt (s.pos i))).ne
  let f := fun (i : ℕ) (x : ℝ) => (x + s.shift i) / (x - s.shift i)
  have hc (i : ℕ) : ContinuousOn (f i) (spectrum ℝ A) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (hn i)
  induction k with
  | zero => simp only [adiCayleyProduct, prod_range_zero, cfc_const_one ℝ A hsa]
  | succ k ih =>
    have hp := continuousOn_finsetProd (f := f) (range k) (fun i _ => hc i)
    rw [adiCayleyProduct_succ, hA.adiCayley_eq_cfc (hn k), ih,
      ← cfc_mul _ _ _ (hc k) hp]
    congr 1
    funext x
    rw [prod_range_succ, mul_comm]

private theorem prod_periodic {m : ℕ} (f : ℕ → ℝ) (k : ℕ) :
    ∏ i ∈ range (k * (m + 1)), f (i % (m + 1)) = (∏ i ∈ range (m + 1), f i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, prod_range_add, ih, pow_succ]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]

/-- For Hermitian $\mathbf{A}$ with spectrum in $[-a2^m,-a]$ and $a>0$,
periodically repeating the shifts $a,2a,\ldots,2^m a$ bounds the Cayley product's spectral
norm after $k(m+1)$ shifts by $(1/9)^k$. No printed source. -/
theorem specNorm_adiCayleyProduct_le_of_dyadic {A : Matrix n n 𝕜} (s : AdiShift A)
    (hA : A.IsHermitian) {a : ℝ} {m : ℕ} (ha : 0 < a)
    (hspec : spectrum ℝ A ⊆ Set.Icc (-(a * 2 ^ m)) (-a))
    (hs : ∀ i, s.shift i = a * 2 ^ (i % (m + 1))) (k : ℕ) :
    specNorm (adiCayleyProduct A s (k * (m + 1))) ≤ (1 / 9) ^ k := by
  rw [adiCayleyProduct_eq_cfc s hA (fun _ hx => (hspec hx).2.trans (neg_nonpos.mpr ha.le))]
  refine hA.specNorm_cfc_le (by positivity) ?_
  intro x hx
  have h1 : a ≤ -x := by linarith [(hspec hx).2]
  have h2 : -x ≤ a * 2 ^ m := by linarith [(hspec hx).1]
  have he (i : ℕ) : (x + s.shift i) / (x - s.shift i) =
      (-x - a * 2 ^ (i % (m + 1))) / (-x + a * 2 ^ (i % (m + 1))) := by
    rw [hs, show -x - a * 2 ^ (i % (m + 1)) = -(x + a * 2 ^ (i % (m + 1))) by ring,
      show -x + a * 2 ^ (i % (m + 1)) = -(x - a * 2 ^ (i % (m + 1))) by ring, neg_div_neg_eq]
  simp only [he]
  rw [prod_periodic (m := m) (fun i => (-x - a * 2 ^ i) / (-x + a * 2 ^ i)), abs_pow]
  exact abs_adiDyadicProduct_pow_le ha h1 h2 k

end NLAlib
