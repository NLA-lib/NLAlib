/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.FrobeniusNormWord
public import NLAlib.Ops.Blas.DotMixed

/-!
# Mixed rounding in the prescaled Frobenius norm pass

The two-sided estimate includes subnormal products and sums. The required upper
range depends on the matrix order after the first exponent shift.

## Main results

* `NLAlib.SpectralBisection.prescaled_normWord_bounds` bounds the word computed by
  the sequential scalar norm tree, with explicit precision and range conditions.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops Computation FrobeniusScaling

/-- All local domain guards and the two-sided result for the norm tree on a vector of
stored words with sum of squares $f^2$. The upper range and smallness conditions depend
only on the order and the arithmetic precision. -/
theorem binaryNorm_word_conditions {K : Type} {n : ℕ} (M : Machine K) (dec : K → ℝ)
    {u η R : ℝ} (hM : MixedModel u η dec M (fun t => |t| ≤ R))
    (zero : dec (M.lit 0) = 0) (x : ℕ → K) {f : ℝ} (hlo : 1 ≤ f) (hhi : f ≤ 4 * n)
    (sum : ∑ i ∈ Finset.range (2 * (n * n)), dec (x i) * dec (x i) = f ^ 2)
    (range : 2 * (4 * (n : ℝ)) ^ 2 + 1 ≤ R) (hu : u ≤ 1 / 32) (hη : η ≤ 1 / 32)
    (growth : (1 + u) ^ (2 * (2 * (n * n))) ≤ 17 / 16)
    (underflow : (2 * (n * n) : ℕ) * (1 + u) ^ (2 * (2 * (n * n))) * (2 + u) * η ≤ 1 / 16) :
    let N := 2 * (n * n)
    let q := fun j => M.mul (x j) (x j)
    let s := sumSeqF M q N
    (∀ i < N, |dec (x i) * dec (x i)| ≤ R) ∧
    (∀ i < N - 1, |dec (seqF M q i) + dec (q (1 + i))| ≤ R) ∧
    (0 ≤ dec s ∧ |√(dec s)| ≤ R) ∧
    3 / 4 * f ≤ dec (M.sqrt s) ∧ dec (M.sqrt s) ≤ 5 / 4 * f := by
  let N := 2 * (n * n)
  let g := (1 + u) ^ (2 * N)
  let q := fun j => M.mul (x j) (x j)
  let s := sumSeqF M q N
  have hf : 1 ≤ f := hlo
  have hf₀ : 0 ≤ f := by linarith
  have hf₂ : 1 ≤ f ^ 2 := by nlinarith
  have hfr : 2 * f ^ 2 + 1 ≤ R := by
    have hsq := sq_le_sq₀ hf₀ (show 0 ≤ 4 * (n : ℝ) by positivity) |>.2 hhi
    linarith
  have absSum : ∑ i ∈ Finset.range N, |dec (x i) * dec (x i)| = f ^ 2 := by
    simp only [abs_of_nonneg (mul_self_nonneg (dec (x _)))]
    exact sum
  have hg : g ≤ 17 / 16 := growth
  have ha : N * g * (2 + u) * η ≤ 1 / 16 := underflow
  have hsafe : DotRange u η dec (fun t => |t| ≤ R) N x x := by
    intro t ht
    change |t| ≤ g * (∑ i ∈ Finset.range N, |dec (x i) * dec (x i)|) + N * g * (2 + u) * η at ht
    rw [absSum] at ht
    nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg f)]
  have squares (i : ℕ) (hi : i < N) : |dec (x i) * dec (x i)| ≤ R := by
    have hi' := Finset.single_le_sum (f := fun k => |dec (x k) * dec (x k)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)
    rw [absSum] at hi'
    linarith
  have adds (i : ℕ) (hi : i < N - 1) : |dec (seqF M q i) + dec (q (1 + i))| ≤ R := by
    have hkn : i + 1 < N := by omega
    have htrace := hM.isDotTrace_dotPrefix zero hsafe
    have hprefix : IsDotTrace (AbsRelErr u η) (fun j => dec (x j)) (fun j => dec (x j)) (i + 1)
        (fun j => dec (dotPrefix M x x j)) := ⟨htrace.1, fun j hj => htrace.2 j (by omega)⟩
    have hp : AbsRelErr u η (dec (x (i + 1)) * dec (x (i + 1))) (dec (q (i + 1))) := by
      simpa only [q, AbsRelErr, abs_sub_comm] using hM.mul (x (i+1)) (x (i+1)) (squares _ hkn)
    have hh := hprefix.abs_add_le_of_absRelErr hM.roundoff_nonneg hM.absolute_nonneg hkn hp
    rw [Nat.add_comm 1 i]
    exact hsafe _ hh
  have hsq := hM.abs_sum_mul_sub_sumSeqF_le zero hsafe
  change |(∑ i ∈ Finset.range N, dec (x i) * dec (x i)) - dec s| ≤
    (g - 1) * (∑ i ∈ Finset.range N, |dec (x i) * dec (x i)|) + N * g * (2 + u) * η at hsq
  rw [sum, absSum] at hsq
  have herr : |f ^ 2 - dec s| ≤ f ^ 2 / 8 := hsq.trans (by
    nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg f)])
  have hs : 0 ≤ dec s := by linarith [(abs_le.mp herr).2]
  have hrt := Real.sq_sqrt hs
  have hrt₀ := Real.sqrt_nonneg (dec s)
  have lower : 7 / 8 * f ≤ √(dec s) := by
    nlinarith [(abs_le.mp herr).2, sq_nonneg (√(dec s) + 7 / 8 * f),
      sq_le_sq₀ (show 0 ≤ 7 / 8 * f by positivity) hrt₀]
  have upper : √(dec s) ≤ 9 / 8 * f := by
    apply (sq_le_sq₀ hrt₀ (show 0 ≤ 9 / 8 * f by positivity)).1
    nlinarith [(abs_le.mp herr).1]
  have rsafe : |√(dec s)| ≤ R := by
    rw [abs_of_nonneg hrt₀]
    nlinarith [sq_nonneg (f - 1)]
  have last := hM.sqrt s hs rsafe
  change |dec (M.sqrt s) - √(dec s)| ≤ u * √(dec s) + η at last
  have ht : u * √(dec s) ≤ 1 / 32 * (9 / 8 * f) :=
    mul_le_mul hu upper hrt₀ (by norm_num)
  refine ⟨squares, adds, ⟨hs, rsafe⟩, ?_, ?_⟩
  all_goals linarith [(abs_le.mp last).1, (abs_le.mp last).2]

/-- On the first-shift matrix, the computed norm is between three quarters and five
quarters of the actual Frobenius norm. The mixed arithmetic model has an absolute
allowance at every arithmetic operation. The format range covers the exact square,
addition and square root targets of the sequential norm. -/
theorem prescaled_normWord_bounds {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (M : Machine ℝ) {u η R : ℝ} (hM : MixedModel u η id M (fun t => |t| ≤ R))
    (zero : M.lit 0 = 0) (hlo : 1 ≤ frobNorm C) (hhi : frobNorm C ≤ 4 * n)
    (range : 2 * (4 * (n : ℝ)) ^ 2 + 1 ≤ R) (hu : u ≤ 1 / 32) (hη : η ≤ 1 / 32)
    (growth : (1 + u) ^ (2 * (2 * (n * n))) ≤ 17 / 16)
    (underflow : (2 * (n * n) : ℕ) * (1 + u) ^ (2 * (2 * (n * n))) * (2 + u) * η ≤ 1 / 16) :
    3 / 4 * frobNorm C ≤ normWord M C ∧ normWord M C ≤ 5 / 4 * frobNorm C := by
  have sum : ∑ i ∈ Finset.range (2 * (n * n)),
      id (vec (matrixWords C) i) * id (vec (matrixWords C) i) = frobNorm C ^ 2 := by
    simpa only [id_eq, ← sq] using ShiftedQR.sum_sq_matrixWords C
  exact (binaryNorm_word_conditions M id hM zero (vec (matrixWords C)) hlo hhi sum range
    hu hη growth underflow).2.2.2

end NLAlib.SpectralBisection
