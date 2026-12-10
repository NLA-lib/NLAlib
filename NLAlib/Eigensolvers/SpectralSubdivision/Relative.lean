/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Guarantee
public import NLAlib.Eigensolvers.FrobeniusScaling
public import NLAlib.Matrix.FinitePrecision.DenseRelative

/-!
# Relative backward error for spectral subdivision

A supplied radius or an estimate from the rounded input sets the scale. Both drivers
return the triangular factor in the original units. The bounds include the initial rounding.

## Main results

* `NLAlib.SpectralSubdivision.schurWithRadius_success` bounds the residual at a supplied radius.
* `NLAlib.SpectralSubdivision.relativeSchur_success` gives the original-input guarantee.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory FrobeniusScaling
open scoped Matrix

/-- Read both packed factors and require a zero status word. -/
noncomputable def readSchur (N : ℕ) (m : Mem ℝ) := do
  let [q,t,[flag]] ← m.readBlocks [(2, 0), (3, 0), (4, 0)] [2 * (N * N), 2 * (N * N), 1] | none
  if flag = 0 then
    return (decodeMatrix id ((EntryCodec.pair ℝ).matrix N N q),
      decodeMatrix id ((EntryCodec.pair ℝ).matrix N N t))
  none

private theorem readSchur_of_words {N : ℕ} {m : Mem ℝ}
    (Q T : Matrix (Fin N) (Fin N) (ℝ × ℝ))
    (words : m.readBlocks [(2, 0), (3, 0), (4, 0)] [2 * (N * N), 2 * (N * N), 1] =
      some [(EntryCodec.pair ℝ).packFinMatrix Q, (EntryCodec.pair ℝ).packFinMatrix T, [0]]) :
    readSchur N m = some (decodeMatrix id Q,decodeMatrix id T) := by
  unfold readSchur
  rw [words]
  change (if (0 : ℝ) = 0 then some (decodeMatrix id ((EntryCodec.pair ℝ).matrix N N _),
    decodeMatrix id ((EntryCodec.pair ℝ).matrix N N _)) else none) = _
  rw [if_pos rfl,EntryCodec.matrix_packFinMatrix,EntryCodec.matrix_packFinMatrix]

/-- Run conservative subdivision and decode its successful output buffers. -/
noncomputable def unitSchur {N : ℕ} (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (τ : Tape ℝ) (round : ℝ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (ε p : ℚ) :=
  let cfg := conservativeSchedule N ε p
  let d := ![N,cfg.depth,cfg.steps]
  let x := conservativeSchurInput A ε p round
  (schurProgram.run I resources (problem (K := ℝ)).formats τ d (problem.initial d x)).bind
    (readSchur N)

private theorem unitSchur_of_return {N : ℕ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape ℝ} {round : ℝ → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {ε p : ℚ}
    (good : ReturnsApproxSchur id A ε I resources τ (conservativeSchedule N ε p).depth
      (conservativeSchedule N ε p).steps (conservativeSchurInput A ε p round)) :
    ∃ Q T, unitSchur I resources τ round A ε p = some (Q,T) ∧ T.IsUpperTriangular ∧
      specNorm (A - Q * T * Qᴴ) ≤ ε ∧ specNorm (Qᴴ * Q - 1) ≤ ε := by
  obtain ⟨m,run,Q,T,flag,words,ok,tri,res,orth⟩ := good
  change flag = 0 at ok
  subst flag
  exact ⟨_,_,by simp [unitSchur,run,readSchur_of_words Q T words],tri,res,orth⟩

/-- Subdivision with a caller-supplied radius. Shift by the least covering binary power,
run the normalized solver at half the requested tolerance, and restore the triangular factor. -/
noncomputable def schurWithRadius {N : ℕ} (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (τ : Tape ℝ) (round : ℝ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (δ p : ℚ) := do
  let α : ℝ := 2 ^ Int.clog 2 R
  let (Q,T) ← unitSchur I resources τ round (normalized α A) (δ / 2) p
  return (Q,(α : ℂ) • T)

/-- Relative Schur driver. A zero norm returns the identity and zero. Otherwise run spectral
subdivision and shift the exponent of the returned triangular factor back to the original units. -/
@[deprecated_arg R resources (since := "2026-12-07")]
noncomputable def relativeSchur {N : ℕ} (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (τ : Tape ℝ) (round : ℝ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (δ p : ℚ) :
    Option (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
  runScaled I round A (1,0) (fun C => unitSchur I resources τ round C (tolerance N δ) p)
    (fun α out => (out.1,(α : ℂ) • out.2))

/-- Frobenius scaling at most doubles the logarithm governing depth, Newton steps and precision. -/
theorem relativeSchur_log_le {N : ℕ} (hn : 0 < N) {δ p : ℚ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    schedule?.ceilLog (64 * N / (tolerance N δ * p)) ≤
      2 * schedule?.ceilLog (64 * N / (δ * p)) := by
  let x : ℚ := 64 * N / (δ * p)
  let m := x.ceil.toNat
  have xm : x ≤ (m : ℚ) := Rat.le_ceil.trans (by
    exact_mod_cast (show x.ceil ≤ (m : ℤ) by dsimp [m]; omega))
  have nn : (1 : ℚ) ≤ N := by exact_mod_cast hn
  have sn : (N.sqrt : ℚ) ≤ N := by exact_mod_cast Nat.sqrt_le_self N
  have small : δ * p ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hδ'.le hp.le
    linarith
  have kx : 64 * (N.sqrt + 1 : ℚ) ≤ x := by
    apply (le_div_iff₀ (mul_pos hδ hp)).mpr
    have := mul_le_mul_of_nonneg_left small (show 0 ≤ 64 * (N.sqrt + 1 : ℚ) by positivity)
    linarith
  have mp : (m : ℚ) ≤ 2 ^ schedule?.ceilLog x := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) m
  have bound : 64 * (N : ℚ) / (tolerance N δ * p) ≤ 2 ^ (2 * schedule?.ceilLog x) := calc
    _ = x * (64 * (N.sqrt + 1 : ℚ)) := by
      dsimp [x,tolerance]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
    _ ≤ (2 ^ schedule?.ceilLog x : ℚ) * (2 ^ schedule?.ceilLog x : ℚ) :=
      mul_le_mul (xm.trans mp) (kx.trans (xm.trans mp)) (by positivity) (by positivity)
    _ = _ := by rw [two_mul,pow_add]
  apply Nat.clog_le_of_le_pow
  apply Int.toNat_le.mpr
  apply Rat.ceil_le_iff.mpr
  dsimp [x] at bound
  exact_mod_cast bound

private theorem scale_precision {N : ℕ} {s u ε δ : ℝ} (hs : 256 ≤ s)
    (hn : (N : ℝ) ≤ s) (he : 128 * N ≤ s * ε) (ed : ε ≤ δ)
    (prec : u ≤ 1 / s ^ 2500) (hu : 0 ≤ u) :
    (2 * (N : ℝ) ^ 2 + 2) * u ≤ 1 / 2 ∧ 2 * N * u ≤ δ / 2 := by
  have pos : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have cut (k : ℕ) (hk : k ≤ 2500) : u ≤ 1 / s ^ k :=
    prec.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hs1 hk))
  constructor
  · calc
      _ ≤ (s ^ 3 / 2) * (1 / s ^ 3) := by
        apply mul_le_mul _ (cut 3 (by norm_num)) hu (by positivity)
        have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ N) hn 2
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs),sq_nonneg (s-1)]
      _ = _ := by field_simp
  · have ue : u ≤ 1 / s := by simpa using cut 1 (by norm_num)
    calc
      _ ≤ 2 * N * (1 / s) := by gcongr
      _ = (2 * N) / s := by ring
      _ ≤ δ / 2 := (div_le_iff₀ pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left ed pos.le])

/-- Fix a complex matrix of positive order with $\|\mathbf A\|_2\le R$, $R>0$, and
rational $0<\delta,p<1/2$. At the conservative precision and range budgets for $\delta/2$,
subdivision returns a basis and an upper triangular factor with probability at least $1-p$.
The residual is at most $\delta R$ and the Gram defect is at most $\delta$. -/
theorem schurWithRadius_success {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : DenseRelative.mul (decodeComplex id) u Ω price mm)
    (hqr : DenseRelative.qr (decodeComplex id) u Ω price qr)
    (htr : DenseRelative.trsm (decodeComplex id) (fun f => f = 0) u Ω price solve)
    (work workspace : MatrixOp → List ℕ → ℕ) {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (R : ℝ) (hR : 0 < R) (radius : specNorm A ≤ R)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := n + 1
    let ε := δ / 2
    let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(ε*p))
    let I := denseInterp M id (EntryCodec.pair ℝ) mm qr solve
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    1 - (p : ℝ) ≤ μ.real {ω | ∃ Q T, schurWithRadius I (Dense.resources work workspace)
      (fun i t => decode (round (ξ ω i t))) (decode ∘ round) A R δ p = some (Q,T) ∧
      T.IsUpperTriangular ∧ specNorm (A - Q * T * Qᴴ) ≤ (δ : ℝ) * R ∧
      specNorm (Qᴴ * Q - 1) ≤ δ} := by
  intro N ε s I prec prices range
  let α : ℝ := 2 ^ Int.clog 2 R
  have cover : R ≤ α := by exact_mod_cast Int.self_le_zpow_clog one_lt_two R
  have upper : α < 2 * R := by
    have pred : (2 : ℝ) ^ (Int.clog 2 R - 1) < R := by
      exact_mod_cast Int.zpow_pred_clog_lt_self one_lt_two hR
    rw [zpow_sub_one₀ two_ne_zero] at pred
    dsimp [α]
    linarith
  have ha := hR.trans_le cover
  have ep : 0 < ε := half_pos hδ
  have ed : ε ≤ δ := half_le_self hδ.le
  have good := conservativeSchur_success ht hg unif round decode hr M mm qr solve hm one half hu
    err hmul hqr htr work workspace exactN (normalized α A)
    (normalized_le_one ha A (radius.trans cover)) ep (ed.trans_lt hδ') hp hp' prec prices range
  have := ht.isProbabilityMeasure
  apply good.trans (measureReal_mono ?_)
  intro ω ret
  obtain ⟨Q,T,run,tri,res,orth⟩ := unitSchur_of_return ret
  refine ⟨Q,(α : ℂ) • T,?_,?_,?_,orth.trans (by exact_mod_cast ed)⟩
  · unfold schurWithRadius
    dsimp only
    rw [run]
    rfl
  · intro i j h
    simp [Matrix.smul_apply,tri h]
  · rw [Matrix.mul_smul,Matrix.smul_mul]
    have bound := residual (A := A) ha res
    rw [sub_self,specNorm_zero,zero_add] at bound
    apply bound.trans
    have ep' : (0 : ℝ) ≤ ε := by exact_mod_cast ep.le
    calc
      _ ≤ (2 * R) * ε := mul_le_mul_of_nonneg_right upper.le ep'
      _ = _ := by simp [ε]; ring

/-- For any complex matrix of positive order and targets $0<\delta,p<1/2$, spectral subdivision
returns, with probability at least $1-p$, an upper triangular factor and a nearly unitary basis.
The spectral-norm backward error is at most $\delta\|\mathbf A\|_2$, and the Gram defect is
at most $\delta$. -/
theorem relativeSchur_success {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : DenseRelative.mul (decodeComplex id) u Ω price mm)
    (hqr : DenseRelative.qr (decodeComplex id) u Ω price qr)
    (htr : DenseRelative.trsm (decodeComplex id) (fun f => f = 0) u Ω price solve)
    (work workspace : MatrixOp → List ℕ → ℕ) {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := n + 1
    let ε := tolerance N δ
    let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(ε*p))
    let I := denseInterp M id (EntryCodec.pair ℝ) mm qr solve
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    1 - (p : ℝ) ≤ μ.real {ω | ∃ Q T, relativeSchur I (Dense.resources work workspace)
      (fun i t => decode (round (ξ ω i t))) (decode ∘ round) A δ p = some (Q,T) ∧
      T.IsUpperTriangular ∧ specNorm (A - Q * T * Qᴴ) ≤ (δ : ℝ) * specNorm A ∧
      specNorm (Qᴴ * Q - 1) ≤ δ} := by
  intro N ε s I prec prices range
  let B := load (decode ∘ round) A
  have epos : 0 < ε := tolerance_pos N hδ
  have ed : ε ≤ δ := tolerance_le N hδ.le
  obtain ⟨hs,hn,_,he,_⟩ := conservativeSchedule_scale_bounds (Nat.succ_pos n)
    epos (ed.trans_lt hδ') hp hp'
  obtain ⟨normPrec,loadPrec⟩ := scale_precision hs hn he
    (show (ε : ℝ) ≤ δ by exact_mod_cast ed) prec hu
  obtain ⟨α,sc,zero,low,budget⟩ := prepare A (decode ∘ round) hm
    (denseInterp_contracts M id (EntryCodec.pair ℝ) mm qr solve).1 hu err hδ (by linarith)
    normPrec (Or.inr loadPrec)
  change scale I (load (decode ∘ round) A) = some α at sc
  have := ht.isProbabilityMeasure
  by_cases z : α = 0
  · refine (le_trans (b := μ.real Set.univ) ?_ (measureReal_mono fun ω _ => ?_))
    · rw [probReal_univ]; have : (0 : ℝ) < p := by exact_mod_cast hp
      linarith
    · refine ⟨1,0,?_,fun _ _ _ => rfl,?_,?_⟩
      · simp [relativeSchur,runScaled,sc,z]
      · simp [zero z,specNorm_zero]
      · simpa [specNorm_zero] using (show (0 : ℝ) ≤ δ by exact_mod_cast hδ.le)
  · have ha := lt_of_le_of_ne ((specNorm_nonneg B).trans low) (Ne.symm z)
    obtain ⟨k,hk⟩ := exists_exponent_of_scale sc z
    have dyadic : (2 : ℝ) ^ Int.clog 2 α = α := by
      rw [hk]
      have h := Int.clog_zpow (R := ℝ) (b := 2) one_lt_two k
      norm_num only [Nat.cast_ofNat] at h
      rw [h]
    have twice : 2 * ε ≤ δ := by
      dsimp [ε,tolerance]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      have : 0 ≤ (N.sqrt : ℚ) := by positivity
      linarith
    have halfε : 2 * ε / 2 = ε := by ring
    have good := schurWithRadius_success ht hg unif round decode hr M mm qr solve hm one half
      hu err hmul hqr htr work workspace exactN B α ha low (mul_pos two_pos epos)
      (twice.trans_lt hδ') hp hp'
    simp only [halfε] at good
    apply (good prec prices range).trans (measureReal_mono ?_)
    rintro ω ⟨Q,T,run,tri,res,orth⟩
    refine ⟨Q,T,?_,tri,?_,orth.trans (by exact_mod_cast twice)⟩
    · unfold schurWithRadius at run
      rw [dyadic,halfε] at run
      unfold relativeSchur
      rw [runScaled_of_ne_zero sc z]
      exact run
    · rw [show A - Q*T*Qᴴ = (A-B) + (B - Q*T*Qᴴ) by abel]
      apply (specNorm_add_le _ _).trans (le_trans _ budget)
      apply add_le_add le_rfl
      simpa [ε,mul_comm α] using res

end NLAlib.SpectralSubdivision
