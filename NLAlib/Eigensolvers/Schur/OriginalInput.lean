/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Schur.Certification
public import NLAlib.Eigensolvers.Schur.DenseBits
public import NLAlib.Matrix.FinitePrecision.BinaryFloatMachine
public import NLAlib.ForMathlib.Algebra.Order.Round

/-!
# Dense Schur factorization of a matrix supplied at finite precision

The native shifted QR solver runs at half the requested tolerance. The remaining error budget
covers rounding both components of each complex input entry to nearest before the run.

## Main results

* `NLAlib.Schur.denseSchur_originalInput_success`: joint accuracy for the original input.
* `NLAlib.Schur.denseSchur_originalInput_resources`: sufficient precision and worst-case work.
* `NLAlib.Schur.denseSchur_originalInput_finite`: the accuracy event for bounded execution.
-/

@[expose] public section

namespace NLAlib.Schur

open Ops SmallEig ShiftedQR MeasureTheory ProbabilityTheory
open scoped Matrix

/-- Mantissa length for the original-input Schur guarantee at order `n + 1`. -/
noncomputable def denseSchurInputBits (n : ℕ) (δ p : ℝ) : ℕ :=
  ⌈Real.logb 2 (uDenseSchur n (δ / 2) p)⁻¹⌉₊ + 1

private theorem input_roundoff_le {n : ℕ} {δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    (2⁻¹ : ℝ) ^ denseSchurInputBits n δ p ≤ uDenseSchur n (δ / 2) p := by
  have h := uDenseSchur_pos (n := n) (half_pos hδ) (by linarith) hp hp1
  have hc : Real.logb 2 (uDenseSchur n (δ / 2) p)⁻¹ ≤ (denseSchurInputBits n δ p : ℝ) :=
    (Nat.le_ceil _).trans (by unfold denseSchurInputBits; push_cast; linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hc
  rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr h), Real.rpow_natCast] at hpow
  rw [inv_pow, inv_le_comm₀ (by positivity) h]
  exact hpow

/-- Bounds on the chosen mantissa length and on the worst-case work field of the counted run.
The logarithm uses only the order and the two requests. -/
theorem denseSchur_originalInput_resources :
    ∃ b₁ b₂ c : ℝ, ∀ {n : ℕ} {δ p : ℝ}, 0 < δ → δ ≤ 1 → 0 < p → p ≤ 1 →
      let L := Real.logb 2 (8 * ((n : ℝ) + 1) / (δ * p))
      (denseSchurInputBits n δ p : ℝ) ≤ b₁ * L ^ 4 * (Real.logb 2 L + 1) ^ 2 + b₂ ∧
      (denseSchurWork (denseSchurSizes n (δ / 2) p) : ℝ) ≤
        c * ((n : ℝ) + 1) ^ 3 * L ^ 9 * (Real.logb 2 L + 1) ^ 6 := by
  obtain ⟨b₁, b₂, hb⟩ := logb_inv_uDenseSchur_le
  obtain ⟨c, -, hc⟩ := denseSchurAt_work_factor_le
  refine ⟨b₁, b₂ + 2, 2 * c, fun {n δ p} hδ hδ1 hp hp1 => ?_⟩
  have ht : δ / 2 ≤ 1 := by linarith
  have hlog : 4 * ((n : ℝ) + 1) / (δ / 2 * p) = 8 * (n + 1) / (δ * p) := by ring
  have hbits := hb (n := n) (half_pos hδ) ht hp hp1
  have hcost := hc (n := n) (half_pos hδ) ht (half_pos hδ) ht hp hp1
  rw [min_self, hlog] at hcost
  rw [hlog] at hbits
  dsimp only
  constructor
  · have hpos := uDenseSchur_pos (n := n) (half_pos hδ) ht hp hp1
    have hub : uDenseSchur n (δ / 2) p ≤ 1 / 100 :=
      (le_of_le_uDenseSchurWith (min_le_left _ _)).2.2.2.2.1
    have hnn := Real.logb_nonneg one_lt_two ((one_le_inv₀ hpos).mpr (by linarith))
    unfold denseSchurInputBits
    push_cast
    linarith [Nat.ceil_lt_add_one hnn]
  · have hbudget (d : Fin 6 → ℕ) : denseSchurWork d ≤
        2 * (385382 * (d 0 + 1) ^ 3 * (d 3 + 1) ^ 4 * (d 1 + d 2 + 1) *
          (d 4 + 1) * (d 5 + 1) ^ 2) := by
      let X := (d 3 + 1) ^ 4 * (d 1 + d 2 + 1) * (d 4 + 1) * (d 5 + 1) ^ 2
      have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by dsimp [X]; positivity)
      have hbase : (d 0 + 1) ^ 3 ≤ (d 0 + 1) ^ 3 * X := Nat.le_mul_of_pos_right _ hX
      have hglue : (d 0 + 2) ^ 2 ≤ 4 * (d 0 + 1) ^ 3 := by ring_nf; omega
      have hsq : (d 0 + 1) ^ 2 ≤ (d 0 + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      unfold denseSchurWork schurPipelineWork
      simp only
      dsimp only [X] at hbase
      simp only [Nat.mul_assoc] at hbase ⊢
      omega
    have hw := hbudget (denseSchurSizes n (δ / 2) p)
    have hr := (Nat.cast_le (α := ℝ)).mpr hw
    push_cast at hr
    have htwo := mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 2)
    exact hr.trans (htwo.trans_eq (by ring))

/-- Input buffers for an arbitrary original matrix. Both components of each entry are rounded
to nearest at the selected mantissa length. The internal tolerance and all caps depend only on
the order, requested accuracy and failure probability. -/
noncomputable def denseSchurRoundedInput (Mch : Machine ℝ) {n : ℕ} (δ p : ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (admitted : ∃ d, SchurSizes Mch denseSchurSizes d) :
    (denseSchurProblem Mch admitted).Input (denseSchurSizes n (δ / 2) p) :=
  let R := Real.roundNearest (denseSchurInputBits n δ p)
  (schurPipelineInputs Mch denseSchurParams denseSchurSizes admitted).input _
    ⟨A.map (fun z => (⟨R z.re, R z.im⟩ : ℂ)), δ / 2, p⟩ rfl

private theorem output_of_input_rounding {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : e ≤ δ)
    (hAB : specNorm (A - B) ≤ δ / 4 * specNorm A) {a q f : ℕ × ℕ} {m : Mem ℝ}
    (h : SchurOutput a q f B (δ / 2) e m) : SchurOutput a q f A δ δ m := by
  obtain ⟨hf, U, T, hT, hU, htri, hres, horth⟩ := h
  have hB : specNorm B ≤ 3 / 2 * specNorm A := by
    calc
      _ = specNorm (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ specNorm A + specNorm (A - B) := specNorm_sub_le _ _
      _ ≤ specNorm A + δ / 4 * specNorm A := add_le_add_right hAB _
      _ ≤ _ := by nlinarith [specNorm_nonneg A, mul_le_mul_of_nonneg_right hδ1 (specNorm_nonneg A)]
  refine ⟨hf, U, T, hT, hU, htri, ?_, horth.trans he⟩
  calc
    _ = specNorm ((A - B) + (B - U * T * Uᴴ)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := (specNorm_add_le _ _).trans (add_le_add hAB hres)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hB (half_pos hδ).le]

/-- **Randomized Schur factorization of an original complex input.** Let
$\mathbf A\in\mathbb C^{N\times N}$, $N\ge 1$, and fix $0<\delta,p\le 1$. Round the entries
componentwise to nearest at the mantissa length `NLAlib.Schur.denseSchurInputBits` and run
$\mathsf{denseSchur}$ at tolerance $\delta/2$ and failure budget $p$. Assume standard
relative-error arithmetic with exact dimension literals, independent uniform and standard
Gaussian streams, and the model's exact polar sampler. With probability at least $1-p$, the
counted run returns status zero, an upper triangular $\mathbf T$ and a matrix $\mathbf Q$
satisfying
$$
\|\mathbf A-\mathbf Q\mathbf T\mathbf Q^{\mathsf H}\|_2\le\delta\|\mathbf A\|_2,\qquad
\|\mathbf Q^{\mathsf H}\mathbf Q-\mathbf I\|_2\le\delta .
$$
The event includes the work, span, memory and write-footprint guarantees for this run.
The input rounding argument extends `NLAlib.Schur.denseSchur_algorithm_measureReal_not_accepts_le`.
No printed source.
Result: dense-schur-original-input -/
theorem denseSchur_originalInput_success {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {δ p : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    {Mch : Machine ℝ} (hM : StdModel ((2⁻¹ : ℝ) ^ denseSchurInputBits n δ p) id Mch)
    (hN : IsExactNatLit id Mch (n + 1))
    {law : ℕ → Measure ℝ} {sU sG : ℕ} (hU : law sU = volume.restrict (Set.Icc 0 1))
    (hG : law sG = gaussianReal 0 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → Tape ℝ} (hξ : IsTapeLaw law P ξ) :
    let d := denseSchurSizes n (δ / 2) p
    let hd : SchurSizes Mch denseSchurSizes d :=
      ⟨hN, δ / 2, p, half_pos hδ, by linarith, hp, hp1, rfl⟩
    let adm := Exists.intro d hd
    let x := denseSchurRoundedInput Mch δ p A adm
    ∀ (I : Interp SmallEigOp Tst ℝ),
      (smallEigModel (denseSchurProblem Mch adm) Mch sU).contracts d x I →
      I.IsMeasurable → (∀ o, ∃ w, I.TapeLocal o w) →
      1 - p ≤ P.real {ω | (denseSchurSpecification Mch adm sG).Accepts
        (denseSchurAlgorithm Mch adm sU sG).program I smallEigResources (ξ ω) d x
        fun _ m => ((denseSchurProblem Mch adm).initial d x).store.EqOff
          (schurFp n (0, 0) (2, 0) (3, 0)) m.store ∧ SchurOutput (0, 0) (2, 0) (3, 0) A δ δ m} := by
  intro d hd adm x I hI hIm hloc
  choose win hwin using hloc
  have := hξ.isProbabilityMeasure
  let u := (2⁻¹ : ℝ) ^ denseSchurInputBits n δ p
  let R := Real.roundNearest (denseSchurInputBits n δ p)
  let B := A.map fun z => (⟨R z.re, R z.im⟩ : ℂ)
  have ht : δ / 2 ≤ 1 := by linarith
  have hu : u ≤ uDenseSchur n (δ / 2) p := input_roundoff_le hδ hδ1 hp hp1
  have hs := (le_of_le_uDenseSchurWith (hu.trans (min_le_left _ _))).2.2.2.2.2.2.2
  have hsmall : 2 * (n + 1 : ℕ) * u ≤ δ / 4 := by
    have hb := (le_div_iff₀ (by positivity)).mp hs
    push_cast
    linarith
  have hAB : specNorm (A - B) ≤ δ / 4 * specNorm A := by
    have hr (a : ℝ) : |a - R a| ≤ u * max |a| 0 := by
      rw [max_eq_left (abs_nonneg a)]
      exact Real.abs_sub_roundNearest_le _ _
    have he := specNorm_sub_map_le (by positivity : 0 ≤ u) le_rfl hr
      (le_refl (n + 1)) (le_refl (n + 1)) A
    rw [max_eq_left (specNorm_nonneg A)] at he
    exact he.trans (mul_le_mul_of_nonneg_right hsmall (specNorm_nonneg A))
  have ho := (denseSchur_orth_le (half_pos hδ) ht hu).1
  have hfail := denseSchur_algorithm_measureReal_not_accepts_le hM hU hG hd x hI hIm hwin
    (half_pos hδ) ht hp hp1 hu hξ
  let good : Set Ω := {ω | (denseSchurSpecification Mch adm sG).Accepts
    (denseSchurAlgorithm Mch adm sU sG).program I smallEigResources (ξ ω) d x
    fun _ m => ((denseSchurProblem Mch adm).initial d x).store.EqOff
      (schurFp n (0, 0) (2, 0) (3, 0)) m.store ∧ SchurOutput (0, 0) (2, 0) (3, 0) A δ δ m}
  have hbad : P.real goodᶜ ≤ p := by
    refine (measureReal_mono ?_).trans hfail
    intro ω hw hsuc
    obtain ⟨st, hex, hpeak, hcount, hwork, hspan, hmem, hframe, hout⟩ := hsuc
    apply hw
    exact ⟨st, hex, hpeak, hcount, hwork, hspan, hmem, hframe,
      output_of_input_rounding hδ hδ1 (ho.trans (by linarith)) hAB hout⟩
  have htotal := measureReal_union_le (μ := P) good goodᶜ
  rw [Set.union_compl_self, probReal_univ] at htotal
  change 1 - p ≤ P.real good
  linarith

/-- The same original-input bounds hold for the factors returned by a bounded backend that
admits the supplied input and implements the primitive contracts. The memory and instruction
limits are fixed before sampling. -/
theorem denseSchur_originalInput_finite {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) {δ p : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    {Mch : Machine ℝ} (hM : StdModel ((2⁻¹ : ℝ) ^ denseSchurInputBits n δ p) id Mch)
    (hN : IsExactNatLit id Mch (n + 1))
    {law : ℕ → Measure ℝ} {sU sG : ℕ} (hU : law sU = volume.restrict (Set.Icc 0 1))
    (hG : law sG = gaussianReal 0 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → Tape ℝ} (hξ : IsTapeLaw law P ξ) :
    let d := denseSchurSizes n (δ / 2) p
    let hd : SchurSizes Mch denseSchurSizes d :=
      ⟨hN, δ / 2, p, half_pos hδ, by linarith, hp, hp1, rfl⟩
    let adm := Exists.intro d hd
    let x := denseSchurRoundedInput Mch δ p A adm
    let S := denseSchurSpecification Mch adm sG
    let alg := denseSchurAlgorithm Mch adm sU sG
    let model := smallEigModel (denseSchurProblem Mch adm) Mch sU
    ∀ (F : KernelMachine SmallEigOp Tst ℝ) (limits : KernelLimits),
      model.contracts d x F.abstractInterp → F.abstractInterp.IsMeasurable →
      (∀ o, ∃ w, F.abstractInterp.TapeLocal o w) →
      alg.program.checkBounds F smallEigResources (denseSchurProblem Mch adm).formats limits d
        ((denseSchurProblem Mch adm).initial d x) = .ok () →
      S.memory d ≤ limits.payloadBytes →
      Count.lift (A := ℕ) (fun _ _ => 1) (S.budget d) ≤ limits.instructions →
      (∀ ω, model.FinitePrimitives S F limits d x (ξ ω)) →
      1 - p ≤ P.real {ω | ∃ out, S.FiniteOutcome alg.program F smallEigResources limits
        (ξ ω) d x out ∧ SchurOutput (0, 0) (2, 0) (3, 0) A δ δ out.mem} := by
  intro d hd adm x S alg model F limits hI hIm hloc hadmit hmem hwork hprim
  have := hξ.isProbabilityMeasure
  have hgood := denseSchur_originalInput_success A hδ hδ1 hp hp1 hM hN hU hG hξ
    F.abstractInterp hI hIm hloc
  refine hgood.trans (measureReal_mono ?_)
  intro ω hω
  obtain ⟨st, hex, -, -, -, -, -, -, hout⟩ := hω
  obtain ⟨out, hfinite⟩ := alg.finiteOutcome F limits d hd x (ξ ω) (hprim ω) hadmit hmem hwork
  have hr := (Program.accessSafe_of_execBounded hfinite.execution).1
  obtain rfl := Reference.Execution.unique _ _ _ hex hr
  exact ⟨out, hfinite, hout⟩

end NLAlib.Schur
