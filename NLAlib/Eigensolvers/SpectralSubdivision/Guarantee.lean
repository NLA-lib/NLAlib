/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Launch

/-!
# Original-input accuracy of spectral subdivision

The dense solver runs from its declared input, including componentwise rounding of
the original matrix. The probability bound covers fallback, missing returns, failure
of upper triangularity and both spectral-norm inequalities.

## Main results

* `NLAlib.SpectralSubdivision.conservativeSchur_success` bounds the probability of joint
  original-input accuracy and successful return of `schurProgram.run`.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision
open Ops MeasureTheory ProbabilityTheory
open scoped Matrix

/-- Matrix, perturbation amplitude and grid spacing supplied to the conservative solver. -/
noncomputable def conservativeSchurInput {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (δ p : ℚ)
    (round : ℝ → ℝ) :
    (problem (K := ℝ)).Input
      ![N, (conservativeSchedule N δ p).depth, (conservativeSchedule N δ p).steps] :=
  let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(δ*p))
  (inputs (K := ℝ)).input _ (A.map (fun z => (round z.re,round z.im)),![1/s^4,8/s^102]) trivial

private theorem input_budget {N : ℕ} {s u δ : ℝ} (hs : 256 ≤ s) (scale : 128 * N ≤ s * δ)
    (prec : u ≤ 1 / s ^ 2500) : 2 * N * u ≤ δ := by
  have hS : 0 < s := by linarith
  have hd : s ≤ s ^ 2500 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ s) (by decide : 1 ≤ 2500)
  calc
    _ ≤ 2 * N * (1/s) := mul_le_mul_of_nonneg_left (prec.trans (one_div_le_one_div_of_le hS hd))
      (by positivity)
    _ = 2 * N / s := by ring
    _ ≤ δ := (div_le_iff₀ hS).mpr (by linarith)

private theorem decoded_eye {N : ℕ} (M : Machine ℝ) (hz : M.lit 0 = 0) (one : M.lit 1 = 1) :
    decodeMatrix id (Matrix.of fun i j : Fin N => (if i = j then M.lit 1 else M.lit 0,M.lit 0)) =
      1 := by
  ext i j : 1
  by_cases e : i = j <;> simp [e,decodeMatrix,decodeComplex,hz,one,Matrix.one_apply,Complex.ext_iff]

private theorem accurate_scalar {N : ℕ} (small : ¬1 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    {Q T : Matrix (Fin N) (Fin N) (ℝ × ℝ)} {δ f : ℝ} {m : Mem ℝ} (eye : decodeMatrix id Q = 1)
    (dist : specNorm (decodeMatrix id T - A) ≤ δ) (hδ : 0 ≤ δ) (zero : f = 0)
    (q : m.store.readBlock 2 0 (2 * (N * N)) = some ((EntryCodec.pair ℝ).packFinMatrix Q))
    (t : m.store.readBlock 3 0 (2 * (N * N)) = some ((EntryCodec.pair ℝ).packFinMatrix T))
    (flag : m.store.get 4 0 = some f) : StoresApproxSchur id A δ m := by
  refine ⟨Q,T,f,?_,zero,?_,?_,?_⟩
  · simp [Mem.readBlocks,q,t,Store.readBlock_one_of_get flag]
  · intro i j h
    exact False.elim (by have := i.isLt; have := j.isLt; change j.val < i.val at h; omega)
  · rw [specNorm_sub_comm] at dist
    simpa only [eye,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] using dist
  · simpa [eye,specNorm_zero] using hδ

/-- Spectral subdivision of an arbitrary normalized complex matrix. Under the
standard scalar and dense kernel accuracy contracts, independent Gaussian and uniform
streams, and the conservative precision and range budgets, the actual native run fails
to return a zero status and accurate Schur factors with probability at most `p`.
The residual is for the original matrix before componentwise rounding. -/
theorem conservativeSchur_failure {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : IsMatMulErr (decodeComplex id) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex id) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex id) (fun f => f = 0) u 0 Ω price solve)
    (work workspace : MatrixOp → List ℕ → ℕ) {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (normA : specNorm A ≤ 1)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := n + 1
    let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(δ*p))
    let cfg := conservativeSchedule N δ p
    let I := denseInterp M id (EntryCodec.pair ℝ) mm qr solve
    let x := conservativeSchurInput A δ p (decode ∘ round)
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    μ.real {ω | ¬ReturnsApproxSchur id A δ I (Dense.resources work workspace)
      (fun i t => decode (round (ξ ω i t))) cfg.depth cfg.steps x} ≤ p := by
  intro N s cfg I x prec prices range
  let τ := fun ω i t => decode (round (ξ ω i t))
  let d := ![N,cfg.depth,cfg.steps]
  let zeroTape : Tape ℝ := fun _ _ => 0
  let F := denseFunctions M (EntryCodec.pair ℝ) mm qr (solve := solve)
  have loc : ∀ o, I.TapeLocal o (F o).win :=
    fun o => Interp.ofFns_tapeLocal (Tst := CmpTst ⊕ IdxTst) F o
  have scalar : IsScalar M I := (denseInterp_contracts M id (EntryCodec.pair ℝ) mm qr solve).1
  obtain ⟨m,entry,_,pos,len,par,mat,eye,_,flag⟩ :=
    wp_total_iff.mp (schurEntry_writes (n := N) (L := cfg.depth) (c := cfg.steps) scalar zeroTape x)
  have actual (ω) : schurProgram.run I (Dense.resources work workspace) (problem (K := ℝ)).formats
      (τ ω) d (problem.initial d x) = if 1 < N then
        eval I (τ ω) subdivide (Env.frame [N,cfg.depth,cfg.steps] [(1,0),(3,0),(2,0),(4,0)]) m
        else some m := by
    apply run_after_schurEntry (I := I) work workspace (τ ω) (n := N) (L := cfg.depth)
      (c := cfg.steps) x m len
    apply (run_follows (I := I) (k := fun o => (F o).win) loc zeroTape (τ ω) schurEntry
      (Program.environment (b := 5) d) (problem.initial d x) m entry).2
    intro i _ hi
    omega
  let Q := Matrix.of fun i j : Fin N => (if i = j then M.lit 1 else M.lit 0,M.lit 0)
  have idQ : decodeMatrix id Q = 1 := decoded_eye M hm.zero one
  let T := A.map fun z => (decode (round z.re),decode (round z.im))
  let B := decodeMatrix id T
  have hB : specNorm (B-A) ≤ 2 * N * u :=
    root_input_error_of_rounding A normA (decode ∘ round) hu err
  have gamma : m.store.get 1 0 = some (1/s^4) :=
    Store.get_of_readBlock par (j := 0) (by decide) 0
  have spacing : m.store.get 1 1 = some (8/s^102) :=
    Store.get_of_readBlock par (j := 1) (by decide) 0
  have := ht.isProbabilityMeasure
  by_cases big : 1 < N
  · have bound := measureReal_not_subdivide_le ht hg unif round decode hr M mm qr solve hm one half
      hu err hmul hqr htr big exactN hδ hδ' hp hp' A B normA hB m len mat flag Q idQ eye
      prec prices range gamma spacing
    refine (measureReal_mono ?_).trans bound
    intro ω fail
    rintro ⟨out,run,ok⟩
    exact fail ⟨out,(actual ω).trans ((if_pos big).trans run),ok⟩
  · obtain ⟨hs,_,_,scale,_⟩ := conservativeSchedule_scale_bounds (Nat.succ_pos n) hδ hδ' hp hp'
    have ok := accurate_scalar big idQ (hB.trans (input_budget hs scale prec))
      (by exact_mod_cast hδ.le) hm.zero eye mat flag
    have empty : {ω | ¬ReturnsApproxSchur id A δ I (Dense.resources work workspace)
        (τ ω) cfg.depth cfg.steps x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω fail =>
      fail ⟨m,(actual ω).trans (if_neg big),ok⟩
    rw [show {ω | ¬ReturnsApproxSchur id A δ I (Dense.resources work workspace)
        (fun i t => decode (round (ξ ω i t))) cfg.depth cfg.steps x} = ∅ from
      empty,measureReal_empty]
    exact_mod_cast hp.le

/-- Fix $\mathbf A\in\mathbb C^{n\times n}$ with $n\ge1$, $\|\mathbf A\|_2\le1$, and
rational $0<\delta,p<1/2$. Set $b=\lceil\log_2(64n/(\delta p))\rceil$ and $s=2^b$.
Use the conservative subdivision schedule and the standard arithmetic and dense-kernel
contracts with $u\max(1,\max_{k\le n}\mu(k))\le s^{-2500}$ and $\Omega\ge s^{360}$.
With probability at least $1-p$ the run returns status zero, an upper triangular
$\mathbf T$, and a basis $\mathbf Q$ satisfying
$\|\mathbf A-\mathbf Q\mathbf T\mathbf Q^{\mathsf{H}}\|_2\le\delta$ and
$\|\mathbf Q^{\mathsf{H}}\mathbf Q-\mathbf I\|_2\le\delta$. -/
theorem conservativeSchur_success {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
    [MeasurableSpace W] [MeasurableSingletonClass W] {μ : Measure Ωs} {law : ℕ → Measure ℝ}
    {ξ : Ωs → Tape ℝ} (ht : IsTapeLaw law μ ξ) (hg : law Stream.gauss = gaussianReal 0 1)
    (unif : law Stream.unif = volume.restrict (Set.Ioc 0 1))
    (round : ℝ → W) (decode : W → ℝ) (hr : Measurable round) (M : Machine ℝ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ)) (solve : RightUpperSolve ℝ (ℝ × ℝ))
    {u Ω : ℝ} {price : ℕ → ℝ} (hm : StdModel u id M) (one : M.lit 1 = 1)
    (half : M.lit (1 / 2) = 1 / 2) (hu : 0 ≤ u) (err : ∀ y, |decode (round y) - y| ≤ u * |y|)
    (hmul : IsMatMulErr (decodeComplex id) u 0 Ω price mm)
    (hqr : IsQRErr (decodeComplex id) u 0 Ω price qr)
    (htr : IsTrsmErr (decodeComplex id) (fun f => f = 0) u 0 Ω price solve)
    (work workspace : MatrixOp → List ℕ → ℕ) {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (normA : specNorm A ≤ 1)
    {δ p : ℚ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hp : 0 < p) (hp' : p < 1 / 2) :
    let N := n + 1
    let s : ℝ := 2 ^ schedule?.ceilLog (64*N/(δ*p))
    let cfg := conservativeSchedule N δ p
    let I := denseInterp M id (EntryCodec.pair ℝ) mm qr solve
    let x := conservativeSchurInput A δ p (decode ∘ round)
    u ≤ 1 / s ^ 2500 → (∀ k ≤ N, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) → s ^ 360 ≤ Ω →
    1 - (p : ℝ) ≤ μ.real {ω | ReturnsApproxSchur id A δ I (Dense.resources work workspace)
      (fun i t => decode (round (ξ ω i t))) cfg.depth cfg.steps x} := by
  intro N s cfg I x prec prices range
  let d := ![N,cfg.depth,cfg.steps]
  let τ := fun ω i t => decode (round (ξ ω i t))
  let F := denseFunctions M (EntryCodec.pair ℝ) mm qr (solve := solve)
  let ok := fun ω => ReturnsApproxSchur id A δ I (Dense.resources work workspace) (τ ω)
      cfg.depth cfg.steps x
  have good : MeasurableSet {ω | ok ω} := by
    have meas := measurableSet_rounded_return F (I := I) rfl schurProgram.body
      (Program.environment (b := 5) d) (problem.initial d x) round hr decode ht
      (StoresApproxSchur id A δ)
    have run (ω) : schurProgram.run I (Dense.resources work workspace) (problem (K := ℝ)).formats
        (τ ω) d (problem.initial d x) =
        eval I (τ ω) schurProgram.body (Program.environment (b := 5) d) (problem.initial d x) := by
      unfold Program.run Ops.run
      rw [if_pos ⟨wellTyped_schurProgram work workspace,by simp [Problem.initial]⟩]
    convert meas using 1
    ext ω
    change (∃ out, schurProgram.run I _ _ (τ ω) d (problem.initial d x) = some out ∧ _) ↔ _
    rw [run]
    rfl
  have failure := conservativeSchur_failure ht hg unif round decode hr M mm qr solve hm one half
    hu err hmul hqr htr work workspace exactN A normA hδ hδ' hp hp' prec prices range
  have := ht.isProbabilityMeasure
  change μ.real {ω | ok ω}ᶜ ≤ (p : ℝ) at failure
  rw [probReal_compl_eq_one_sub good] at failure
  change 1 - (p : ℝ) ≤ μ.real {ω | ok ω}
  linarith

/-- Interpreting the stored triangular factor in the original units multiplies the residual
tolerance by the normalization scale. The same returned basis keeps its orthogonality bound. -/
theorem StoresApproxSchur.rescale {K : Type} {N : ℕ} {dec : K → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {δ α : ℝ} {m : Mem K}
    (out : StoresApproxSchur dec A δ m) (hα : 0 ≤ α) :
    ∃ (Q T : Matrix (Fin N) (Fin N) (K × K)) (flag : K),
      m.readBlocks [(2,0),(3,0),(4,0)] [2*(N*N),2*(N*N),1] =
        some [(EntryCodec.pair K).packFinMatrix Q,(EntryCodec.pair K).packFinMatrix T,[flag]] ∧
      dec flag = 0 ∧ ((α : ℂ) • decodeMatrix dec T).IsUpperTriangular ∧
      specNorm ((α : ℂ) • A - decodeMatrix dec Q * ((α : ℂ) • decodeMatrix dec T) *
        (decodeMatrix dec Q)ᴴ) ≤ α * δ ∧
      specNorm ((decodeMatrix dec Q)ᴴ * decodeMatrix dec Q - 1) ≤ δ := by
  obtain ⟨Q,T,flag,words,ok,tri,residual,unitary⟩ := out
  refine ⟨Q,T,flag,words,ok,?_,?_,unitary⟩
  · intro i j h
    simp [Matrix.smul_apply,tri h]
  · rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,specNorm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left residual hα

end NLAlib.SpectralSubdivision
