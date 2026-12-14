/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.Relative
public import NLAlib.Eigensolvers.SpectralSubdivision.ScheduleWork

/-!
# Joint accuracy and instruction count for one subdivision trace

`schurWithRadius_success` and `relativeSchur_success` bound the probability that the drivers of
`NLAlib/Eigensolvers/SpectralSubdivision/Relative.lean` return accurate factors;
`schurProgram_work_le_of_conservativeSchedule` bounds the instruction count of a returned
counted execution. Neither statement mentions the other's execution. This module joins them on
the *same* trace: a returned run is a returned counted execution (`Ops.exec_mem`), its memory is
the one the driver decodes the factors from, and the schedule work bound applies to that
execution's cost.

Both branches of the automatic driver are covered. A nonzero computed scale returns its binary
scale times the triangular partner decoded from a `schurProgram` trace, whose cost is bounded.
At zero scale the definition returns the exact pair $(\mathbf{I},\mathbf{0})$ before calling
`schurProgram`. The theorem records the pair and makes no trace claim in that branch.
All counts concern the inner `schurProgram` execution. They exclude the scale pass, loading
and rounding the input, the output read and the rational schedule checker.

## Main results

* `NLAlib.SpectralSubdivision.exists_exec_of_run`: a returned run has a counted execution with
  the same memory.
* `NLAlib.SpectralSubdivision.schurProgram_run_work_le_of_schedule`,
  `NLAlib.SpectralSubdivision.schurProgram_run_work_le_of_conservativeSchedule`: the work bounds
  of `ScheduleWork` for a *returned* run.
* `NLAlib.SpectralSubdivision.unitSchur_exec_of_return`,
  `NLAlib.SpectralSubdivision.unitSchur_trace_work`: the trace and its cost behind `unitSchur`.
* `NLAlib.SpectralSubdivision.schurWithRadius_trace_work`,
  `NLAlib.SpectralSubdivision.relativeSchur_trace_work`,
  `NLAlib.SpectralSubdivision.relativeSchur_zero_branch`: the driver traces and both branches.
* `NLAlib.SpectralSubdivision.schurWithRadius_success_work`,
  `NLAlib.SpectralSubdivision.relativeSchur_success_work`: success *and* work on the same trace.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops MeasureTheory ProbabilityTheory
open FrobeniusScaling
open scoped Matrix

/-! ### The counted execution behind a returned run -/

/-- By `Ops.exec_mem`, a `schurProgram` run has a counted execution with the same memory. -/
theorem exists_exec_of_run {K : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {formats : Fin 5 → StorageFormat}
    {τ : Tape K} {d : Fin 3 → ℕ} {m out : Mem K}
    (h : schurProgram.run I R formats τ d m = some out) :
    ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K,
      exec schurProgram I R formats τ d m = some st ∧ st.mem = out := by
  have hm := exec_mem schurProgram I R formats τ d m
  exact Option.map_eq_some_iff.mp (hm.trans h)

/-- The `run` corollary of `NLAlib.SpectralSubdivision.schurProgram_work_le_of_schedule`
gives a counted execution at a schedule returned by the native selector. -/
theorem schurProgram_run_work_le_of_schedule {K : Type} {n : ℕ} {δ p : ℚ} {s : Schedule}
    (hs : schedule? n δ p = some s) (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {m out : Mem K}
    (hr : schurProgram.run I R formats τ ![n, s.depth, s.steps] m = some out) :
    ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K,
      exec schurProgram I R formats τ ![n, s.depth, s.steps] m = some st ∧ st.mem = out ∧
        (Dense.resources work workspace).work st.cost ≤
          κ * (6906603958 * n ^ 3 * requestBits n δ p ^ 2) := by
  obtain ⟨st, he, hm⟩ := exists_exec_of_run hr
  exact ⟨st, he, hm, schurProgram_work_le_of_schedule hs R work workspace κ hκ hwork he⟩

/-- The `run` corollary of
`NLAlib.SpectralSubdivision.schurProgram_work_le_of_conservativeSchedule` gives a counted
execution at the conservative schedule. -/
theorem schurProgram_run_work_le_of_conservativeSchedule {K : Type} {n : ℕ} (hn : 0 < n)
    (δ p : ℚ) (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {τ : Tape K} {formats : Fin 5 → StorageFormat}
    {m out : Mem K}
    (hr : schurProgram.run I R formats τ
      ![n, (conservativeSchedule n δ p).depth, (conservativeSchedule n δ p).steps] m = some out) :
    let b := schedule?.ceilLog (64 * n / (δ * p))
    ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K,
      exec schurProgram I R formats τ
          ![n, (conservativeSchedule n δ p).depth, (conservativeSchedule n δ p).steps] m =
        some st ∧
        st.mem = out ∧
        (Dense.resources work workspace).work st.cost ≤
          κ * (6906603958 * n ^ 3 * (b + 1) ^ 2) := by
  obtain ⟨st, he, hm⟩ := exists_exec_of_run hr
  exact ⟨st, he, hm,
    schurProgram_work_le_of_conservativeSchedule hn δ p R work workspace κ hκ hwork he⟩

/-! ### The trace of `unitSchur` -/

/-- The factors `unitSchur` returns are decoded from the memory of one counted execution of
`schurProgram` at the conservative schedule of the requested tolerance. -/
theorem unitSchur_exec_of_return {N : ℕ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape ℝ} {round : ℝ → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {ε p : ℚ} {Q T : Matrix (Fin N) (Fin N) ℂ}
    (h : unitSchur I resources τ round A ε p = some (Q, T)) :
    let d := ![N, (conservativeSchedule N ε p).depth, (conservativeSchedule N ε p).steps]
    let x := conservativeSchurInput A ε p round
    ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ,
      exec schurProgram I resources (problem (K := ℝ)).formats τ d
        ((problem (K := ℝ)).initial d x) = some st ∧ readSchur N st.mem = some (Q, T) := by
  dsimp only
  unfold unitSchur at h
  obtain ⟨m', hrun, hread⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st, he, hm⟩ := exists_exec_of_run hrun
  exact ⟨st, he, by rw [hm]; exact hread⟩

/-- The trace of `unitSchur` with the instruction count of that trace. -/
theorem unitSchur_trace_work {N : ℕ} (hN : 0 < N) {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape ℝ} {round : ℝ → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {ε p : ℚ} {Q T : Matrix (Fin N) (Fin N) ℂ}
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    (h : unitSchur I resources τ round A ε p = some (Q, T)) :
    let d := ![N, (conservativeSchedule N ε p).depth, (conservativeSchedule N ε p).steps]
    let x := conservativeSchurInput A ε p round
    let b := schedule?.ceilLog (64 * N / (ε * p))
    ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ,
      exec schurProgram I resources (problem (K := ℝ)).formats τ d
        ((problem (K := ℝ)).initial d x) = some st ∧
        readSchur N st.mem = some (Q, T) ∧
        (Dense.resources work workspace).work st.cost ≤
          κ * (6906603958 * N ^ 3 * (b + 1) ^ 2) := by
  dsimp only
  obtain ⟨st, he, hread⟩ := unitSchur_exec_of_return h
  exact ⟨st, he, hread,
    schurProgram_work_le_of_conservativeSchedule hN ε p _ work workspace κ hκ hwork he⟩

/-! ### The supplied-radius driver -/

/-- The trace of `schurWithRadius`: the returned triangular factor is the driver's binary scale
times the triangular partner decoded from one counted `schurProgram` execution of the
normalized input at half the requested tolerance. -/
theorem schurWithRadius_trace_work {N : ℕ} (hN : 0 < N)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape ℝ} {round : ℝ → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {R : ℝ} {δ p : ℚ} {Q T : Matrix (Fin N) (Fin N) ℂ}
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    (h : schurWithRadius I resources τ round A R δ p = some (Q, T)) :
    let α : ℝ := 2 ^ Int.clog 2 R
    let d := ![N, (conservativeSchedule N (δ / 2) p).depth,
      (conservativeSchedule N (δ / 2) p).steps]
    let x := conservativeSchurInput (normalized α A) (δ / 2) p round
    let b := schedule?.ceilLog (64 * N / ((δ / 2) * p))
    ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ,
      exec schurProgram I resources (problem (K := ℝ)).formats τ d
        ((problem (K := ℝ)).initial d x) = some st ∧
        (∃ T₀ : Matrix (Fin N) (Fin N) ℂ, readSchur N st.mem = some (Q, T₀) ∧
          T = (α : ℂ) • T₀) ∧
        (Dense.resources work workspace).work st.cost ≤
          κ * (6906603958 * N ^ 3 * (b + 1) ^ 2) := by
  dsimp only
  unfold schurWithRadius at h
  obtain ⟨a, hrun, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨Q₀, T₀⟩ := a
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
  obtain ⟨st, he, hread⟩ := unitSchur_exec_of_return hrun
  exact ⟨st, he, ⟨T₀, hread, rfl⟩,
    schurProgram_work_le_of_conservativeSchedule hN (δ / 2) p _ work workspace κ hκ hwork he⟩

/-! ### The automatic driver: zero branch and scaling branch -/

/-- With zero computed scale, `relativeSchur` returns $(\mathbf{I},\mathbf{0})$. -/
theorem relativeSchur_zero_branch {N : ℕ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape ℝ} {round : ℝ → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {δ p : ℚ}
    (hsc : scale I (load round A) = some 0) :
    relativeSchur I resources τ round A δ p = some ((1 : Matrix (Fin N) (Fin N) ℂ), 0) := by
  simp [relativeSchur, runScaled, hsc]

/-- The trace of the automatic driver: the value of its Frobenius scale pass, and, in the
scaling branch, the counted execution whose memory gives the returned factors. -/
theorem relativeSchur_trace_work {N : ℕ} (hN : 0 < N)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {τ : Tape ℝ} {round : ℝ → ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {δ p : ℚ} {Q T : Matrix (Fin N) (Fin N) ℂ}
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    (h : relativeSchur I resources τ round A δ p = some (Q, T)) :
    ∃ α : ℝ, scale I (load round A) = some α ∧
      ((α = 0 ∧ Q = 1 ∧ T = 0) ∨
        (α ≠ 0 ∧
          let d := ![N, (conservativeSchedule N (tolerance N δ) p).depth,
            (conservativeSchedule N (tolerance N δ) p).steps]
          let x := conservativeSchurInput (normalized α (load round A)) (tolerance N δ) p round
          let b := schedule?.ceilLog (64 * N / (tolerance N δ * p))
          ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ,
            exec schurProgram I resources (problem (K := ℝ)).formats τ d
              ((problem (K := ℝ)).initial d x) = some st ∧
              (Dense.resources work workspace).work st.cost ≤
                κ * (6906603958 * N ^ 3 * (b + 1) ^ 2) ∧
              ∃ T₀ : Matrix (Fin N) (Fin N) ℂ, readSchur N st.mem = some (Q, T₀) ∧
                T = (α : ℂ) • T₀)) := by
  rcases hsc : scale I (load round A) with _ | α
  · rw [relativeSchur, runScaled, hsc] at h
    contradiction
  · by_cases hz : α = 0
    · have hz' : scale I (load round A) = some 0 := by rw [hsc, hz]
      rw [relativeSchur_zero_branch hz'] at h
      have hp : ((1 : Matrix (Fin N) (Fin N) ℂ), (0 : Matrix (Fin N) (Fin N) ℂ)) = (Q, T) :=
        Option.some.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨0, by rw [hz], Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [relativeSchur, runScaled_of_ne_zero hsc hz] at h
      obtain ⟨a, hrun, hp⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨Q₀, T₀⟩ := a
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      obtain ⟨st, he, hread⟩ := unitSchur_exec_of_return hrun
      exact ⟨α, rfl, Or.inr ⟨hz, st, he,
        schurProgram_work_le_of_conservativeSchedule hN (tolerance N δ) p _ work workspace κ hκ
          hwork he, T₀, hread, rfl⟩⟩

/-! ### Success and work on the same trace -/

/-- Joint accuracy and work with supplied radius for a complex square input of size $N>0$.
Assume a positive radius bounding the spectral norm of the input.
Use a standard machine with exact one, half and size, a measurable relative rounding map,
Gaussian and uniform tape streams, and multiplication, QR and triangular solve error contracts.
For tolerance and failure budget in $(0,1/2)$, take $\varepsilon=\delta/2$,
$b=\lceil\log_2(64N/(\varepsilon p))\rceil$ and $s=2^b$. Assume $0\le u\le s^{-2500}$,
$0\le\mathrm{price}(k)u\le s^{-2500}$ for all $k\le N$, range at least $s^{360}$ and kernel
costs bounded by $\kappa$ times one plus the cube of the largest dimension, $\kappa\ge 1$.
With probability at least $1-p$ the driver
returns an upper triangular factor within the requested radius-scaled residual
and Gram defect *and*
those factors decode from the memory of one counted `schurProgram` execution of the normalized
input at half the requested tolerance. The work of this inner execution alone is at most
$\kappa\cdot 6906603958\,N^3(b+1)^2$ with $b=\lceil\log_2(64N/(\varepsilon p))\rceil$.
Both conjuncts concern the same $\omega$ and the same execution. No printed source. -/
theorem schurWithRadius_success_work {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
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
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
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
      specNorm (Qᴴ * Q - 1) ≤ δ ∧
      ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ,
        exec schurProgram I (Dense.resources work workspace) (problem (K := ℝ)).formats
            (fun i t => decode (round (ξ ω i t)))
            ![N, (conservativeSchedule N ε p).depth, (conservativeSchedule N ε p).steps]
            ((problem (K := ℝ)).initial
              ![N, (conservativeSchedule N ε p).depth, (conservativeSchedule N ε p).steps]
              (conservativeSchurInput (normalized ((2 : ℝ) ^ Int.clog 2 R) A) ε p
                (decode ∘ round))) = some st ∧
          (∃ T₀ : Matrix (Fin N) (Fin N) ℂ, readSchur N st.mem = some (Q, T₀) ∧
            T = (((2 : ℝ) ^ Int.clog 2 R : ℝ) : ℂ) • T₀) ∧
          (Dense.resources work workspace).work st.cost ≤
            κ * (6906603958 * N ^ 3 * (schedule?.ceilLog (64 * N / (ε * p)) + 1) ^ 2)} := by
  intro N ε s I prec prices range
  have := ht.isProbabilityMeasure
  refine (schurWithRadius_success ht hg unif round decode hr M mm qr solve hm one half hu err hmul
    hqr htr work workspace exactN A R hR radius hδ hδ' hp hp' prec prices range).trans
    (measureReal_mono ?_)
  rintro ω ⟨Q, T, hret, tri, res, orth⟩
  exact ⟨Q, T, hret, tri, res, orth,
    schurWithRadius_trace_work (N := N) (Nat.succ_pos n) work workspace κ hκ hwork hret⟩

/-- Joint accuracy and work with automatic scaling for a complex square input of size $N>0$.
Use a standard machine with exact one, half and size, a measurable relative rounding map,
Gaussian and uniform tape streams, and multiplication, QR and triangular solve error contracts.
For tolerance and failure budget in $(0,1/2)$, take
$\varepsilon=\delta/(64(\lfloor\sqrt{N}\rfloor+1))$,
$b=\lceil\log_2(64N/(\varepsilon p))\rceil$ and $s=2^b$. Assume $0\le u\le s^{-2500}$,
$0\le\mathrm{price}(k)u\le s^{-2500}$ for all $k\le N$, range at least $s^{360}$ and kernel
costs bounded by $\kappa$ times one plus the cube of the largest dimension, $\kappa\ge 1$.
With probability at least $1-p$ the driver
returns an upper triangular factor within the requested *relative* residual and Gram defect
*and*, for the same $\omega$, the value $\alpha$ of the rounded Frobenius pass is recorded with
one of two outcomes. For $\alpha = 0$ the returned pair is exactly
$(\mathbf{I},\mathbf{0})$. For $\alpha \ne 0$ the
returned factor is $\alpha$ times the triangular partner decoded from the memory of one counted
`schurProgram` execution of `normalized α (load A)` at the internal tolerance. The work of
this inner execution alone is at most $\kappa\cdot 6906603958\,N^3(b+1)^2$. No printed source. -/
theorem relativeSchur_success_work {W Ωs : Type} [Countable W] [MeasurableSpace Ωs]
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
    (work workspace : MatrixOp → List ℕ → ℕ) (κ : ℕ) (hκ : 1 ≤ κ)
    (hwork : ∀ o ds, work o ds ≤ κ * (1 + (ds.foldr max 0) ^ 3))
    {n : ℕ} (exactN : IsExactNatLit id M (n + 1))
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
      specNorm (Qᴴ * Q - 1) ≤ δ ∧
      ∃ α : ℝ, scale I (load (decode ∘ round) A) = some α ∧
        ((α = 0 ∧ Q = 1 ∧ T = 0) ∨
          (α ≠ 0 ∧
            ∃ st : St (DenseOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ,
              exec schurProgram I (Dense.resources work workspace) (problem (K := ℝ)).formats
                  (fun i t => decode (round (ξ ω i t)))
                  ![N, (conservativeSchedule N ε p).depth, (conservativeSchedule N ε p).steps]
                  ((problem (K := ℝ)).initial
                    ![N, (conservativeSchedule N ε p).depth, (conservativeSchedule N ε p).steps]
                    (conservativeSchurInput (normalized α (load (decode ∘ round) A)) ε p
                      (decode ∘ round))) = some st ∧
                (Dense.resources work workspace).work st.cost ≤
                  κ * (6906603958 * N ^ 3 * (schedule?.ceilLog (64 * N / (ε * p)) + 1) ^ 2) ∧
                ∃ T₀ : Matrix (Fin N) (Fin N) ℂ, readSchur N st.mem = some (Q, T₀) ∧
                  T = (α : ℂ) • T₀))} := by
  intro N ε s I prec prices range
  have := ht.isProbabilityMeasure
  refine (relativeSchur_success ht hg unif round decode hr M mm qr solve hm one half hu err hmul
    hqr htr work workspace exactN A hδ hδ' hp hp' prec prices range).trans
    (measureReal_mono ?_)
  rintro ω ⟨Q, T, hret, tri, res, orth⟩
  exact ⟨Q, T, hret, tri, res, orth,
    relativeSchur_trace_work (N := N) (Nat.succ_pos n) work workspace κ hκ hwork hret⟩

end NLAlib.SpectralSubdivision
