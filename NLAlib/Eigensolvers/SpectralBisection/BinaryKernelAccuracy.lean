/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryKernelReference
public import NLAlib.Eigensolvers.SpectralBisection.ProbabilityTransfer

/-!
# Probability guarantee for the checked, normalized binary solve

The bound counts both inaccurate answers and failures to return. It adds Shah's numerical
failure allowance to the probability of violating a local scalar or integer range check.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace.kernelSolve_failure_le` applies to
  the stored output blocks of the supplied-kernel solve called by the automatic driver.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace

open Ops ScalarArithmetic MeasureTheory ProbabilityTheory

variable {K : Type} [Inhabited K] {F : WordFormat K} {n : ℕ} {δ p : K}

/-- The checked inner solve at the actual computed schedule returns accurate output blocks
except on an event of mass at most the requested probability plus the probability that a
visited arithmetic instruction exceeds the format's range. -/
theorem kernelSolve_failure_le [MeasurableSpace K] [MeasurableSingletonClass K]
    (s : ParameterTrace F n δ p) (hs : s.Enclosures) (hn : 2 ≤ n)
    (hp : 0 < F.decode p) (hp1 : F.decode p ≤ 1)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    (unif gauss : ℝ → K) {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate (F.machine.toFloatMachine F.decode mm qr
      (F.machine.uniformSample unif) (F.machine.normalSample gauss))
      F.decode u floor bound muM muQ cN)
    (hUnif : Measurable unif) (hGauss : Measurable gauss)
    (hUR : (Set.range unif).Countable) (hGR : (Set.range gauss).Countable)
    (hMM : Monotone muM) (hQR : Monotone muQ) (hM0 : 0 ≤ muM 0) (hQ0 : 0 ≤ muQ 0)
    (hCN : 0 ≤ cN) (prec : s.Precision u floor bound cN muM muQ)
    (B : Matrix (Fin n) (Fin n) (K × K)) (hB : (decodeMatrix F.decode B).IsHermitian)
    (radius : specNorm (decodeMatrix F.decode B) ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {law : ℕ → Measure ℝ}
    {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law)
    {μ : Mem K} {a par uout dv : ℕ × ℕ} (lit : IsExactNatLit F.decode F.machine (max n 4))
    (live : μ.Live [a, par, uout, dv])
    (cells : μ.store.readBlock a.1 a.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix B))
    (params : μ.store.readBlock par.1 par.2 3 =
      some [s.word (6, 0), s.word (6, 1), s.word (6, 2)])
    (room : μ.Room [uout, dv] [2 * (n * n), n])
    (disj : Fp.Disj (Store.inBlock uout.1 uout.2 (2 * (n * n))) (Store.inBlock dv.1 dv.2 n)) :
    let tape := fun ω => roundTape unif gauss (ideal ω)
    let body := (bisectionProgram (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).body
    let env := Env.frame [n, s.dims 1, s.dims 2] [a, par, uout, dv]
    P.real {ω | ¬ ∃ ν, eval (kernelInterp F mm qr) (tape ω) (body.link kernelTable) env μ = some ν ∧
      StoresApproxDiagonalization F.decode B (2 * F.decode (s.word (6, 1)))
        (F.decode (s.word (6, 1)) / 3) uout dv ν} ≤
      F.decode p + P.real {ω | ¬ PrimitiveRange.Holds (kernelReference F mm qr) (tape ω)
        (kernelGuard F) body env μ} := by
  dsimp only
  let tape := fun ω => roundTape unif gauss (ideal ω)
  let T := fun ω => tapeMachine F.machine F.decode mm qr n μ.pos (tape ω)
  let R := s.word (6, 0)
  let ε := s.word (6, 1)
  let β := s.word (6, 2)
  let result := fun ω => eigh (T ω) (s.dims 2) (s.dims 1) B R ε β
    (eighSlotTree (T ω) n (s.dims 2) R β 0 0 ⟨n, B, R, ε, s.dims 1⟩)
  let bad := {ω | ¬ IsApproxDiagonalization (decodeMatrix F.decode B)
    (decodeMatrix F.decode (result ω).1) (fun i => F.decode ((result ω).2 i))
    (2 * F.decode ε) (F.decode ε / 3)}
  let body := (bisectionProgram (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).body
  let env := Env.frame [n, s.dims 1, s.dims 2] [a, par, uout, dv]
  let outOfRange := {ω | ¬ PrimitiveRange.Holds (kernelReference F mm qr) (tape ω)
    (kernelGuard F) body env μ}
  have accuracy : P.real bad ≤ F.decode p := s.failure_le hs hn hp hp1 F.machine mm qr
    unif gauss hAcc hUnif hGauss hUR hGR hMM hQR hM0 hQ0 hCN prec B hB radius hTape hStream μ.pos
  apply le_trans (b := P.real (bad ∪ outOfRange))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h
    by_contra outside
    have good : ω ∉ bad := fun h => outside (Or.inl h)
    have safe : ω ∉ outOfRange := fun h => outside (Or.inr h)
    change ¬ ¬ _ at good safe
    obtain ⟨ν, hv, _, _, hwords⟩ := kernelSolve_writes F mm qr B (tape ω)
      (L := s.dims 1) (fuel := s.dims 2) lit live cells params room disj (not_not.mp safe)
    exact h ⟨ν, hv, result ω, hwords, not_not.mp good⟩
  · exact (measureReal_union_le bad outOfRange).trans (add_le_add_left accuracy _)

end NLAlib.SpectralBisection.BinaryPrograms.ParameterTrace
