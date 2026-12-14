/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RunTheorem
public import NLAlib.Eigensolvers.FrobeniusScaling

/-!
# Relative backward error for Hermitian spectral bisection

The measured binary scale supplies a unit-radius input to Shah's spectral bisection.
The driver reads the returned basis and eigenvalues and rescales the eigenvalues.

## Main results

* `NLAlib.SpectralBisection.bisectionWithRadius_success` uses the radius supplied to the program.
* `NLAlib.SpectralBisection.relativeBisection_success` applies to every Hermitian input
  of order at least one.
-/

@[expose] public section
namespace NLAlib.SpectralBisection
open Ops MeasureTheory ProbabilityTheory FrobeniusScaling
open scoped Matrix MatrixOrder

/-- Working tolerance for Shah's unit-radius theorem. -/
noncomputable def bisectionTolerance (N : ℕ) (δ : ℚ) : ℝ :=
  min (tolerance N δ : ℝ) (2⁻¹ ^ 15)

/-- Pack the stored matrix and the three parameter words of spectral bisection. -/
def radiusInput (d : Fin 3 → ℕ) (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (R δ β : ℝ) :=
  (inputs (K := ℝ) (· = d) ⟨d, rfl⟩).toInputs.input d
    (A.map (fun z => (z.re,z.im)),![R,δ,β]) trivial

/-- The unit-radius input used after Frobenius scaling. -/
abbrev unitRadiusInput (d : Fin 3 → ℕ) (C : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (ε β : ℝ) :=
  radiusInput d C 1 ε β

/-- Read the output basis and the vector of real eigenvalues. -/
noncomputable def readBisection (N : ℕ) (m : Mem ℝ) :
    Option (Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ)) := do
  let [q,e] ← m.readBlocks (resultOperands N 0 0 (2, 0) (3, 0)) (resultLengths N) | none
  return (decodeMatrix id ((EntryCodec.pair ℝ).matrix N N q),fun i => e[i.val]?.getD 0)

private theorem readBisection_of_stored {N : ℕ} {m : Mem ℝ}
    {result : Matrix (Fin N) (Fin N) (ℝ × ℝ) × (Fin N → ℝ)}
    (stored : StoresResult N 0 0 (2, 0) (3, 0) result m.store) :
    readBisection N m = some (decodeMatrix id result.1,result.2) := by
  unfold readBisection
  rw [(storesResult_iff_readBlocks (m := m)).mp stored]
  have values : (fun i : Fin N => (List.ofFn result.2)[i.val]?.getD 0) = result.2 := by
    funext i
    simp
  change some (decodeMatrix id ((EntryCodec.pair ℝ).matrix N N _),_) = _
  rw [EntryCodec.matrix_packFinMatrix,values]

/-- Run the native bisection program with the supplied radius and read the returned factors. -/
noncomputable def bisectionWithRadius (d : Fin 3 → ℕ) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (τ : Tape ℝ)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (R δ β : ℝ) :=
  let x := radiusInput d A R δ β
  let P := problem (K := ℝ) (· = d) ⟨d, rfl⟩
  (bisectionProgram.run I resources P.formats τ d (P.initial d x)).bind (readBisection (d 0))

/-- Bisection with an input-dependent binary scale and eigenvalues in original units. -/
@[deprecated_arg R resources (since := "2026-12-07")]
noncomputable def relativeBisection (d : Fin 3 → ℕ) (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (resources : ResourceModel DenseOp (CmpTst ⊕ IdxTst)) (τ : Tape ℝ) (round : ℝ → ℝ)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (δ : ℚ) (β : ℝ) :
    Option (Matrix (Fin (d 0)) (Fin (d 0)) ℂ × (Fin (d 0) → ℝ)) :=
  runScaled I round A (1,0)
    (fun C => bisectionWithRadius d I resources τ C 1 (bisectionTolerance (d 0) δ) β)
    (fun α out => (out.1,fun i => α * out.2 i))

/-- An odd componentwise rounding map preserves Hermitian symmetry. -/
theorem load_hermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {round : ℝ → ℝ} (odd : ∀ x, round (-x) = -round x) : (load round A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [show load round A i j = ⟨round (A i j).re,round (A i j).im⟩ from rfl, ← hA.apply i j]
  apply Complex.ext <;> simp [load,odd]

private theorem normalized_hermitian {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) (α : ℝ) : (normalized α B).IsHermitian :=
  hB.smul (by simp [IsSelfAdjoint])

private theorem diagonal_rescale {N : ℕ} (α : ℝ) (v : Fin N → ℝ) :
    Matrix.diagonal (fun i => ((α * v i : ℝ) : ℂ)) =
      (α : ℂ) • Matrix.diagonal (fun i => (v i : ℂ)) := by
  ext i j : 1
  by_cases h : i = j <;> simp [Matrix.smul_apply,h]

/-- Fix a stored Hermitian matrix of order at least one with $\|\mathbf{A}\|_2\le R$, $R>0$.
Assume the precision and iteration conditions adapted from [Shah2024, Theorem 4.2]
for accuracy $0<\delta\le 2^{-15}$ and failure
probability $0<p\le1$. The run returns a basis and real eigenvalues with probability at least
$1-p$. Their residual is at most $2\delta R$ and the basis singular values are within
$\delta/3$ of one. -/
theorem bisectionWithRadius_success
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ)
    (d : Fin 3 → ℕ) (hLit : IsExactNatLit id M (max (d 0) 4)) (hN : 1 ≤ d 0)
    (hT : Monotone T) (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (hMatrix : ∀ o ds, matrixWork o ds ≤ T (ds.foldr max 0))
    (roundUnif roundGaussian : ℝ → ℝ)
    {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate (M.toFloatMachine id mm qr (M.uniformSample roundUnif)
      (M.normalSample roundGaussian)) id u floor bound muM muQ cN)
    (hUnif : Measurable roundUnif) (hGaussian : Measurable roundGaussian)
    (hUnifRange : (Set.range roundUnif).Countable)
    (hGaussianRange : (Set.range roundGaussian).Countable)
    (hMuM : Monotone muM) (hMuQ : Monotone muQ)
    (hMuM0 : 0 ≤ muM 0) (hMuQ0 : 0 ≤ muQ 0) (hCN : 0 ≤ cN)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (hA : A.IsHermitian)
    (R : ℝ) (hR : 0 < R) (radius : specNorm A ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (small : δ ≤ 2⁻¹ ^ 15)
    {p β : ℝ} (hp : 0 < p) (hpMax : p ≤ 1)
    (hDepth : bisectionDepth δ ≤ d 1) (hBeta : 0 < β)
    (hBetaMax : β ≤ ((d 1 : ℝ) - 1) ^ 2 * δ * √p /
      (52 * (d 1 : ℝ) ^ 2 * (2 * d 1 - 1) *
        √(d 0 * min (d 0 : ℝ) (d 1 + 1) * min (d 0 : ℝ) (Real.exp 1)) *
        (2 * √2 * √(d 0 : ℝ) + √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p)))))
    {steps : ℝ}
    (hSteps : steps = newtonSchulzSteps (p / (12 * d 0 * d 1 * (d 1 + 1)))
      (β / (16 * d 0)))
    (hSign : 146 * d 0 * d 1 * (d 1 + 1) * (4 * muM (d 0) + 10 + 10 * √(d 0 : ℝ)) * u ≤
      p * β)
    (hStop : 2048 * (d 0 + steps + 1) * (4 * muM (d 0) + 10 + 10 * √(d 0 : ℝ)) * u ≤
      β)
    (hDeflate : 16 * (4 * muQ (d 0) + 4 * √(d 0 : ℝ) * (cN + 1) + 2 * muM (d 0) + 1) * u ≤
      β)
    (hFuel : steps ≤ d 2) (hFloorNonneg : 0 ≤ floor)
    (hFloor : floor * (100 * d 0 * √(d 0 : ℝ)) ≤
      min (√(p / (8 * d 0 * min (d 0 : ℝ) (d 1 + 1))))
        (δ * min R 1))
    (hBound : 16 * (2 * R + d 0 + 2 * d 1 + 2 * √2 * √(d 0 : ℝ) +
      √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p))) ≤ bound)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (hI : (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) M id (EntryCodec.pair ℝ)
      mm qr (Dense.resources matrixWork matrixWorkspace)).contracts d (radiusInput d A R δ β) I)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    1 - p ≤ P.real {ω | ∃ Q v, bisectionWithRadius d I (Dense.resources matrixWork matrixWorkspace)
      (roundTape roundUnif roundGaussian (ideal ω)) A R δ β = some (Q,v) ∧
      IsApproxDiagonalization A Q v (2 * δ * R) (δ / 3)} := by
  let x := radiusInput d A R δ β
  let resources := Dense.resources matrixWork matrixWorkspace
  let τ := fun ω => roundTape roundUnif roundGaussian (ideal ω)
  have decoded : decodeMatrix id (inputMatrix d x) = A := by ext; rfl
  have failure := measureReal_not_accepts_countedSpecification_le (admitted := ⟨d, rfl⟩)
    (domain := (· = d)) M id mm qr matrixWork matrixWorkspace T (fun _ e => e.symm ▸ hLit)
    (fun _ e => e.symm ▸ hN) hT hadd hMatrix roundUnif roundGaussian hAcc hUnif hGaussian
    hUnifRange hGaussianRange hMuM hMuQ hMuM0 hMuQ0 hCN (d := d) rfl x
    (by rw [decoded]; exact hA) (by rw [decoded]; exact radius) hR hδ small hp hpMax
    hDepth hBeta hBetaMax hSteps hSign hStop hDeflate hFuel hFloorNonneg hFloor hBound I hI
    hTape hStream
  let E := {ω | ∃ Q v, bisectionWithRadius d I resources (τ ω) A R δ β = some (Q,v) ∧
    IsApproxDiagonalization A Q v (2 * δ * R) (δ / 3)}
  let G := {ω | (countedSpecification M id mm qr (· = d) ⟨d, rfl⟩ matrixWorkspace T).Accepts
    bisectionProgram I resources (τ ω) d x (fun _ m => StoresApproxDiagonalization id
      (inputMatrix d x) (2 * δ * R) (δ / 3) (2, 0) (3, 0) m)}
  change P.real Gᶜ ≤ p at failure
  have incl : G ⊆ E := by
    rintro ω ⟨st,hr,_,_,_,_,_,result,stored,h⟩
    have ex := (Reference.execution_iff_exec I resources (τ ω) _ _ _ _ _).mp hr
    have ran := (exec_mem _ I resources _ (τ ω) d _).symm.trans (by rw [ex])
    change bisectionProgram.run I resources (problem (K := ℝ) (· = d) ⟨d, rfl⟩).formats (τ ω) d
      ((problem (K := ℝ) (· = d) ⟨d, rfl⟩).initial d x) = some st.mem at ran
    refine ⟨decodeMatrix id result.1,result.2,?_,decoded ▸ h⟩
    unfold bisectionWithRadius
    dsimp only
    rw [ran]
    exact readBisection_of_stored stored
  have := hTape.isProbabilityMeasure
  have bad := (measureReal_mono (Set.compl_subset_compl.mpr incl)).trans failure
  have union := measureReal_union_le (μ := P) E Eᶜ
  rw [Set.union_compl_self,probReal_univ] at union
  change 1 - p ≤ P.real E
  linarith

/-- For any Hermitian matrix of order at least one, under the precision, kernel and iteration
bounds adapted from [Shah2024, Theorem 4.2] at the internal tolerance, the driver returns a basis
and real eigenvalues with probability at least $1-p$. Their spectral-norm residual is at most
$\delta\|\mathbf{A}\|_2$. The singular values of the basis lie in $[1-\delta/3,1+\delta/3]$. -/
@[deprecated_arg theta p (since := "2026-12-07"),
  deprecated_arg hTheta hp (since := "2026-12-07"),
  deprecated_arg hThetaMax hpMax (since := "2026-12-07")]
theorem relativeBisection_success
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (matrixWork matrixWorkspace : MatrixOp → List ℕ → ℕ) (T : ℕ → ℕ)
    (d : Fin 3 → ℕ) (hLit : IsExactNatLit id M (max (d 0) 4)) (hN : 1 ≤ d 0)
    (hT : Monotone T) (hadd : ∀ i j, T i + T j ≤ T (i + j))
    (hMatrix : ∀ o ds, matrixWork o ds ≤ T (ds.foldr max 0))
    (roundUnif roundGaussian : ℝ → ℝ)
    {u floor bound cN : ℝ} {muM muQ : ℕ → ℝ}
    (hAcc : FloatMachine.IsAccurate (M.toFloatMachine id mm qr (M.uniformSample roundUnif)
      (M.normalSample roundGaussian)) id u floor bound muM muQ cN)
    (hUnif : Measurable roundUnif) (hGaussian : Measurable roundGaussian)
    (hUnifRange : (Set.range roundUnif).Countable)
    (hGaussianRange : (Set.range roundGaussian).Countable)
    (hMuM : Monotone muM) (hMuQ : Monotone muQ)
    (hMuM0 : 0 ≤ muM 0) (hMuQ0 : 0 ≤ muQ 0) (hCN : 0 ≤ cN)
    (round : ℝ → ℝ)
    (hm : StdModel u id M) (hu : 0 ≤ u) (err : ∀ y, |round y - y| ≤ u * |y|)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ) (hA : A.IsHermitian)
    {δ : ℚ} (hδ : 0 < δ) (small : δ ≤ 1)
    (normPrec : (2 * (d 0 : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (input : load round A = A ∨ ((∀ y, round (-y) = -round y) ∧ 2 * d 0 * u ≤ (δ : ℝ) / 2))
    {p β : ℝ} (hp : 0 < p) (hpMax : p ≤ 1)
    (hDepth : bisectionDepth (bisectionTolerance (d 0) δ) ≤ d 1) (hBeta : 0 < β)
    (hBetaMax : β ≤ ((d 1 : ℝ) - 1) ^ 2 * (bisectionTolerance (d 0) δ) * √p /
      (52 * (d 1 : ℝ) ^ 2 * (2 * d 1 - 1) *
        √(d 0 * min (d 0 : ℝ) (d 1 + 1) * min (d 0 : ℝ) (Real.exp 1)) *
        (2 * √2 * √(d 0 : ℝ) + √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p)))))
    {steps : ℝ}
    (hSteps : steps = newtonSchulzSteps (p / (12 * d 0 * d 1 * (d 1 + 1)))
      (β / (16 * d 0)))
    (hSign : 146 * d 0 * d 1 * (d 1 + 1) * (4 * muM (d 0) + 10 + 10 * √(d 0 : ℝ)) * u ≤
      p * β)
    (hStop : 2048 * (d 0 + steps + 1) * (4 * muM (d 0) + 10 + 10 * √(d 0 : ℝ)) * u ≤
      β)
    (hDeflate : 16 * (4 * muQ (d 0) + 4 * √(d 0 : ℝ) * (cN + 1) + 2 * muM (d 0) + 1) * u ≤
      β)
    (hFuel : steps ≤ d 2) (hFloorNonneg : 0 ≤ floor)
    (hFloor : floor * (100 * d 0 * √(d 0 : ℝ)) ≤
      min (√(p / (8 * d 0 * min (d 0 : ℝ) (d 1 + 1))))
        (bisectionTolerance (d 0) δ))
    (hBound : 16 * ((2 : ℝ) + d 0 + 2 * d 1 + 2 * √2 * √(d 0 : ℝ) +
      √(Real.log (96 * d 0 * min (d 0 : ℝ) (d 1 + 1) / p))) ≤ bound)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (hI : ∀ x, (Dense.functionalModel (problem (K := ℝ) (· = d) ⟨d, rfl⟩) M id
      (EntryCodec.pair ℝ) mm qr (Dense.resources matrixWork matrixWorkspace)).contracts d x I)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {law : ℕ → Measure ℝ} {ideal : Ω → Tape ℝ} (hTape : IsTapeLaw law P ideal)
    (hStream : ∀ dist : Computation.Dist, law (distributionStream dist) = dist.law) :
    1 - p ≤ P.real {ω | ∃ Q v, relativeBisection d I
      (Dense.resources matrixWork matrixWorkspace) (roundTape roundUnif roundGaussian (ideal ω))
      round A δ β = some (Q,v) ∧
      IsApproxDiagonalization A Q v ((δ : ℝ) * specNorm A) ((δ : ℝ) / 3)} := by
  let N := d 0
  let ε := bisectionTolerance N δ
  let B := load round A
  let resources := Dense.resources matrixWork matrixWorkspace
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hd1 : (δ : ℝ) ≤ 1 := by exact_mod_cast small
  have ep : 0 < ε := lt_min (by exact_mod_cast tolerance_pos N hδ) (by norm_num)
  have et : ε ≤ (tolerance N δ : ℝ) := min_le_left _ _
  have ed : ε ≤ (δ : ℝ) := et.trans (by exact_mod_cast tolerance_le N hδ.le)
  have scalar := (Dense.laws_functionalModel M id (EntryCodec.pair ℝ) mm qr resources d
    (unitRadiusInput d A ε β) I (hI _)).1
  have hB : B.IsHermitian := input.elim
    (fun fixed => by simpa only [B, fixed] using hA)
    (fun h => load_hermitian hA h.1)
  obtain ⟨α,sc,zero,low,budget⟩ := prepare A round hm scalar hu err hδ small normPrec
    (input.imp_right And.right)
  have := hTape.isProbabilityMeasure
  by_cases z : α = 0
  · apply le_trans (b := P.real Set.univ) ?_ (measureReal_mono fun ω _ => ?_)
    · rw [probReal_univ]; linarith
    · refine ⟨1,0,by simp [relativeBisection,runScaled,sc,z],?_⟩
      have exactZero : IsApproxDiagonalization A 1 0 ((δ : ℝ) * specNorm A) 0 := by
        constructor <;> simp [zero z,specNorm_zero,Matrix.diagonal_zero]
      exact exactZero.mono le_rfl le_rfl (by positivity) (by linarith)
  · have ha := lt_of_le_of_ne ((specNorm_nonneg B).trans low) (Ne.symm z)
    let C := normalized α B
    have good := bisectionWithRadius_success M mm qr matrixWork matrixWorkspace T d hLit hN
      hT hadd hMatrix roundUnif roundGaussian hAcc hUnif hGaussian hUnifRange hGaussianRange
      hMuM hMuQ hMuM0 hMuQ0 hCN C (normalized_hermitian hB α)
      1 (by norm_num) (normalized_le_one ha B low) ep (min_le_right _ _) hp hpMax hDepth hBeta
      hBetaMax hSteps hSign hStop hDeflate hFuel hFloorNonneg (by simpa using hFloor)
      (by simpa using hBound) I (hI _) hTape hStream
    apply good.trans (measureReal_mono ?_)
    rintro ω ⟨Q,v,run,h⟩
    refine ⟨Q,fun i => α * v i,?_,?_⟩
    · unfold relativeBisection
      rw [runScaled_of_ne_zero sc z,run]
      rfl
    · have core : IsApproxDiagonalization A Q (fun i => α * v i)
          ((δ : ℝ) * specNorm A) (ε / 3) := by
        refine ⟨?_,h.smul_one_le,h.le_smul_one⟩
        rw [diagonal_rescale,Matrix.mul_smul,Matrix.smul_mul]
        have hr : specNorm (C - Q * Matrix.diagonal (fun i => (v i : ℂ)) * Qᴴ) ≤ 2 * ε := by
          simpa only [mul_one] using h.specNorm_sub_le
        apply (residual ha hr).trans (le_trans _ budget)
        gcongr
      exact core.mono le_rfl (by positivity) (by linarith) (by linarith)

end NLAlib.SpectralBisection
