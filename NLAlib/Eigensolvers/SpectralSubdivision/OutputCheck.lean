/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import NLAlib.Matrix.Norms.Compare
public import NLAlib.Eigensolvers.SpectralSubdivision.OperationCount
public import NLAlib.Eigensolvers.SpectralSubdivision.Problem
public import NLAlib.Ops.BoundedProgram

/-!
# Checking a returned complex Schur subdivision

The independent check reads the original input and the actual output buffers. A word decoder
can reject nonfinite values. For a finite binary format its finite values are exact rationals.
All subsequent products, squared norms and comparisons use rational arithmetic.

## Main results

* `NLAlib.SpectralSubdivision.checkedRun_sound` gives triangularity, both errors and the Ops count.
* `NLAlib.SpectralSubdivision.checkedRunBounded_sound` includes the actual finite launch limits.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- Exact real and imaginary components used to check stored machine outputs. -/
abbrev CheckScalar := QuadraticAlgebra ℚ (-1) 0

/-- Interpret a checker scalar as the complex number with those rational components. -/
noncomputable def checkScalarHom : CheckScalar →+* ℂ :=
  (QuadraticAlgebra.lift ⟨Complex.I, by simp⟩ : CheckScalar →ₐ[ℚ] ℂ).toRingHom

private theorem checkScalarHom_parts (z : CheckScalar) :
    checkScalarHom z = ⟨z.re, z.im⟩ := by
  apply Complex.ext <;> simp [checkScalarHom, QuadraticAlgebra.lift, Algebra.smul_def]

/-- Decode one stored column-major complex matrix. A missing or undecodable word fails
the whole read. The returned matrix retains the exact components. -/
def readCheckMatrix {K : Type} (decode : K → Option ℚ) (n : ℕ) (s : Store K) (slot : ℕ) :
    Option (Matrix (Fin n) (Fin n) CheckScalar) := do
  let words ← s.readBlock slot 0 (2 * (n * n))
  let values ← words.mapM decode
  let entries := (EntryCodec.pair ℚ).matrix n n values
  return fun i j => ⟨(entries i j).1, (entries i j).2⟩

/-- Sum of squared moduli of all exact entries. -/
def squaredNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) CheckScalar) : ℚ :=
  ∑ i, ∑ j, ((X i j).re ^ 2 + (X i j).im ^ 2)

private theorem checkNorm_bound {n : ℕ} (X : Matrix (Fin n) (Fin n) CheckScalar) {δ : ℚ}
    (hδ : 0 ≤ δ) (h : squaredNorm X ≤ δ ^ 2) :
    specNorm (checkScalarHom.mapMatrix X) ≤ (δ : ℝ) := by
  apply (specNorm_le_frobNorm _).trans
  have hsq : frobNorm (checkScalarHom.mapMatrix X) ^ 2 = (squaredNorm X : ℝ) := by
    rw [frobNorm_sq_eq_sum]
    simp [squaredNorm, RingHom.mapMatrix_apply, Matrix.map_apply, checkScalarHom_parts,
      Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hb : (squaredNorm X : ℝ) ≤ (δ : ℝ) ^ 2 := by exact_mod_cast h
  exact le_of_sq_le_sq (hsq.trans_le hb) (by exact_mod_cast hδ)

private theorem map_adjoint {n : ℕ} (X : Matrix (Fin n) (Fin n) CheckScalar) :
    checkScalarHom.mapMatrix Xᴴ = (checkScalarHom.mapMatrix X)ᴴ := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
    checkScalarHom_parts]
  rfl

/-- Exact acceptance test for the original matrix and two factors. The Frobenius bounds
are sufficient for both requested spectral-norm bounds. -/
def checkFactors {n : ℕ} (δ : ℚ) (A Q T : Matrix (Fin n) (Fin n) CheckScalar) : Bool :=
  decide (0 ≤ δ ∧ (∀ i j : Fin n, j < i → (T i j).re = 0 ∧ (T i j).im = 0) ∧
    squaredNorm (A - Q * T * Qᴴ) ≤ δ ^ 2 ∧ squaredNorm (Qᴴ * Q - 1) ≤ δ ^ 2)

/-- On a passing check the decoded triangular factor is exactly triangular, and both complex
spectral-norm errors meet the same requested absolute tolerance. -/
theorem checkFactors_sound {n : ℕ} {δ : ℚ} {A Q T : Matrix (Fin n) (Fin n) CheckScalar}
    (h : checkFactors δ A Q T = true) :
    let a := checkScalarHom.mapMatrix A
    let q := checkScalarHom.mapMatrix Q
    let t := checkScalarHom.mapMatrix T
    t.IsUpperTriangular ∧ specNorm (a - q * t * qᴴ) ≤ (δ : ℝ) ∧
      specNorm (qᴴ * q - 1) ≤ (δ : ℝ) := by
  unfold checkFactors at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hd, ht, hr, hg⟩ := h
  refine ⟨fun {i j} hij => ?_, ?_, ?_⟩
  · obtain ⟨hre, him⟩ := ht i j hij
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, checkScalarHom_parts, hre, him]
    rfl
  · simpa only [map_sub, map_mul, map_adjoint] using checkNorm_bound _ hd hr
  · simpa only [map_sub, map_mul, map_adjoint, map_one] using checkNorm_bound _ hd hg

/-- Check the original input in slot zero against the two stored output factors in slots
two and three. Read the completion flag from slot four before checking any factors. -/
def checkOutput {K : Type} (decode : K → Option ℚ) (n : ℕ) (δ : ℚ) (initial final : Mem K) :
    Bool := (do
  let flag ← final.store.get 4 0 >>= decode
  guard (flag == 0)
  let A ← readCheckMatrix decode n initial.store 0
  let Q ← readCheckMatrix decode n final.store 2
  let T ← readCheckMatrix decode n final.store 3
  return checkFactors δ A Q T).getD false

/-- Acceptance certifies the decoded factors against the original matrix for any producer of
the five stored buffers. The computation of the factors and the checker have separate costs. -/
theorem checkOutput_sound {K : Type} {decode : K → Option ℚ} {n : ℕ} {δ : ℚ}
    {initial final : Mem K} (hc : checkOutput decode n δ initial final = true) :
    ∃ A Q T,
      (final.store.get 4 0 >>= decode) = some 0 ∧
      readCheckMatrix decode n initial.store 0 = some A ∧
      readCheckMatrix decode n final.store 2 = some Q ∧
      readCheckMatrix decode n final.store 3 = some T ∧
      (checkScalarHom.mapMatrix T).IsUpperTriangular ∧
      specNorm (checkScalarHom.mapMatrix A - checkScalarHom.mapMatrix Q *
        checkScalarHom.mapMatrix T * (checkScalarHom.mapMatrix Q)ᴴ) ≤ (δ : ℝ) ∧
      specNorm ((checkScalarHom.mapMatrix Q)ᴴ * checkScalarHom.mapMatrix Q - 1) ≤ (δ : ℝ) := by
  unfold checkOutput at hc
  cases hf : final.store.get 4 0 >>= decode with
  | none => simp [hf] at hc
  | some f =>
    by_cases hz : f = 0
    · subst f
      cases ha : readCheckMatrix decode n initial.store 0 with
      | none => simp [hf, ha] at hc
      | some A =>
        cases hq : readCheckMatrix decode n final.store 2 with
        | none => simp [hf, ha, hq] at hc
        | some Q =>
          cases ht : readCheckMatrix decode n final.store 3 with
          | none => simp [hf, ha, hq, ht] at hc
          | some T =>
            exact ⟨A, Q, T, rfl, rfl, rfl, rfl,
              checkFactors_sound (by simpa [hf, ha, hq, ht] using hc)⟩
    · simp [hf, hz] at hc

/-- Run the native solver on the five buffers of its problem. Return final memory only
if the exact rational check accepts the stored factors at the requested tolerance. -/
def checkedRun {K : Type} [Inhabited K] (decode : K → Option ℚ) (δ : ℚ)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) K) (R : ResourceModel DenseOp (CmpTst ⊕ IdxTst))
    (τ : Tape K) (d : Fin 3 → ℕ) (x : (problem (K := K)).Input d) : Option (Mem K) :=
  let m := (problem (K := K)).initial d x
  (schurProgram.run I R (problem (K := K)).formats τ d m).filter (checkOutput decode (d 0) δ m)

/-- **Checked Schur factors on one subdivision run.** Read the original input and the
two output matrices of $\mathsf{checkedRun}(\mathbf{A},L,c,\delta)$ using an exact rational
decoder for the stored words. Every returned result has zero decoded status, an upper
triangular $\mathbf{T}$, and
$$\|\mathbf{A}-\mathbf{Q}\mathbf{T}\mathbf{Q}^{\mathsf H}\|_2\le\delta,
\qquad \|\mathbf{Q}^{\mathsf H}\mathbf{Q}-\mathbf{I}\|_2\le\delta.$$
The same counted subdivision execution satisfies the native instruction budget. The rational
checks of the two Frobenius norms are performed by the caller outside that budget.
No printed source.
Result: spectral-subdivision-checked-output -/
theorem checkedRun_sound {K : Type} [Inhabited K] (decode : K → Option ℚ) {δ : ℚ}
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) K} {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)}
    {τ : Tape K} {d : Fin 3 → ℕ} {x : (problem (K := K)).Input d} {m' : Mem K}
    (h : checkedRun decode δ I R τ d x = some m') :
    ∃ st A Q T, exec schurProgram I R (problem (K := K)).formats τ d
        ((problem (K := K)).initial d x) = some st ∧
      st.mem = m' ∧
      (Dense.resources (fun _ _ => 1) (fun _ _ => 0)).work st.cost ≤ operationCount d ∧
      (m'.store.get 4 0 >>= decode) = some 0 ∧
      readCheckMatrix decode (d 0) ((problem (K := K)).initial d x).store 0 = some A ∧
      readCheckMatrix decode (d 0) m'.store 2 = some Q ∧
      readCheckMatrix decode (d 0) m'.store 3 = some T ∧
      (checkScalarHom.mapMatrix T).IsUpperTriangular ∧
      specNorm (checkScalarHom.mapMatrix A - checkScalarHom.mapMatrix Q *
        checkScalarHom.mapMatrix T * (checkScalarHom.mapMatrix Q)ᴴ) ≤ (δ : ℝ) ∧
      specNorm ((checkScalarHom.mapMatrix Q)ᴴ * checkScalarHom.mapMatrix Q - 1) ≤ (δ : ℝ) := by
  obtain ⟨hr, hc⟩ := Option.filter_eq_some_iff.mp h
  rw [Program.run, ← exec_mem] at hr
  obtain ⟨st, he, hm⟩ := Option.map_eq_some_iff.mp hr
  refine ⟨st, ?_⟩
  obtain ⟨A, Q, T, valid⟩ := checkOutput_sound hc
  exact ⟨A, Q, T, he, hm, schurProgram_instructionCount_le R he, valid⟩

/-- Every returned bounded execution of native subdivision fits its resident-plus-scratch
memory and instruction budgets, including a run that takes the fallback. Unit work is
bounded by the program's static instruction count. No printed source. -/
theorem schurProgram_resources_of_execBounded {K : Type} [Inhabited K]
    {F : KernelMachine DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {L : KernelLimits}
    {τ : Tape K} {d : Fin 3 → ℕ} {x : (problem (K := K)).Input d} {out}
    (hr : schurProgram.execBounded F R (problem (K := K)).formats L τ d
      ((problem (K := K)).initial d x) = .ok out) :
    (problem (K := K)).initialBytes d x + out.peak ≤ L.payloadBytes ∧
      out.log.length ≤ L.instructions ∧
      (Dense.resources (fun _ _ => 1) (fun _ _ => 0)).work out.toSt.cost ≤ operationCount d := by
  obtain ⟨he, hm, hi⟩ := Program.execution_of_execBounded hr
  refine ⟨?_, hi, schurProgram_instructionCount_le R ((Reference.execution_iff_exec ..).mp he)⟩
  simpa [Program.residentBytes, Problem.initialBytes, Problem.initial, Store.len] using hm

/-- **Checked Schur factors within finite launch limits.** If the bounded Schur program returns
and the rational checker accepts its output, the
stored Schur form is upper triangular and both reconstruction and orthogonality meet the tolerance.
On this run the initial payload plus peak scratch and the log length fit the machine limits,
and the unit-cost source work fits the program's instruction bound. The independent rational
checker runs outside these budgets. No printed source.
Result: spectral-subdivision-checked-output -/
theorem checkedRunBounded_sound {K : Type} [Inhabited K] (decode : K → Option ℚ) {δ : ℚ}
    {F : KernelMachine DenseOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel DenseOp (CmpTst ⊕ IdxTst)} {L : KernelLimits}
    {τ : Tape K} {d : Fin 3 → ℕ} {x : (problem (K := K)).Input d} {out}
    (hr : schurProgram.execBounded F R (problem (K := K)).formats L τ d
      ((problem (K := K)).initial d x) = .ok out)
    (hc : checkOutput decode (d 0) δ ((problem (K := K)).initial d x) out.mem = true) :
    (problem (K := K)).initialBytes d x + out.peak ≤ L.payloadBytes ∧
      out.log.length ≤ L.instructions ∧
      (Dense.resources (fun _ _ => 1) (fun _ _ => 0)).work out.toSt.cost ≤ operationCount d ∧
      ∃ A Q T,
      (out.mem.store.get 4 0 >>= decode) = some 0 ∧
      readCheckMatrix decode (d 0) ((problem (K := K)).initial d x).store 0 = some A ∧
      readCheckMatrix decode (d 0) out.mem.store 2 = some Q ∧
      readCheckMatrix decode (d 0) out.mem.store 3 = some T ∧
      (checkScalarHom.mapMatrix T).IsUpperTriangular ∧
      specNorm (checkScalarHom.mapMatrix A - checkScalarHom.mapMatrix Q *
        checkScalarHom.mapMatrix T * (checkScalarHom.mapMatrix Q)ᴴ) ≤ (δ : ℝ) ∧
      specNorm ((checkScalarHom.mapMatrix Q)ᴴ * checkScalarHom.mapMatrix Q - 1) ≤ (δ : ℝ) := by
  obtain ⟨hm, hi, hw⟩ := schurProgram_resources_of_execBounded hr
  exact ⟨hm, hi, hw, checkOutput_sound hc⟩

end NLAlib.SpectralSubdivision
