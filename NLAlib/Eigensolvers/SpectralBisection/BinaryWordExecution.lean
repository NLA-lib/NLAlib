/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryPrograms
public import NLAlib.Ops.ValueMap

/-!
# Executing binary bisection on decoded stored words

The decoded interpretation uses the actual binary word operations, including their
range failures. It acts on the real values of stored words. When a value identifies
its word, decoding commutes with the entire counted program's memory result. This
covers the supplied matrix kernels as well as their linked scalar implementations.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.run_decode`: automatic scalar-linked execution.
* `NLAlib.SpectralBisection.BinaryPrograms.kernelRun_decode`: execution with supplied kernels.
* `NLAlib.SpectralBisection.BinaryPrograms.square_overflow`: squaring a largest word above one
  is outside the checked range.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K Op Tst : Type}

/-- Interpret a finite-word backend on decoded real values. The same operations determine
rounding, tape consumption and exceptional outcomes. -/
noncomputable def decodedInterp (F : WordFormat K) (I : Interp Op Tst K) : Interp Op Tst ℝ where
  call o d a b τ m := (I.call o d a b (τ.mapWords F.nearest)
    (m.mapWords F.nearest)).map (Mem.mapWords F.decode)
  test q d a m := I.test q d a (m.mapWords F.nearest)
  index q a m := I.index q a (m.mapWords F.nearest)

private theorem nearest_decode (F : WordFormat K) (hi : Function.Injective F.decode) (x : K) :
    F.nearest (F.decode x) = x := by
  apply hi
  have h := F.nearest_le (F.decode x) x
  rwa [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h

private theorem mem_roundtrip (F : WordFormat K) (hi : Function.Injective F.decode) (m : Mem K) :
    (m.mapWords F.decode).mapWords F.nearest = m := by
  cases m with
  | mk s pos =>
    simp [Mem.mapWords, List.map_map, Option.map_map, Function.comp_def, nearest_decode F hi]

private theorem tape_roundtrip (F : WordFormat K) (hi : Function.Injective F.decode) (τ : Tape K) :
    (τ.mapWords F.decode).mapWords F.nearest = τ := by
  funext i s
  exact nearest_decode F hi _

private theorem forward (F : WordFormat K) (I : Interp Op Tst K)
    (hi : Function.Injective F.decode) : I.MapsWords F.decode (decodedInterp F I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o d a b τ m m' h
    simp [decodedInterp, mem_roundtrip F hi, tape_roundtrip F hi, h]
  · intro q d a m v h
    simpa [decodedInterp, mem_roundtrip F hi] using h
  · intro q a m v h
    simpa [decodedInterp, mem_roundtrip F hi] using h

private theorem backward (F : WordFormat K) (I : Interp Op Tst K)
    (hi : Function.Injective F.decode) : (decodedInterp F I).MapsWords F.nearest I := by
  refine ⟨?_, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  intro o d a b τ m m' h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa [mem_roundtrip F hi] using hv

/-- Equality includes failing executions. A format may use this theorem when its finite
numerical values identify its words; arbitrary supplied kernels may inspect their operands. -/
theorem eval_decode (F : WordFormat K) (hi : Function.Injective F.decode)
    (I : Interp Op Tst K) (τ : Tape K) (s : Stmt Op Tst) (ρ : Env) (m : Mem K) :
    (eval I τ s ρ m).map (Mem.mapWords F.decode) =
      eval (decodedInterp F I) (τ.mapWords F.decode) s ρ (m.mapWords F.decode) := by
  cases h : eval I τ s ρ m with
  | some v => exact ((forward F I hi).eval _ _ _ h).symm
  | none =>
    cases hv : eval (decodedInterp F I) (τ.mapWords F.decode) s ρ (m.mapWords F.decode) with
    | none => rfl
    | some v =>
      have hh := (backward F I hi).eval _ _ _ hv
      simp [mem_roundtrip F hi, tape_roundtrip F hi, h] at hh

private theorem counted_decode {r b : ℕ} (F : WordFormat K) (hi : Function.Injective F.decode)
    (p : Program Op Tst r b) (I : Interp Op Tst K) (R : ResourceModel Op Tst)
    (formats : Fin b → StorageFormat) (τ : Tape K) (d : Fin r → ℕ) (m : Mem K) :
    (exec p I R formats τ d m).map (fun st => st.mem.mapWords F.decode) =
      p.run (decodedInterp F I) R formats (τ.mapWords F.decode) d (m.mapWords F.decode) := by
  have hm := congrArg (Option.map (Mem.mapWords F.decode)) (exec_mem p I R formats τ d m)
  rw [Option.map_map] at hm
  rw [show (fun st : St (Op ⊕ Bookkeeping) Tst K => st.mem.mapWords F.decode) =
    Mem.mapWords F.decode ∘ St.mem from rfl, hm]
  simp only [Program.run, Ops.run, Mem.mapWords, List.length_map]
  split_ifs
  · exact eval_decode F hi I τ _ _ m
  · rfl

/-- Decode every initialized word from the actual scalar-linked automatic run. Its
returned memory, including the output basis and eigenvalues, agrees with the decoded program. -/
theorem run_decode [Inhabited K] (F : WordFormat K) (hi : Function.Injective F.decode)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K) :
    let k := SampledBinary.requestExponent F
    (run F A δ p τ).map (fun st => st.mem.mapWords F.decode) =
      automatic.run (decodedInterp F (SampledBinary.interp F)) SampledBinary.resources
        (fun _ => .cell) (τ.mapWords F.decode) ![n, k, k] ((memory A δ p).mapWords F.decode) :=
  counted_decode F hi _ _ _ _ _ _ _

/-- The same transfer holds when multiplication and QR are supplied on stored word pairs. -/
theorem kernelRun_decode [Inhabited K] (F : WordFormat K) (hi : Function.Injective F.decode)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K) :
    let k := SampledBinary.requestExponent F
    (kernelRun F mm qr work space A δ p τ).map (fun st => st.mem.mapWords F.decode) =
      automaticKernels.run (decodedInterp F (kernelInterp F mm qr)) (kernelResources work space)
        (fun _ => .cell) (τ.mapWords F.decode) ![n, k, k] ((memory A δ p).mapWords F.decode) :=
  counted_decode F hi _ _ _ _ _ _ _

/-- A component with maximum format magnitude above one cannot be squared by the checked
multiplier. This is the product used to form the unscaled sum of squares. -/
theorem square_overflow (F : WordFormat K) (x : K) (hx : 1 < F.decode x)
    (hmax : ∀ y, |F.decode y| ≤ F.decode x) :
    ((basic F).fn .mul).fn [] [] [[x], [x]] = none := by
  have h : ¬ ∃ y, |F.decode x * F.decode x| ≤ |F.decode y| := by
    rintro ⟨y, hy⟩
    rw [abs_of_nonneg (mul_self_nonneg _)] at hy
    have hxy := hy.trans (hmax y)
    nlinarith
  change (F.round (F.decode x * F.decode x)).map _ = none
  rw [WordFormat.round, if_neg h]
  rfl

end NLAlib.SpectralBisection.BinaryPrograms
