/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticTransfer
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticTransforms
public import NLAlib.Ops.Logic.ViewBlock

/-!
# Execution of the relative normalization pass

The component loop reads a resident matrix and a separate scalar scale. Its only writes are
the packed output components, and its execution preserves the position of the sample tape.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.normalize_writes`
  specifies the packed complex matrix stored by normalization.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- Reads and writes of the sign-symmetric division loop on packed real components. -/
theorem normalize_words_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) {τ : Tape ℝ} {m : Mem ℝ}
    {n : ℕ} {x k y : ℕ × ℕ} {v : ℕ → ℝ} {s : ℝ}
    (hx : m.store.HoldsVec x.1 x.2 n v) (hk : m.store.get k.1 k.2 = some s)
    (hy : y.2 + n ≤ m.store.len y.1) (hxy : x.1 ≠ y.1) (hky : k.1 ≠ y.1) :
    Writes .total I τ normalize (Env.frame [n] [x, k, y])
      (Store.inBlock y.1 y.2 n)
      (fun μ => μ.store.HoldsVec y.1 y.2 n (fun i => normalizedWord M s (v i)) ∧ μ.pos = m.pos)
      m := by
  unfold normalize
  apply writes_fill rfl _ (fun _ => m.pos) rfl
  intro i hi μ hf _ hpos
  let ρ := (Env.frame [n] [x, k, y]).pushIdx i
  have hx' : μ.store.get x.1 (x.2 + i) = some (v i) := by
    rw [hf.get_eq (fun h => hxy h.1)]
    exact hx i hi
  have hk' : μ.store.get k.1 k.2 = some s := by
    rw [hf.get_eq (fun h => hky h.1)]
    exact hk
  have hy' : y.2 + i < μ.store.len y.1 := by rw [hf.len_eq]; omega
  have hp := hC.test_isPos (d := []) (x := (x.1, x.2 + i)) hx'
  apply writes_ite (ρ := ρ) rfl rfl hp
  by_cases pos : 0 < v i
  · simp only [id_eq, pos, decide_true, ite_true, normalizedWord]
    refine wp_call_bin (hS .div) rfl rfl rfl trivial hx' hk' rfl hy' ?_
    exact ⟨(Store.EqOff.refl _ _).upd ⟨rfl, le_rfl, by omega⟩ _, Store.get_upd_self hy' _, hpos⟩
  · simp only [id_eq, pos, decide_false, Bool.false_eq_true, ↓reduceIte, normalizedWord]
    refine (writes_call_un (ρ := ρ) (τ := τ) (md := .total) (hS .neg) rfl rfl trivial hx'
      rfl hy').seq_le le_rfl fun μ₁ hf₁ ⟨p₁, v₁⟩ => ?_
    have hk₁ : μ₁.store.get k.1 k.2 = some s := by
      rw [hf₁.get_eq (fun h => hky h.1)]
      exact hk'
    have hy₁ : y.2 + i < μ₁.store.len y.1 := by rwa [hf₁.len_eq]
    refine (writes_call_bin (ρ := ρ) (τ := τ) (md := .total) (hS .div) rfl rfl trivial
      v₁ hk₁ rfl ?_).seq_le le_rfl fun μ₂ hf₂ ⟨p₂, v₂⟩ => ?_
    · intro _
      simpa [Mem.Live, Store.lt_length_of_get v₁, Store.lt_length_of_get hk₁] using hy₁
    · refine (writes_call_un (ρ := ρ) (τ := τ) (md := .total) (hS .neg) rfl rfl trivial v₂
        rfl (by rwa [hf₂.len_eq])).mono le_rfl ?_
      exact fun _ _ ⟨p₃, v₃⟩ => ⟨v₃, p₃.trans (p₂.trans (p₁.trans hpos))⟩

/-- The output consists of the packed complex components of `normalizedMatrix`. -/
theorem normalize_writes {M : Machine ℝ} {I : Interp DenseOp ScalarIndex.Queries ℝ}
    (hS : IsScalar M I) (hC : IsCmp id I) {τ : Tape ℝ} {m : Mem ℝ}
    {n : ℕ} {x k y : ℕ × ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {s : ℝ}
    (hx : HoldsMatrix x A m.store) (hk : m.store.get k.1 k.2 = some s)
    (hy : y.2 + 2 * (n * n) ≤ m.store.len y.1) (hxy : x.1 ≠ y.1) (hky : k.1 ≠ y.1) :
    Writes .total I τ normalize (Env.frame [2 * (n * n)] [x, k, y])
      (Store.inBlock y.1 y.2 (2 * (n * n)))
      (fun μ => HoldsMatrix y (normalizedMatrix M s A) μ.store ∧ μ.pos = m.pos) m := by
  refine (normalize_words_writes hS hC (Store.holdsVec_of_readBlock hx) hk hy hxy hky).mono
    le_rfl fun μ _ ⟨out, pos⟩ => ⟨?_, pos⟩
  change μ.store.readBlock y.1 y.2 (2 * (n * n)) = some (matrixWords (FrobeniusScaling.load _ A))
  rw [matrixWords_load, Store.holdsVec_iff_readBlock.mp out]
  have hin := Store.holdsVec_iff_readBlock.mp (Store.holdsVec_of_readBlock hx)
  change m.store.readBlock x.1 x.2 (2 * (n * n)) = _ at hx
  rw [hx] at hin
  have packed := Option.some.inj hin
  conv_rhs => rw [packed, List.map_map]
  rfl

end NLAlib.SpectralBisection.RelativeAutomatic
