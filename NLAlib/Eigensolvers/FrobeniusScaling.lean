/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.Schur.NormEstimate
public import NLAlib.Ops.Catalog.Dense
public import NLAlib.Matrix.FinitePrecision.BinaryFloatMachine
public import NLAlib.ForMathlib.Algebra.Order.Round

/-!
# Binary scaling from the computed Frobenius norm

The deterministic preprocessing pass runs the scalar Frobenius norm tree on the stored
matrix. A binary exponent read from its result supplies the units for both the input
and output. Shifting this exponent preserves the mantissa in the unbounded-exponent model.

## Main results

* `NLAlib.FrobeniusScaling.exists_scale` bounds the computed scale on any input.
-/

@[expose] public section

namespace NLAlib.FrobeniusScaling

open Ops
open scoped Matrix

/-- Round the real and imaginary parts when loading the original input. -/
def load {N : ℕ} (round : ℝ → ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :=
  A.map fun z => (⟨round z.re, round z.im⟩ : ℂ)

/-- The input and single output word of the Frobenius pass. -/
def normMemory {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Mem ℝ :=
  ⟨[(matrixWords A).map some, [none]], 0⟩

/-- The scale obtained from the rounded Frobenius norm word. A positive norm is rounded
up to the next strictly larger power of two with an extra factor of two. -/
noncomputable def normScale (x : ℝ) : ℝ :=
  if x = 0 then 0 else (2 : ℝ) ^ (Int.log 2 x + 2)

/-- Evaluate the rounded norm, then read the binary exponent of the returned word.
Zero denotes the zero-matrix branch. -/
noncomputable def scale {N : ℕ} (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) : Option ℝ := do
  let out ← eval I (fun _ _ => 0) Schur.frobNormStage (Env.frame [N] [(0,0),(1,0)]) (normMemory A)
  let x ← out.store.get 1 0
  return normScale x

/-- Every nonzero scale returned by the norm pass is an exact binary power. -/
theorem exists_exponent_of_scale {N : ℕ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {α : ℝ} (run : scale I A = some α) (nonzero : α ≠ 0) :
    ∃ k : ℤ, α = 2 ^ k := by
  unfold scale at run
  obtain ⟨out,_,read⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp read
  change some (if x = 0 then 0 else (2 : ℝ) ^ (Int.log 2 x + 2)) = some α at hx
  by_cases h : x = 0
  · exact (nonzero (by simpa [h] using (Option.some.inj hx).symm)).elim
  · exact ⟨_,by simpa [h] using (Option.some.inj hx).symm⟩

/-- A binary shift of a stored word is an exponent addition. -/
theorem shift_mem_floatGrid {t : ℕ} {v : ℝ} (h : v ∈ Real.floatGrid t) (k : ℤ) :
    (2 : ℝ) ^ k * v ∈ Real.floatGrid t := by
  obtain ⟨m,e,hm,rfl⟩ := h
  exact ⟨m,k+e,hm,by rw [zpow_add₀ two_ne_zero]; ring⟩

private theorem normMemory_holds {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    HoldsMatrix (0,0) A (normMemory A).store := by
  apply Store.readBlock_eq_some_iff.mpr
  refine ⟨length_matrixWords A, fun j _ => ?_⟩
  simp only [normMemory, Store.get, List.getElem?_cons_zero, Option.bind_some,
    Nat.zero_add,List.getElem?_map]
  cases (matrixWords A)[j]? <;> rfl

/-- If the stored norm is within a factor of two of the Frobenius norm, its chosen
binary scale vanishes exactly for the zero matrix and bounds the spectral norm. -/
theorem normScale_bounds {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {x : ℝ}
    (low : 1 / 2 * frobNorm A ≤ x) (high : x ≤ 2 * frobNorm A) :
    (normScale x = 0 ↔ A = 0) ∧ specNorm A ≤ normScale x ∧
      normScale x ≤ 8 * frobNorm A := by
  by_cases hx : x = 0
  · have hz : specNorm A = 0 := le_antisymm ((specNorm_le_frobNorm A).trans (by linarith))
      (specNorm_nonneg A)
    have az := specNorm_eq_zero_iff.mp hz
    exact ⟨by simp [normScale, hx, az], by simpa [normScale, hx] using hz.le,
      by rw [normScale, if_pos hx]; exact mul_nonneg (by norm_num) (frobNorm_nonneg A)⟩
  · have pos : 0 < x := lt_of_le_of_ne (by nlinarith [frobNorm_nonneg A]) (Ne.symm hx)
    have lo : (2 : ℝ) ^ Int.log 2 x ≤ x := by exact_mod_cast Int.zpow_log_le_self one_lt_two pos
    have hi : x < (2 : ℝ) ^ (Int.log 2 x + 1) := by
      exact_mod_cast Int.lt_zpow_succ_log_self one_lt_two x
    rw [zpow_add_one₀ two_ne_zero] at hi
    have az : A ≠ 0 := by intro eq; simp [eq,frobNorm_zero] at high; linarith
    refine ⟨?_,?_,?_⟩ <;> rw [normScale, if_neg hx, zpow_add₀ two_ne_zero]
    · exact iff_of_false (ne_of_gt (by positivity)) az
    · nlinarith [specNorm_le_frobNorm A]
    · nlinarith

/-- A successful norm pass on the stored matrix yields zero exactly for zero input.
Its positive binary scale bounds the spectral norm and is at most eight Frobenius norms. -/
theorem exists_scale {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {M : Machine ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} {u : ℝ}
    (hm : StdModel u id M) (scalar : IsScalar M I) (prec : (2 * (N : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    ∃ α, scale I A = some α ∧ (α = 0 ↔ A = 0) ∧
      specNorm A ≤ α ∧ α ≤ 8 * frobNorm A := by
  have estimate := Schur.frobNormStage_frobNormEstimateContract_half (nmax := N) scalar hm prec
    (tape := fun _ _ => 0) A le_rfl (normMemory_holds A)
    (show (normMemory A).Live [(0,0),(1,0)] by simp [Mem.Live,normMemory]) (by rfl)
    (by change (0 : ℕ) ≠ 1; norm_num)
  obtain ⟨out,run,_,x,read,low,high⟩ := wp_total_iff.mp estimate
  change out.store.get 1 0 = some x at read
  have sc : scale I A = some (normScale x) := by
    unfold scale
    rw [run]
    change (out.store.get 1 0).bind _ = _
    rw [read]
    rfl
  exact ⟨normScale x, sc, normScale_bounds low high⟩

/-- Working in units of a positive power of two divides the matrix by that scale. -/
noncomputable def normalized {N : ℕ} (α : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :=
  ((α : ℂ)⁻¹) • A

theorem scaled_normalized {N : ℕ} {α : ℝ} (ha : 0 < α) (A : Matrix (Fin N) (Fin N) ℂ) :
    (α : ℂ) • normalized α A = A := by
  simp [normalized,smul_smul,ne_of_gt ha]

theorem normalized_le_one {N : ℕ} {α : ℝ} (ha : 0 < α) (A : Matrix (Fin N) (Fin N) ℂ)
    (bound : specNorm A ≤ α) : specNorm (normalized α A) ≤ 1 := by
  rw [normalized,specNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
    inv_mul_eq_div]
  exact (div_le_one ha).mpr bound

/-- The internal tolerance uses an integer upper bound on the square root of the order. -/
def tolerance (N : ℕ) (δ : ℚ) : ℚ := δ / (64 * (N.sqrt + 1 : ℚ))

theorem tolerance_pos {δ : ℚ} (N : ℕ) (hδ : 0 < δ) : 0 < tolerance N δ := by
  unfold tolerance
  positivity

theorem tolerance_le {δ : ℚ} (N : ℕ) (hδ : 0 ≤ δ) : tolerance N δ ≤ δ := by
  apply div_le_self hδ
  have : 0 ≤ (N.sqrt : ℚ) := by positivity
  linarith

/-- Load, compute the scale, run a normalized solver, and return its factors in original units. -/
noncomputable def runScaled {N : ℕ} {Y : Type} (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (round : ℝ → ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (zero : Y)
    (run : Matrix (Fin N) (Fin N) ℂ → Option Y) (rescale : ℝ → Y → Y) : Option Y := do
  let B := load round A
  let α ← scale I B
  if α = 0 then return zero
  return rescale α (← run (normalized α B))

/-- On a nonzero computed scale, the driver returns the rescaled result of the normalized run. -/
theorem runScaled_of_ne_zero {N : ℕ} {Y : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    {round : ℝ → ℝ} {A : Matrix (Fin N) (Fin N) ℂ} {α : ℝ}
    (sc : scale I (load round A) = some α) (pos : α ≠ 0)
    (zero : Y) (run : Matrix (Fin N) (Fin N) ℂ → Option Y) (rescale : ℝ → Y → Y) :
    runScaled I round A zero run rescale =
      (run (normalized α (load round A))).bind (fun out => some (rescale α out)) := by
  simp [runScaled,sc,pos]

/-- The zero input returns the specified exact factors on every tape. -/
theorem runScaled_zero {N : ℕ} {Y : Type} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ}
    (round : ℝ → ℝ) (zero : Y) (run : Matrix (Fin N) (Fin N) ℂ → Option Y)
    (rescale : ℝ → Y → Y) {M : Machine ℝ} {u : ℝ} (hm : StdModel u id M)
    (scalar : IsScalar M I) (r0 : round 0 = 0) (prec : (2 * (N : ℝ) ^ 2 + 2) * u ≤ 1 / 2) :
    runScaled I round 0 zero run rescale = some zero := by
  have input : load round (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
    ext i j : 1
    simp [load,r0,Complex.ext_iff]
  obtain ⟨α,sc,iff,_,_⟩ := exists_scale (0 : Matrix (Fin N) (Fin N) ℂ) hm scalar prec
  simp [runScaled,input,sc,iff.mpr rfl]

theorem load_error {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (round : ℝ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (err : ∀ y, |round y - y| ≤ u * |y|) :
    specNorm (A - load round A) ≤ 2 * N * u * specNorm A := by
  have h := specNorm_sub_map_le hu (τ := 0) le_rfl (R := round)
    (fun x => by rw [max_eq_left (abs_nonneg x),abs_sub_comm]; exact err x) le_rfl le_rfl A
  simpa only [max_eq_left (specNorm_nonneg A),load] using h

/-- The loading and normalized solve fit the requested residual budget for any scale
satisfying the Frobenius scale bounds. -/
theorem prepare_of_scale_bounds {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (round : ℝ → ℝ)
    {u α : ℝ} {δ : ℚ} (hu : 0 ≤ u)
    (err : ∀ y, |round y - y| ≤ u * |y|) (hδ : 0 < δ) (small : δ ≤ 1)
    (input : 2 * N * u ≤ (δ : ℝ) / 2)
    (zero : α = 0 ↔ load round A = 0) (high : α ≤ 8 * frobNorm (load round A)) :
    let B := load round A
    (α = 0 → A = 0) ∧
      specNorm (A-B) + α * (2 * (tolerance N δ : ℝ)) ≤ (δ : ℝ) * specNorm A := by
  intro B
  have dist := (load_error A round hu err).trans
    (mul_le_mul_of_nonneg_right input (specNorm_nonneg A))
  change specNorm (A-B) ≤ (δ:ℝ)/2 * specNorm A at dist
  have hd : (δ : ℝ) ≤ 1 := by exact_mod_cast small
  have hB : specNorm B ≤ 2 * specNorm A := by
    have := specNorm_sub_le A (A-B)
    rw [sub_sub_cancel] at this
    nlinarith [specNorm_nonneg A,mul_le_mul_of_nonneg_right hd (specNorm_nonneg A)]
  have square := frobNorm_le_sqrt_card_mul_specNorm B
  simp only [Fintype.card_fin] at square
  let k : ℝ := N.sqrt + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have sqrt_le : √(N:ℝ) ≤ k := Real.real_sqrt_le_nat_sqrt_succ
  have cap : α ≤ 16 * k * specNorm A := calc
    α ≤ 8 * (√(N:ℝ) * specNorm B) := high.trans (by gcongr)
    _ ≤ 8 * (k * (2 * specNorm A)) := by gcongr
    _ = _ := by ring
  have t : (tolerance N δ : ℝ) = (δ : ℝ) / (64 * k) := by
    simp [tolerance,k]
  refine ⟨fun z => ?_, ?_⟩
  · have bz : B = 0 := zero.mp z
    rw [bz,sub_zero] at dist
    apply specNorm_eq_zero_iff.mp
    nlinarith [specNorm_nonneg A,mul_le_mul_of_nonneg_right hd (specNorm_nonneg A)]
  · have dpos : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ.le
    rw [t]
    have h := mul_le_mul_of_nonneg_right cap (show 0 ≤ 2*((δ:ℝ)/(64*k)) by positivity)
    have e : 16*k*specNorm A * (2*((δ:ℝ)/(64*k))) = (δ:ℝ)/2 * specNorm A := by
      field_simp; ring
    rw [e] at h
    linarith

/-- Parameters for a relative residual on the original matrix. The norm run uses the
rounded input, including when the original matrix is zero. -/
theorem prepare {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (round : ℝ → ℝ)
    {M : Machine ℝ} {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} {u : ℝ} {δ : ℚ}
    (hm : StdModel u id M) (scalar : IsScalar M I) (hu : 0 ≤ u)
    (err : ∀ y, |round y - y| ≤ u * |y|) (hδ : 0 < δ) (small : δ ≤ 1)
    (prec : (2 * (N : ℝ) ^ 2 + 2) * u ≤ 1 / 2)
    (input : load round A = A ∨ 2 * N * u ≤ (δ : ℝ) / 2) :
    let B := load round A
    ∃ α, scale I B = some α ∧ (α = 0 → A = 0) ∧ specNorm B ≤ α ∧
      specNorm (A-B) + α * (2 * (tolerance N δ : ℝ)) ≤ (δ : ℝ) * specNorm A := by
  intro B
  obtain ⟨α,run,zero,low,high⟩ := exists_scale B hm scalar prec
  rcases input with fixed | input
  · have hid : load id A = A := by ext i j; rfl
    have zero' : α = 0 ↔ load id A = 0 := by simpa only [hid, B, fixed] using zero
    have high' : α ≤ 8 * frobNorm (load id A) := by simpa only [hid, B, fixed] using high
    obtain ⟨zeroA, budget⟩ := prepare_of_scale_bounds A id (u := 0) le_rfl
      (fun x => by simp) hδ small (by rw [mul_zero]; positivity) zero' high'
    exact ⟨α, run, zeroA, low, by simpa only [hid, B, fixed] using budget⟩
  · obtain ⟨zeroA, budget⟩ := prepare_of_scale_bounds A round hu err hδ small input zero high
    exact ⟨α, run, zeroA, low, budget⟩

/-- Express a normalized reconstruction in physical units and include the original loading error. -/
theorem residual {N : ℕ} {A B X : Matrix (Fin N) (Fin N) ℂ} {α η : ℝ} (ha : 0 < α)
    (good : specNorm (normalized α B - X) ≤ η) :
    specNorm (A - (α : ℂ) • X) ≤ specNorm (A - B) + α * η := by
  have eq : A - (α : ℂ) • X = (A-B) + (α : ℂ) • (normalized α B-X) := by
    rw [smul_sub,scaled_normalized ha]; abel
  rw [eq]
  apply (specNorm_add_le _ _).trans
  rw [specNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  gcongr

end NLAlib.FrobeniusScaling
