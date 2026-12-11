/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Basic.Selection

/-!
# Leading coordinate inclusions

This file supplies the rectangular inclusion of the first `k` coordinates into `Fin n`.
It also identifies the associated compression with a leading principal submatrix.

## Main results

* `finInclusion`
* `finCompression`
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

open NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {k n : ℕ}

/-- The inclusion of the first `k` coordinate directions into `Fin n`. -/
def finInclusion (h : k ≤ n) : Matrix (Fin n) (Fin k) 𝕜 :=
  selectionMatrix (Fin.castLE h)

/-- The compression to the first `k` coordinates. -/
def finCompression (h : k ≤ n) (A : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin k) (Fin k) 𝕜 :=
  (finInclusion h)ᴴ * A * finInclusion h

@[simp]
theorem finInclusion_apply (h : k ≤ n) (i : Fin n) (j : Fin k) :
    finInclusion (𝕜 := 𝕜) h i j = if i = Fin.castLE h j then 1 else 0 := by
  rfl

/-- The first coordinate directions are orthonormal columns. -/
theorem hasOrthonormalCols_finInclusion (h : k ≤ n) :
    HasOrthonormalCols (finInclusion (𝕜 := 𝕜) h) := by
  exact hasOrthonormalCols_selectionMatrix (Fin.castLE_injective h)

@[simp]
theorem finInclusion_mulVec_apply_castLE (h : k ≤ n) (v : Fin k → 𝕜) (i : Fin k) :
    (finInclusion h *ᵥ v) (Fin.castLE h i) = v i := by
  simp [Matrix.mulVec, dotProduct, Fin.castLE_inj]

@[simp]
theorem finInclusion_mulVec_apply_of_le (h : k ≤ n) (v : Fin k → 𝕜) (i : Fin n)
    (hi : k ≤ i.val) : (finInclusion h *ᵥ v) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, finInclusion_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hij : i ≠ Fin.castLE h j := by
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castLE] at this
    omega
  simp [hij]

@[simp]
theorem conjTranspose_finInclusion_mulVec_apply (h : k ≤ n) (v : Fin n → 𝕜) (j : Fin k) :
    ((finInclusion (𝕜 := 𝕜) h)ᴴ *ᵥ v) j = v (Fin.castLE h j) := by
  simp [finInclusion, Function.comp_apply]

/-- Compressing a matrix is taking its leading principal submatrix. -/
@[simp]
theorem finCompression_eq_submatrix (h : k ≤ n) (A : Matrix (Fin n) (Fin n) 𝕜) :
    finCompression h A = A.submatrix (Fin.castLE h) (Fin.castLE h) := by
  exact conjTranspose_selectionMatrix_mul_mul_selectionMatrix
    (𝕜 := 𝕜) (Fin.castLE h) A

/-- Multiplication by the coordinate inclusion preserves the Euclidean norm. -/
theorem norm_finInclusion_mulVec (h : k ≤ n) (v : Fin k → 𝕜) :
    ‖WithLp.toLp 2 (finInclusion (𝕜 := 𝕜) h *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
  (hasOrthonormalCols_finInclusion (𝕜 := 𝕜) h).norm_toLp_mulVec v

/-- Restricting to the first coordinates does not increase the Euclidean norm. -/
theorem norm_conjTranspose_finInclusion_mulVec_le (h : k ≤ n) (v : Fin n → 𝕜) :
    ‖WithLp.toLp 2 ((finInclusion (𝕜 := 𝕜) h)ᴴ *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ :=
  (hasOrthonormalCols_finInclusion (𝕜 := 𝕜) h).norm_toLp_conjTranspose_mulVec_le v

/-- A vector is supported on the first `k` coordinates. -/
def IsSupportedOnFirst (k : ℕ) {n : ℕ} (v : Fin n → 𝕜) : Prop :=
  ∀ i : Fin n, k ≤ i.val → v i = 0

/-- The leading `k`-coordinate subspace is invariant under `A`: its lower-left block,
with rows outside and columns inside the first `k` coordinates, vanishes. -/
def IsFirstBlockInvariant (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → j.val < k → A i j = 0

/-- Projection after action on an embedded vector computes the compressed action. -/
theorem conjTranspose_finInclusion_mulVec_mulVec (h : k ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) (v : Fin k → 𝕜) :
    (finInclusion h)ᴴ *ᵥ (A *ᵥ (finInclusion h *ᵥ v)) = finCompression h A *ᵥ v := by
  simp only [Matrix.mulVec_mulVec, finCompression, Matrix.mul_assoc]

/-- Projection followed by inclusion is the identity on supported vectors. -/
theorem finInclusion_mulVec_conjTranspose_mulVec_of_supported (h : k ≤ n) {v : Fin n → 𝕜}
    (hv : IsSupportedOnFirst k v) :
    finInclusion h *ᵥ ((finInclusion h)ᴴ *ᵥ v) = v := by
  ext i
  by_cases hi : i.val < k
  · let j : Fin k := ⟨i.val, hi⟩
    have hij : Fin.castLE h j = i := Fin.ext rfl
    rw [← hij, finInclusion_mulVec_apply_castLE, conjTranspose_finInclusion_mulVec_apply]
  · have hik : k ≤ i.val := Nat.le_of_not_gt hi
    rw [finInclusion_mulVec_apply_of_le h _ i hik, hv i hik]

@[simp]
theorem finInclusion_col (h : k ≤ n) (j : Fin k) :
    (finInclusion (𝕜 := 𝕜) h).col j = Pi.single (Fin.castLE h j) 1 := by
  ext i
  simp [Matrix.col_apply, Pi.single_apply]

/-- A standard coordinate vector embeds as the corresponding standard coordinate vector. -/
@[simp]
theorem finInclusion_mulVec_single (h : k ≤ n) (j : Fin k) (a : 𝕜) :
    finInclusion h *ᵥ Pi.single j a = Pi.single (Fin.castLE h j) a := by
  rw [Matrix.mulVec_single]
  ext i
  simp [Pi.single_apply]

/-- Block invariance is preserved by sums. -/
theorem IsFirstBlockInvariant.add {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsFirstBlockInvariant k A) (hB : IsFirstBlockInvariant k B) :
    IsFirstBlockInvariant k (A + B) := by
  intro i j hi hj
  simp [Matrix.add_apply, hA i j hi hj, hB i j hi hj]

/-- Block invariance is preserved by scalar multiples. -/
theorem IsFirstBlockInvariant.smul {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsFirstBlockInvariant k A) (c : 𝕜) : IsFirstBlockInvariant k (c • A) := by
  intro i j hi hj
  simp [Matrix.smul_apply, hA i j hi hj]

/-- Block invariance is preserved by products. -/
theorem IsFirstBlockInvariant.mul {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsFirstBlockInvariant k A) (hB : IsFirstBlockInvariant k B) :
    IsFirstBlockInvariant k (A * B) := by
  intro i j hi hj
  simp only [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l.val < k
  · rw [hA i l hi hl, zero_mul]
  · rw [hB l j (Nat.le_of_not_gt hl) hj, mul_zero]

/-- The identity preserves every leading coordinate subspace. -/
theorem isFirstBlockInvariant_one :
    IsFirstBlockInvariant k (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  intro i j hi hj
  apply Matrix.one_apply_ne
  intro heq
  have := congrArg Fin.val heq
  omega

/-- Block invariance is preserved by natural powers. -/
theorem IsFirstBlockInvariant.pow {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsFirstBlockInvariant k A) (m : ℕ) : IsFirstBlockInvariant k (A ^ m) := by
  induction m with
  | zero => simpa using (isFirstBlockInvariant_one (𝕜 := 𝕜) (k := k) (n := n))
  | succ m ih => rw [pow_succ]; exact ih.mul hA

/-- A block-invariant matrix maps every embedded supported vector to a supported vector. -/
theorem IsFirstBlockInvariant.isSupportedOnFirst_mulVec_finInclusion
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsFirstBlockInvariant k A)
    (h : k ≤ n) (v : Fin k → 𝕜) : IsSupportedOnFirst k (A *ᵥ (finInclusion h *ᵥ v)) := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  change A i j * (finInclusion h *ᵥ v) j = 0
  by_cases hj : j.val < k
  · rw [hA i j hi hj, zero_mul]
  · rw [finInclusion_mulVec_apply_of_le h v j (Nat.le_of_not_gt hj), mul_zero]

/-- Action on embedded vectors intertwines a block-invariant matrix with its compression. -/
theorem IsFirstBlockInvariant.finInclusion_mulVec {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsFirstBlockInvariant k A) (h : k ≤ n) (v : Fin k → 𝕜) :
    A *ᵥ (finInclusion h *ᵥ v) = finInclusion h *ᵥ (finCompression h A *ᵥ v) := by
  calc
    A *ᵥ (finInclusion h *ᵥ v) =
        finInclusion h *ᵥ ((finInclusion h)ᴴ *ᵥ (A *ᵥ (finInclusion h *ᵥ v))) :=
      (finInclusion_mulVec_conjTranspose_mulVec_of_supported h
        (hA.isSupportedOnFirst_mulVec_finInclusion h v)).symm
    _ = finInclusion h *ᵥ (finCompression h A *ᵥ v) := by
      rw [conjTranspose_finInclusion_mulVec_mulVec]

/-- Powers of a block-invariant matrix intertwine with powers of its compression. -/
theorem IsFirstBlockInvariant.finInclusion_mulVec_pow {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsFirstBlockInvariant k A) (h : k ≤ n) (m : ℕ) (v : Fin k → 𝕜) :
    (A ^ m) *ᵥ (finInclusion h *ᵥ v) =
      finInclusion h *ᵥ ((finCompression h A) ^ m *ᵥ v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hA.finInclusion_mulVec h v, ih]
    simp only [Matrix.mulVec_mulVec, ← pow_succ]

end NLAlib
