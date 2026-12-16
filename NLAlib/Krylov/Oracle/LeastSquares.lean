/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Basic.Space
public import NLAlib.Matrix.Factorizations.Givens

/-!
# Exact Golub–Kahan recurrences

The two solvers share the bidiagonalization. Both produce iterates in the
normal-equation Krylov space even when a normalization or a rotation breaks down.

## Main results

* `NLAlib.Krylov.OracleSolvers.gkStep_products` gives the product identities.
* `NLAlib.Krylov.OracleSolvers.qrState_mem` locates the LSQR solution.
* `NLAlib.Krylov.OracleSolvers.mrState_mem` locates the LSMR solution.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers

open scoped Matrix

variable {m n : ℕ}

/-- Euclidean length used in the vector normalization. -/
noncomputable def magnitude (v : Fin n → ℝ) := Real.sqrt (v ⬝ᵥ v)

/-- Unit vector with the zero vector left unchanged. -/
noncomputable def unitVector (v : Fin n → ℝ) := (magnitude v)⁻¹ • v

/-- Normalizing and rescaling restores even a zero input. -/
theorem magnitude_smul_unitVector (v : Fin n → ℝ) : magnitude v • unitVector v = v := by
  by_cases h : v = 0
  · simp [h, unitVector]
  have hp : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
  have hn : magnitude v ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne hp (Ne.symm (mt dotProduct_self_eq_zero.mp h)))).ne'
  exact smul_inv_smul₀ hn v

/-- The left and right vectors and their two bidiagonal coefficients. -/
structure GK (m n : ℕ) where
  /-- Left vector. -/
  u : Fin m → ℝ
  /-- Right vector. -/
  v : Fin n → ℝ
  /-- Diagonal coefficient. -/
  alpha : ℝ
  /-- Subdiagonal coefficient or initial norm. -/
  beta : ℝ

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

/-- The initial adjoint product. -/
noncomputable def gkStart : GK m n :=
  let u := unitVector b
  let z := Aᴴ *ᵥ u
  ⟨u, unitVector z, magnitude z, magnitude b⟩

/-- One forward product followed by one adjoint product. -/
noncomputable def gkStep (p : GK m n) : GK m n :=
  let w := A *ᵥ p.v - p.alpha • p.u
  let u := unitVector w
  let z := Aᴴ *ᵥ u - magnitude w • p.v
  ⟨u, unitVector z, magnitude z, magnitude w⟩

/-- The two exact bidiagonalization identities hold without nonbreakdown assumptions. -/
theorem gkStep_products (p : GK m n) :
    A *ᵥ p.v = p.alpha • p.u + (gkStep A p).beta • (gkStep A p).u ∧
    Aᴴ *ᵥ (gkStep A p).u =
      (gkStep A p).beta • p.v + (gkStep A p).alpha • (gkStep A p).v := by
  simp only [gkStep, magnitude_smul_unitVector, add_sub_cancel, and_self]

/-- The real Givens pivot. -/
noncomputable def pivot (a b : ℝ) := Real.sqrt (a * a + b * b)

/-- The rotation computed from a nonnegative pivot uses the identity at zero. -/
theorem rotation_eq (a b : ℝ) :
    givensCoeffs a b =
      if 0 < pivot a b then (a / pivot a b, b / pivot a b) else (1, 0) := by
  have hp : 0 ≤ pivot a b := Real.sqrt_nonneg _
  simp only [givensCoeffs, Real.norm_eq_abs, sq_abs, star_trivial,
    RCLike.ofReal_real_eq_id, id_eq]
  simp only [pow_two, pivot] at *
  by_cases h : √(a * a + b * b) = 0
  · simp [h]
  · simp [h, lt_of_le_of_ne hp (Ne.symm h)]

/-- LSQR retains one search direction and the trailing diagonal and right-hand side. -/
structure QRState (m n : ℕ) where
  /-- Bidiagonalization state. -/
  p : GK m n
  /-- Solution estimate. -/
  x : Fin n → ℝ
  /-- Right search direction. -/
  h : Fin n → ℝ
  /-- Trailing diagonal. -/
  u : ℝ
  /-- Trailing right-hand side. -/
  f : ℝ

/-- LSQR with the rotation convention of the library. Division at zero returns zero. -/
noncomputable def qrStep (s : QRState m n) : QRState m n :=
  let p := gkStep A s.p
  let (c, sn) := givensCoeffs s.u p.beta
  let r := pivot s.u p.beta
  ⟨p, s.x + (c * s.f / r) • s.h, p.v - (sn * p.alpha / r) • s.h,
    c * p.alpha, -(sn * s.f)⟩

/-- The LSQR state after the prescribed number of product pairs. -/
noncomputable def qrState : ℕ → QRState m n
  | 0 => let p := gkStart A b; ⟨p, 0, p.v, p.alpha, p.beta⟩
  | k + 1 => qrStep A (qrState k)

/-- LSMR retains an extra direction, rotation and the two preceding pivots. -/
structure MRState (m n : ℕ) extends QRState m n where
  /-- Second search direction. -/
  d : Fin n → ℝ
  /-- Second rotation cosine. -/
  c : ℝ
  /-- Second rotation sine. -/
  sn : ℝ
  /-- First pivot. -/
  rho : ℝ
  /-- Second pivot. -/
  rhoBar : ℝ

/-- Apply the second rotation to the transpose of the triangular factor. -/
noncomputable def mrStep (s : MRState m n) : MRState m n :=
  let p := gkStep A s.p
  let (c, sn) := givensCoeffs s.u p.beta
  let r := pivot s.u p.beta
  let y := sn * p.alpha
  let d := s.h - (s.sn * r * r / (s.rho * s.rhoBar)) • s.d
  let (c', sn') := givensCoeffs (s.c * r) y
  let r' := pivot (s.c * r) y
  ⟨⟨p, s.x + (c' * s.f / (r * r')) • d, p.v - (y / r) • s.h,
    c * p.alpha, -(sn' * s.f)⟩, d, c', sn', r, r'⟩

/-- The LSMR state after the prescribed number of product pairs. -/
noncomputable def mrState : ℕ → MRState m n
  | 0 => let p := gkStart A b; ⟨⟨p, 0, p.v, p.alpha, p.alpha * p.beta⟩, 0, 1, 0, 1, 1⟩
  | k + 1 => mrStep A (mrState k)

private noncomputable abbrev K (k : ℕ) := krylovSpace (Aᴴ * A) (Aᴴ *ᵥ b) k

private theorem start_mem :
    Aᴴ *ᵥ (gkStart A b).u ∈ K A b 1 ∧ (gkStart A b).v ∈ K A b 1 := by
  have hu : Aᴴ *ᵥ unitVector b ∈ K A b 1 := by
    rw [unitVector, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (self_mem_krylovSpace _ _ Nat.zero_lt_one)
  exact ⟨hu, Submodule.smul_mem _ _ hu⟩

private theorem step_mem {k : ℕ} {p : GK m n}
    (hu : Aᴴ *ᵥ p.u ∈ K A b k) (hv : p.v ∈ K A b k) :
    Aᴴ *ᵥ (gkStep A p).u ∈ K A b (k + 1) ∧ (gkStep A p).v ∈ K A b (k + 1) := by
  have inc := krylovSpace_mono (Aᴴ * A) (Aᴴ *ᵥ b) (Nat.le_succ k)
  have hw : Aᴴ *ᵥ (gkStep A p).u ∈ K A b (k + 1) := by
    simp only [gkStep, unitVector, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mulVec_mem_krylovSpace_succ hv)
      (Submodule.smul_mem _ _ (inc hu)))
  exact ⟨hw, Submodule.smul_mem _ _ (Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (inc hv)))⟩

/-- LSQR and LSMR have the same right direction before the second rotation. -/
theorem shared_directions (k : ℕ) :
    (mrState A b k).p = (qrState A b k).p ∧ (mrState A b k).h = (qrState A b k).h ∧
      (mrState A b k).u = (qrState A b k).u := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    simp only [mrState, qrState, mrStep, qrStep, ih.1, ih.2.1, ih.2.2, and_self]

private theorem directions_mem (k : ℕ) :
    Aᴴ *ᵥ (qrState A b k).p.u ∈ K A b (k + 1) ∧
    (qrState A b k).p.v ∈ K A b (k + 1) ∧ (qrState A b k).h ∈ K A b (k + 1) := by
  induction k with
  | zero => exact ⟨(start_mem A b).1, (start_mem A b).2, (start_mem A b).2⟩
  | succ k ih =>
    have hp := step_mem A b ih.1 ih.2.1
    have hh := krylovSpace_mono _ _ (Nat.le_succ _) ih.2.2
    simp only [qrState, qrStep]
    exact ⟨hp.1, hp.2, Submodule.sub_mem _ hp.2 (Submodule.smul_mem _ _ hh)⟩

/-- The LSQR correction belongs to the order-k normal-equation Krylov space. -/
theorem qrState_mem (k : ℕ) :
    (qrState A b k).x ∈ krylovSpace (Aᴴ * A) (Aᴴ *ᵥ b) k := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    simp only [qrState, qrStep]
    exact Submodule.add_mem _ (krylovSpace_mono _ _ (Nat.le_succ _) ih)
      (Submodule.smul_mem _ _ (directions_mem A b k).2.2)

/-- The LSMR correction and second direction both belong to the same order-k space. -/
theorem mrState_mem (k : ℕ) :
    (mrState A b k).x ∈ krylovSpace (Aᴴ * A) (Aᴴ *ᵥ b) k ∧
    (mrState A b k).d ∈ krylovSpace (Aᴴ * A) (Aᴴ *ᵥ b) k := by
  induction k with
  | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | succ k ih =>
    have inc := krylovSpace_mono (Aᴴ * A) (Aᴴ *ᵥ b) (Nat.le_succ k)
    have hh : (mrState A b k).h ∈ K A b (k + 1) :=
      (shared_directions A b k).2.1.symm ▸ (directions_mem A b k).2.2
    simp only [mrState, mrStep]
    constructor
    · apply Submodule.add_mem _ (inc ih.1)
      apply Submodule.smul_mem
      exact Submodule.sub_mem _ hh (Submodule.smul_mem _ _ (inc ih.2))
    · exact Submodule.sub_mem _ hh (Submodule.smul_mem _ _ (inc ih.2))

end NLAlib.Krylov.OracleSolvers
