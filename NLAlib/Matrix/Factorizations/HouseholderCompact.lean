/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.Householder

/-!
# Compact elementary reflectors

LAPACK's LARFG and GEQR2/GEQRF represent an elementary reflector as
$\mathbf{H}=\mathbf{I}-\tau\mathbf{v}\mathbf{v}^{\mathsf{H}}$, storing the tail of
$\mathbf{v}$ and its coefficient $\tau$ separately; the leading entry of $\mathbf{v}$ is
implicitly one. A packed QR column stores the tail below the diagonal, while the diagonal
belongs to $\mathbf{R}$ and must not be read as the reflector's leading entry.

The coefficient here is arbitrary: unitarity is not asserted for an arbitrary $\tau$.
In complex LARFG, $\tau$ need not be real and clearing uses $\mathbf{H}^{\mathsf{H}}$.
The Hermitian, phase-based `NLAlib.householderVector` therefore has a different convention.
The normalization bridge below represents its existing reflector exactly; it does not identify
that generator with complex LARFG. LAPACK's safe-minimum rescaling and floating-point behavior
are outside these exact matrix identities. See the official LAPACK LARFG and GEQRF sources
linked in `docs/design/QR-LapackAlignment.md`.

## Main results

* `NLAlib.elementaryReflector_mulVec`: rank-one application.
* `NLAlib.conjTranspose_elementaryReflector`: adjoints conjugate the coefficient.
* `NLAlib.compactReflector_eq_householder`: the normalized Hermitian specialization.
* `NLAlib.compactReflector_normalize_eq_householder`: normalize any nonzero pivot.
* `NLAlib.packedReflectorVector_apply_self`: packed decoding supplies the implicit unit head.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m : Type*} [Fintype m] [DecidableEq m]

/-- The elementary matrix $\mathbf{I}-\tau\mathbf{v}\mathbf{v}^{\mathsf{H}}$.
The coefficient may be complex; this matrix need not be Hermitian or unitary. -/
def elementaryReflector (v : m → 𝕜) (τ : 𝕜) : Matrix m m 𝕜 :=
  1 - τ • Matrix.vecMulVec v (star v)

omit [Fintype m] in
/-- A zero coefficient gives the identity, even when the stored vector is nonzero. -/
@[simp]
theorem elementaryReflector_zero (v : m → 𝕜) : elementaryReflector v 0 = 1 := by
  simp only [elementaryReflector, zero_smul, sub_zero]

/-- Applying an elementary reflector is one Hermitian dot product and a rank-one correction:
$\mathbf{H}\mathbf{x}=\mathbf{x}-\tau(\mathbf{v}^{\mathsf{H}}\mathbf{x})\mathbf{v}$. -/
theorem elementaryReflector_mulVec (v x : m → 𝕜) (τ : 𝕜) :
    elementaryReflector v τ *ᵥ x = x - τ • (star v ⬝ᵥ x) • v := by
  rw [elementaryReflector, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul]

omit [Fintype m] in
/-- Taking the adjoint conjugates the coefficient, retaining the same vector. In particular,
complex compact reflectors cannot in general be applied as Hermitian matrices. -/
theorem conjTranspose_elementaryReflector (v : m → 𝕜) (τ : 𝕜) :
    (elementaryReflector v τ)ᴴ = elementaryReflector v (star τ) := by
  rw [elementaryReflector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_star]
  rfl

/-- The full vector represented by a stored tail and an implicit unit pivot.
The stored value at the pivot is ignored. -/
def compactReflectorVector (p : m) (tail : m → 𝕜) : m → 𝕜 :=
  Function.update tail p 1

omit [Fintype m] in
/-- The implicit pivot of a compact reflector vector is one. -/
@[simp]
theorem compactReflectorVector_apply_self (p : m) (tail : m → 𝕜) :
    compactReflectorVector p tail p = 1 := by
  exact Function.update_self p 1 tail

omit [Fintype m] in
/-- Away from its implicit pivot, a compact reflector vector reads the stored tail. -/
theorem compactReflectorVector_apply_of_ne (p : m) (tail : m → 𝕜) {i : m} (hi : i ≠ p) :
    compactReflectorVector p tail i = tail i := by
  exact Function.update_of_ne hi 1 tail

/-- The matrix represented by a compact tail, implicit unit pivot, and scalar coefficient.
A zero coefficient represents the identity, including LAPACK's zero-tail identity case. -/
def compactReflector (p : m) (tail : m → 𝕜) (τ : 𝕜) : Matrix m m 𝕜 :=
  elementaryReflector (compactReflectorVector p tail) τ

omit [Fintype m] in
/-- A compact reflector with zero coefficient is the identity. -/
@[simp]
theorem compactReflector_zero (p : m) (tail : m → 𝕜) : compactReflector p tail 0 = 1 := by
  exact elementaryReflector_zero _

/-- Choosing the real coefficient $2/\|\mathbf{v}\|^2$ recovers the existing Hermitian
Householder reflector of the implicit-unit vector. This specializes the representation;
it does not impose that coefficient on complex LAPACK reflectors. -/
theorem compactReflector_eq_householder (p : m) (tail : m → 𝕜) :
    compactReflector p tail
        ((2 / ‖WithLp.toLp 2 (compactReflectorVector p tail)‖ ^ 2 : ℝ) : 𝕜) =
      householder (compactReflectorVector p tail) := by
  rfl

omit [Fintype m] in
/-- Normalizing a vector by a nonzero pivot makes its pivot implicitly one without changing
any entry: decoding the compact vector gives $(\mathbf{v}_p)^{-1}\mathbf{v}$. -/
theorem compactReflectorVector_normalize {v : m → 𝕜} (p : m) (hp : v p ≠ 0) :
    compactReflectorVector p ((v p)⁻¹ • v) = (v p)⁻¹ • v := by
  ext i
  by_cases hi : i = p
  · subst i
    simp only [compactReflectorVector_apply_self, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ hp]
  · exact compactReflectorVector_apply_of_ne p _ hi

/-- A nonzero pivot permits compact storage of any existing Householder reflector.
The normalized coefficient uses the norm of the implicit-unit vector; scaling invariance
identifies its matrix with the original reflector. -/
theorem compactReflector_normalize_eq_householder {v : m → 𝕜} (p : m) (hp : v p ≠ 0) :
    compactReflector p ((v p)⁻¹ • v)
        ((2 / ‖WithLp.toLp 2 (compactReflectorVector p ((v p)⁻¹ • v))‖ ^ 2 : ℝ) : 𝕜) =
      householder v := by
  rw [compactReflector_eq_householder, compactReflectorVector_normalize p hp]
  exact householder_smul (inv_ne_zero hp) v

/-- The Hermitian specialization of a compact reflector has orthonormal columns.
No such conclusion is asserted for a general complex coefficient. -/
theorem hasOrthonormalCols_compactReflector (p : m) (tail : m → 𝕜) :
    HasOrthonormalCols (compactReflector p tail
      ((2 / ‖WithLp.toLp 2 (compactReflectorVector p tail)‖ ^ 2 : ℝ) : 𝕜)) := by
  rw [compactReflector_eq_householder]
  exact hasOrthonormalCols_householder _

section Packed

variable {r c : ℕ}

/-- Decode a packed reflector column: zero before row $p$, one at row $p$, and the stored
column entries below $p$. For GEQR2/GEQRF take equal row/column positions; the diagonal
entry of the packed array contains $\mathbf{R}$ and is deliberately ignored. -/
def packedReflectorVector (A : Matrix (Fin r) (Fin c) 𝕜) (p : Fin r) (j : Fin c) : Fin r → 𝕜 :=
  fun i => if i < p then 0 else if i = p then 1 else A i j

/-- A packed reflector's pivot is implicit one, regardless of the stored diagonal. -/
@[simp]
theorem packedReflectorVector_apply_self (A : Matrix (Fin r) (Fin c) 𝕜)
    (p : Fin r) (j : Fin c) : packedReflectorVector A p j p = 1 := by
  simp only [packedReflectorVector, lt_self_iff_false, ↓reduceIte]

/-- Packed reflector decoding zeros all coordinates preceding its pivot. -/
theorem packedReflectorVector_apply_of_lt (A : Matrix (Fin r) (Fin c) 𝕜)
    (p : Fin r) (j : Fin c) {i : Fin r} (hi : i < p) :
    packedReflectorVector A p j i = 0 := by
  simp only [packedReflectorVector, hi, ↓reduceIte]

/-- Packed reflector decoding reads the original column below its pivot. -/
theorem packedReflectorVector_apply_of_lt_row (A : Matrix (Fin r) (Fin c) 𝕜)
    (p : Fin r) (j : Fin c) {i : Fin r} (hi : p < i) :
    packedReflectorVector A p j i = A i j := by
  simp only [packedReflectorVector, not_lt_of_ge hi.le, ne_of_gt hi, ↓reduceIte]

/-- The elementary matrix decoded from one packed QR column and its TAU value.
Valid row and column positions are explicit; when either dimension is zero there is no
such position. This is a representation, not a claim that an algorithm produced the array. -/
def packedReflector (A : Matrix (Fin r) (Fin c) 𝕜) (p : Fin r) (j : Fin c) (τ : 𝕜) :
    Matrix (Fin r) (Fin r) 𝕜 :=
  elementaryReflector (packedReflectorVector A p j) τ

/-- Adjoint application to a packed reflector conjugates its TAU value, as required by
complex LARF/UNMQR rather than treating the reflector as Hermitian. -/
theorem conjTranspose_packedReflector (A : Matrix (Fin r) (Fin c) 𝕜)
    (p : Fin r) (j : Fin c) (τ : 𝕜) :
    (packedReflector A p j τ)ᴴ = packedReflector A p j (star τ) := by
  exact conjTranspose_elementaryReflector _ _

end Packed

end NLAlib
