/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.ForMathlib.Analysis.CStarAlgebra.Matrix
public import NLAlib.Matrix.Functions.Complexification
public import NLAlib.Matrix.Functions.Exponential
public import NLAlib.Matrix.Spectral.Schur
public import NLAlib.Matrix.Spectral.PowerBounds
public import NLAlib.Matrix.Spectral.SpectralRadius
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Hurwitz stability and exponential decay of the matrix exponential

A matrix is **Hurwitz stable** when every complex eigenvalue has strictly negative real part,
`NLAlib.IsHurwitzStable`. Over a `RCLike` field this is read off the complexification, so a real
matrix is Hurwitz stable exactly when its complex eigenvalues lie in the open left half plane.

The file proves the spectral input of the continuous Lyapunov theory: the eigenvalues of
$\exp(\mathbf{T})$ for an upper triangular $\mathbf{T}$ are the exponentials of its diagonal, so
$\exp(t\mathbf{A})$ has spectral radius at most $e^{-\mu_0 t}$ for $t\ge0$ when the eigenvalues
of $\mathbf{A}$ have real part at most $-\mu_0<0$. Interpolation from integer times then gives
$\|\exp(t\mathbf{A})\|_2 \le M e^{-\mu t}$ with a slower rate $0<\mu<\mu_0$.

## Main results

* `NLAlib.IsHurwitzStable`: the hypothesis interface, "the spectrum lies in the open left half
  plane".
* `Matrix.IsUpperTriangular.exp_apply_self`: the diagonal of the exponential of an upper
  triangular matrix.
* `NLAlib.IsEigenvalueListing.specRadius_exp_smul_le`: the spectral radius of the semigroup.
* `NLAlib.IsHurwitzStable.exists_specNorm_exp_smul_le_mul_exp_neg`: the decay estimate.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open NormedSpace (exp)

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Hurwitz stability -/

/-- **Hurwitz stability.** A matrix is Hurwitz stable when every eigenvalue of its
complexification has strictly negative real part,
$\operatorname{Re}\lambda < 0$ for all $\lambda \in \sigma(\mathbf{A})$.
Over $\mathbb{C}$ this is the spectrum itself; over $\mathbb{R}$ it is the complex spectrum, so no
assumption that the eigenvalues be real is made. -/
def IsHurwitzStable (A : Matrix n n 𝕜) : Prop :=
  ∀ z ∈ spectrum ℂ (complexify A), z.re < 0

/-- Hurwitz stability through an eigenvalue listing: a matrix is Hurwitz stable with rate $\mu$
when a listing of its complex eigenvalues has real part at most $-\mu$. -/
theorem isHurwitzStable_iff_exists_isEigenvalueListing (A : Matrix n n ℂ) :
    IsHurwitzStable A ↔ ∃ d : n → ℂ, IsEigenvalueListing A d ∧ ∀ i, (d i).re < 0 := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_isEigenvalueListing A
    exact ⟨d, hd, fun i => h (d i) (hd.spectrum_eq_range ▸ Set.mem_range_self i)⟩
  · rintro ⟨d, hd, h⟩ z hz
    rw [complexify_eq_self, hd.spectrum_eq_range] at hz
    obtain ⟨i, rfl⟩ := hz
    exact h i

/-! ### The exponential of an upper triangular matrix -/

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of a power of an upper triangular matrix is the power of its diagonal. -/
theorem _root_.Matrix.IsUpperTriangular.pow_apply_self [LinearOrder n] {T : Matrix n n ℂ}
    (hT : T.IsUpperTriangular) (k : ℕ) (i : n) : (T ^ k) i i = (T i i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (T ^ (k + 1)) i i = (T ^ k * T) i i := congrArg (fun M => M i i) (pow_succ T k)
      _ = (T ^ k) i i * T i i :=
        Matrix.IsUpperTriangular.mul_apply_self (Matrix.BlockTriangular.pow hT k) hT i
      _ = (T i i) ^ k * T i i := by rw [ih]
      _ = (T i i) ^ (k + 1) := (pow_succ (T i i) k).symm

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the exponential of an upper triangular matrix: for upper triangular
$\mathbf{T}$ the $i$-th diagonal entry of $\exp(\mathbf{T})$ is the exponential of
$\mathbf{T}_{i,i}$; the off-diagonal entries of a power do not reach the diagonal.
No printed source. -/
theorem _root_.Matrix.IsUpperTriangular.exp_apply_self [LinearOrder n] {T : Matrix n n ℂ}
    (hT : T.IsUpperTriangular) (i : n) : exp T i i = exp (T i i) := by
  have hterm : ∀ k : ℕ,
      (((Nat.factorial k : ℝ))⁻¹ • T ^ k) i i = ((Nat.factorial k : ℝ))⁻¹ • (T i i) ^ k := by
    intro k
    calc (((Nat.factorial k : ℝ))⁻¹ • T ^ k) i i
        = ((Nat.factorial k : ℝ))⁻¹ • (T ^ k) i i := Matrix.smul_apply _ _ _ _
      _ = ((Nat.factorial k : ℝ))⁻¹ • (T i i) ^ k := by rw [hT.pow_apply_self k i]
  have hmap : HasSum (fun k : ℕ => ((Nat.factorial k : ℝ))⁻¹ • (T i i) ^ k) (exp T i i) := by
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
      ({ toFun := fun M => M i i, map_zero' := rfl, map_add' := fun M N => rfl } :
        Matrix n n ℂ →+ ℂ)
      (by change Continuous fun M : Matrix n n ℂ => M i i; fun_prop)
    have h' : HasSum (fun k : ℕ =>
        (fun M : Matrix n n ℂ => M i i) (((Nat.factorial k : ℝ))⁻¹ • T ^ k))
        ((fun M : Matrix n n ℂ => M i i) (exp T)) := h
    simpa only [hterm] using h'
  have hscal : HasSum (fun k : ℕ => ((Nat.factorial k : ℝ))⁻¹ • (T i i) ^ k) (exp (T i i)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (T i i)
  exact hmap.unique hscal

/-- The exponential of an upper triangular matrix is upper triangular. -/
theorem _root_.Matrix.IsUpperTriangular.exp_isUpperTriangular [LinearOrder n] {T : Matrix n n ℂ}
    (hT : T.IsUpperTriangular) : (exp T).IsUpperTriangular :=
  Matrix.BlockTriangular.exp hT

set_option backward.isDefEq.respectTransparency false in
/-- The eigenvalues of the exponential of an upper triangular matrix: for upper triangular
$\mathbf{T}$ the family $i \mapsto \exp(\mathbf{T}_{i,i})$ lists the eigenvalues of
$\exp(\mathbf{T})$ with multiplicity. [Higham2008, Theorem 1.13(d)] gives the spectral mapping
for the exponential. -/
theorem _root_.Matrix.IsUpperTriangular.isEigenvalueListing_exp [LinearOrder n]
    {T : Matrix n n ℂ} (hT : T.IsUpperTriangular) :
    IsEigenvalueListing (exp T) fun i => exp (T i i) := by
  have h := Matrix.IsUpperTriangular.isEigenvalueListing_diag
    (Matrix.IsUpperTriangular.exp_isUpperTriangular hT)
  simpa only [hT.exp_apply_self] using h

/-! ### The spectral radius of the semigroup -/

/-- **Spectral radius of the matrix exponential.** If the eigenvalues of $\mathbf{A}$ listed by
$\mathbf{d}$ have real part at most $-\mu$, then $\exp(t\mathbf{A})$ has spectral radius at most
$e^{-t\mu}$ for every $t \ge 0$; the Schur form makes the eigenvalues of the exponential the
exponentials of the diagonal of a triangular form.
[Higham2008, Theorem 1.13(d)] gives the identity
$\sigma(\exp(\mathbf{A})) = \exp(\sigma(\mathbf{A}))$ behind this estimate.
Result: hurwitz-exponential-decay -/
theorem IsEigenvalueListing.specRadius_exp_smul_le {A : Matrix n n ℂ} {d : n → ℂ}
    (hd : IsEigenvalueListing A d) {μ : ℝ} (hμ : ∀ i, (d i).re ≤ -μ)
    {t : ℝ} (ht : 0 ≤ t) :
    specRadius (exp (t • A)) ≤ Real.exp (-(t * μ)) := by
  let : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  obtain ⟨U, hU, hT, hdiag⟩ := hd.exists_hasOrthonormalCols_isUpperTriangular
  set T := Uᴴ * A * U with hTdef
  have hUU : U * Uᴴ = 1 := hU.mul_conjTranspose_self_of_card_eq rfl
  have hA : A = U * T * Uᴴ := by
    rw [hTdef]
    calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * A * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hsc : (t : ℝ) • A = U * ((t : ℝ) • T) * Uᴴ := by
    rw [hA, Matrix.mul_smul, Matrix.smul_mul]
  have hexp : exp (t • A) = U * exp ((t : ℝ) • T) * Uᴴ := by
    rw [hsc, HasOrthonormalCols.exp_mul_mul_conjTranspose hU rfl]
  have hρ : specRadius (exp (t • A)) = specRadius (exp ((t : ℝ) • T)) := by
    rw [hexp, Matrix.mul_assoc, specRadius_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [hρ]
  have hTt : ((t : ℝ) • T).IsUpperTriangular := fun i j hij => by
    rw [Matrix.smul_apply, hT hij, smul_zero]
  have hentry : (fun i => exp (((t : ℝ) • T) i i)) = fun i => exp ((t : ℂ) * (d i)) := by
    funext i
    rw [Matrix.smul_apply, hdiag i]
    simp
  have hlist : IsEigenvalueListing (complexify (exp ((t : ℝ) • T)))
      fun i => exp ((t : ℂ) * (d i)) := by
    have h := Matrix.IsUpperTriangular.isEigenvalueListing_exp (T := (t : ℝ) • T) hTt
    rw [complexify_eq_self, ← hentry]
    exact h
  refine (hlist.specRadius_le_iff (Real.exp_pos _).le).mpr fun i => ?_
  rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Complex.mul_re]
  simp
  simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hμ i) ht

/-- Hurwitz stability, spectral rate. For nonempty $n$, a Hurwitz stable matrix admits an
eigenvalue listing with $\operatorname{Re}\mathbf{d}_i \le -\mu$ for some $\mu > 0$.
Take the minimum of the negated real parts of the eigenvalues. -/
theorem IsHurwitzStable.exists_isEigenvalueListing_re_le [Nonempty n] {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) :
    ∃ d : n → ℂ, IsEigenvalueListing A d ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ i, (d i).re ≤ -μ := by
  obtain ⟨d, hd, hdneg⟩ := (isHurwitzStable_iff_exists_isEigenvalueListing A).mp hA
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => (d i).re
  exact ⟨d, hd, -(d i₀).re, by simpa using neg_pos.mpr (hdneg i₀), fun i => by
    simpa using hi₀ i⟩

/-- **Spectral radius of a Hurwitz sampling.** For a Hurwitz stable matrix and every
$h > 0$ the matrix $\exp(h\mathbf{A})$ has spectral radius less than one, so its powers decay and
the discrete Stein equation with that step is uniquely solvable.
This is the hypothesis of `NLAlib.existsUnique_sub_mul_mul_conjTranspose_eq`
and of the Stein stability certificate. No printed source.
Result: hurwitz-exponential-decay -/
theorem IsHurwitzStable.specRadius_exp_smul_lt_one {A : Matrix n n ℂ} (hA : IsHurwitzStable A)
    {h : ℝ} (hh : 0 < h) : specRadius (exp (h • A)) < 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [specRadius_of_isEmpty]
    exact zero_lt_one
  · obtain ⟨d, hd, μ, hμpos, hle⟩ := hA.exists_isEigenvalueListing_re_le
    refine (hd.specRadius_exp_smul_le hle hh.le).trans_lt ?_
    rw [Real.exp_lt_one_iff]
    nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- **Geometric interpolation of a sampled semigroup bound.** If the powers
$\exp(k\mathbf{A})$ decay geometrically with ratio $r<1$, then the whole semigroup decays with the
same ratio. If the integer-time bound has prefactor $C$, then interpolation gives
$$\|\exp(t\mathbf{A})\|_2\le\frac{C e^{\|\mathbf{A}\|_2}}{r}e^{t\log r}\,.$$
No printed source; the submultiplicative inequality and the supremum of
$t\mapsto\|\exp(t\mathbf{A})\|_2$ on $[0,1]$ are elementary, the latter bounded by
$e^{\|\mathbf{A}\|_2}$.
Result: hurwitz-exponential-decay -/
theorem specNorm_exp_smul_le_mul_exp_neg_of_forall_nat (A : Matrix n n ℂ) {r C : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hC : ∀ k : ℕ, specNorm ((exp A) ^ k) ≤ C * r ^ k)
    {t : ℝ} (ht : 0 ≤ t) :
    specNorm (exp (t • A)) ≤
      C * Real.exp (specNorm A) / r * Real.exp (-(-Real.log r * t)) := by
  have hC0 : 0 ≤ C := by
    have h : specNorm (exp ((0 : ℝ) • A)) ≤ C := by
      simpa using hC 0
    have h0 : 0 ≤ specNorm (exp ((0 : ℝ) • A)) := specNorm_nonneg _
    linarith
  set k := Nat.floor t with hkdef
  have hkt : (k : ℝ) ≤ t := Nat.floor_le ht
  have hks : t - (k : ℝ) < 1 := by
    have := Nat.lt_floor_add_one t
    linarith
  have hks0 : 0 ≤ t - (k : ℝ) := by linarith
  have hsample : exp ((k : ℝ) • A) = (exp A) ^ k := by
    rw [Nat.cast_smul_eq_nsmul (R := ℝ) k A]
    exact Matrix.exp_nsmul k A
  have hsplit : exp (t • A) = exp ((k : ℝ) • A) * exp ((t - k) • A) := by
    rw [← Matrix.exp_add_of_commute]
    · congr 1
      rw [← add_smul]
      ring_nf
    · exact ((Commute.refl A).smul_left _).smul_right _
  have hpow : r ^ k * r ≤ Real.exp (-(-Real.log r * t)) := by
    have h1 : r ^ k ≤ r ^ (t - 1) := by
      rw [← Real.rpow_natCast r k]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith)
    have h2 : r ^ (t - 1) * r = r ^ t := by
      rw [Real.rpow_sub hr0, Real.rpow_one]
      exact div_mul_cancel₀ _ (ne_of_gt hr0)
    have h3 : r ^ t = Real.exp (-(-Real.log r * t)) := by
      rw [Real.rpow_def_of_pos hr0]
      congr 1
      ring
    calc r ^ k * r ≤ r ^ (t - 1) * r := mul_le_mul_of_nonneg_right h1 hr0.le
      _ = r ^ t := h2
      _ = Real.exp (-(-Real.log r * t)) := h3
  calc specNorm (exp (t • A))
      = specNorm (exp ((k : ℝ) • A) * exp ((t - k) • A)) := by rw [hsplit]
    _ ≤ specNorm (exp ((k : ℝ) • A)) * specNorm (exp ((t - k) • A)) := specNorm_mul_le _ _
    _ ≤ (C * r ^ k) * Real.exp (specNorm A) := by
        rw [hsample]
        refine mul_le_mul (hC k) ?_ (specNorm_nonneg _)
          (mul_nonneg hC0 (pow_nonneg hr0.le k))
        calc specNorm (exp ((t - k) • A)) ≤ Real.exp (specNorm ((t - k) • A)) :=
              specNorm_exp_le _
          _ ≤ Real.exp (specNorm A) := by
              apply Real.exp_le_exp.mpr
              rw [specNorm_real_smul, abs_of_nonneg hks0]
              nlinarith [specNorm_nonneg A]
    _ ≤ (C * Real.exp (specNorm A) / r) * Real.exp (-(-Real.log r * t)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
        calc C * r ^ k * Real.exp (specNorm A) * r
            = C * Real.exp (specNorm A) * (r ^ k * r) := by ring
          _ ≤ C * Real.exp (specNorm A) * Real.exp (-(-Real.log r * t)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hC0 (Real.exp_pos _).le)

/-- **Exponential decay under Hurwitz stability.** A Hurwitz stable matrix has a semigroup that
decays exponentially: there are constants $M > 0$ and $\mu > 0$ with
$$\|\exp(t\mathbf{A})\|_2 \le M e^{-\mu t} \qquad (t \ge 0)\,.$$
[HornJohnson2013, Corollary 5.6.13] gives the discrete statement used at integer times.

Note: $O(e^{-\mu t})$ suffices. If the spectrum is nonempty and has real parts bounded by
$-\mu_0<0$, the proof uses $\mu=-\log((1+e^{-\mu_0})/2)$. A Jordan block of size two at
$-\mu_0$ contributes $t e^{-\mu_0t}$, so the endpoint rate can fail for the operator norm.
For the empty index type the norm is zero.
Result: hurwitz-exponential-decay -/
theorem IsHurwitzStable.exists_specNorm_exp_smul_le_mul_exp_neg {A : Matrix n n ℂ}
    (hA : IsHurwitzStable A) :
    ∃ M μ : ℝ, 0 < M ∧ 0 < μ ∧
      ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)) := by
  obtain ⟨d, hd, hdneg⟩ := (isHurwitzStable_iff_exists_isEigenvalueListing A).mp hA
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨1, 1, one_pos, one_pos, fun t _ => ?_⟩
    have hM : exp (t • A) = 0 := Subsingleton.elim _ _
    rw [hM, specNorm_zero]
    positivity
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => (d i).re
    set μ₀ := -(d i₀).re with hμ₀def
    have hμ₀pos : 0 < μ₀ := by
      rw [hμ₀def]
      exact neg_pos.mpr (hdneg i₀)
    have hle : ∀ i, (d i).re ≤ -μ₀ := by
      intro i
      rw [hμ₀def]
      simp only [neg_neg]
      exact hi₀ i
    have hspec : specRadius (exp A) ≤ Real.exp (-μ₀) := by
      simpa only [one_smul, one_mul] using
        hd.specRadius_exp_smul_le (μ := μ₀) (t := 1) hle zero_le_one
    set r := Real.exp (-μ₀) with hrdef
    have hrpos : 0 < r := Real.exp_pos _
    have hlt1 : r < 1 := by
      rw [hrdef, Real.exp_lt_one_iff]
      linarith
    set δ := (1 - r) / 2 with hδdef
    have hδpos : 0 < δ := by simp only [hδdef]; linarith
    have hrs : r + δ < 1 := by simp only [hδdef]; linarith
    have hrs0 : 0 < r + δ := by linarith
    obtain ⟨C, hCpos, hC⟩ := exists_forall_specNorm_pow_le_mul_pow (exp A) (ε := δ) hδpos
    have hkey : ∀ k : ℕ, specNorm ((exp A) ^ k) ≤ C * (r + δ) ^ k := by
      intro k
      refine (hC k).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k) hCpos.le
      · linarith [specRadius_nonneg (exp A), hδpos.le]
      · linarith
    refine ⟨C * Real.exp (specNorm A) / (r + δ), -Real.log (r + δ), by positivity, ?_,
      fun t ht => ?_⟩
    · exact neg_pos.mpr (Real.log_neg hrs0 hrs)
    · exact specNorm_exp_smul_le_mul_exp_neg_of_forall_nat A hrs0 hrs hkey ht

/-- **Exponential decay for real matrices.** The decay estimate transports to a real matrix
through complexification: the spectrum of a real matrix is read in $\mathbb{C}$ already, the
complexification preserves the spectral norm, and it commutes with the exponential and with real
scalar multiples. So a real matrix whose complex spectrum lies in the open left half plane has a
real semigroup decaying like $e^{-\mu t}$, with the same constants.
No printed source.
Result: hurwitz-exponential-decay -/
theorem IsHurwitzStable.exists_specNorm_exp_smul_le_mul_exp_neg_of_real {A : Matrix n n ℝ}
    (hA : IsHurwitzStable A) :
    ∃ M μ : ℝ, 0 < M ∧ 0 < μ ∧
      ∀ t : ℝ, 0 ≤ t → specNorm (exp (t • A)) ≤ M * Real.exp (-(μ * t)) := by
  have hC : IsHurwitzStable (complexify A) := by
    simpa only [IsHurwitzStable, complexify_eq_self] using hA
  obtain ⟨M, μ, hM, hμ, hb⟩ := hC.exists_specNorm_exp_smul_le_mul_exp_neg
  refine ⟨M, μ, hM, hμ, fun t ht => ?_⟩
  have h := hb t ht
  have heq : exp (t • complexify A) = complexify (exp (t • A)) := by
    rw [← complexify_real_smul, ← complexify_exp]
  rw [heq, specNorm_complexify] at h
  exact h

end NLAlib
