/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Perturbation.TruncationWindowFrobenius
public import NLAlib.Matrix.Perturbation.Wedin
public import NLAlib.Matrix.Spectral.FrameDeflation
public import NLAlib.Matrix.Subspaces.ProjectorPair

/-!
# The truncation-window excess from a spectral gap

For $\mathbf{B} \in \Bbbk^{m \times n}$, a truncation level $k$ and an orthogonal projector
$\mathbf{Z}$ of the rank of the range projector $\mathbf{P}$ of
$\llbracket\mathbf{B}\rrbracket_k$, the excess
$$\|(\mathbf{I} - \mathbf{Z})\mathbf{B}\|_{\mathsf{F}}^2 -
\|(\mathbf{I} - \mathbf{P})\mathbf{B}\|_{\mathsf{F}}^2$$
of the subspace residual is at most $\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2$ as soon as the
directed gap $\|(\mathbf{I} - \mathbf{P})\mathbf{Z}\|_2$ is at most $\theta$. Equal ranks make
the two directed gaps equal (`IsStarProjection.specNorm_one_sub_mul_eq_of_rank_eq`), so
the assumed gap controls the opposite direction as well. Applying
`NLAlib.frobNorm_sub_mul_mul_sq_le_of_one_lt` with $c=2$ bounds the off-window squared error by
$\tfrac{5}{3}\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2$. For leading singular frames of a perturbed
matrix $\mathbf{B}+\mathbf{E}$, Wedin's theorem supplies the angle estimate. Splitting on the
right singular frame of $\mathbf{B}$ makes the argument independent of the particular
singular vectors chosen by the truncated SVD.

## Main results

* `NLAlib.frobNorm_one_sub_mul_sq_sub_le_sq_mul`: the excess is at most
  $\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2$.
* `NLAlib.frobNorm_sub_mul_mul_sq_le_sq_mul`: the window residual is at most
  $\tfrac{5}{3}\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2$.
* `NLAlib.HasOrthonormalCols.frobNorm_one_sub_mul_sq_sub_le_of_singularGap_pos`:
  a perturbation bound on the excess for leading left singular vectors.
* `NLAlib.HasOrthonormalCols.frobNorm_sub_mul_mul_sq_le_of_singularGap_pos`:
  the corresponding off-window estimate.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The excess of the subspace residual is at most $\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2$:
for $\mathbf{B} \in \Bbbk^{m \times n}$ with $\mathbf{P}$ the range projector of
$\llbracket\mathbf{B}\rrbracket_k$ and an orthogonal projector $\mathbf{Z}$ of the rank of
$\mathbf{P}$ with $\|(\mathbf{I} - \mathbf{P})\mathbf{Z}\|_2 \le \theta$,
$$\|(\mathbf{I} - \mathbf{Z})\mathbf{B}\|_{\mathsf{F}}^2 -
\|(\mathbf{I} - \mathbf{P})\mathbf{B}\|_{\mathsf{F}}^2 \le
\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2\,.$$
Setting the auxiliary weight in `NLAlib.frobNorm_one_sub_mul_sq_sub_eq_add` to zero writes
the excess as
$\|(\mathbf{I} - \mathbf{Z})\llbracket\mathbf{B}\rrbracket_k\|_{\mathsf{F}}^2 -
\|\mathbf{Z}(\mathbf{B} - \llbracket\mathbf{B}\rrbracket_k)\|_{\mathsf{F}}^2$, whose first
term is at most $\|(\mathbf{I} - \mathbf{Z})\mathbf{P}\|_2^2
\|\mathbf{B}\|_{\mathsf{F}}^2$. No printed source. -/
theorem frobNorm_one_sub_mul_sq_sub_le_sq_mul (B : Matrix m n 𝕜) {k : ℕ} {Z : Matrix m m 𝕜}
    (hZ : IsStarProjection Z)
    (hrank : Z.rank = (rangeProjector (truncatedSVD B k)).rank) {θ : ℝ}
    (hgap : specNorm ((1 - rangeProjector (truncatedSVD B k)) * Z) ≤ θ) :
    frobNorm ((1 - Z) * B) ^ 2 -
        frobNorm ((1 - rangeProjector (truncatedSVD B k)) * B) ^ 2 ≤
      θ ^ 2 * frobNorm B ^ 2 := by
  set P := rangeProjector (truncatedSVD B k) with hP
  have hPk : IsStarProjection P := isStarProjection_rangeProjector (truncatedSVD B k)
  have hsym : specNorm ((1 - Z) * P) ≤ θ := by
    rw [← hZ.specNorm_one_sub_mul_eq_of_rank_eq hPk hrank]
    exact hgap
  have hPB : P * B = truncatedSVD B k := rangeProjector_truncatedSVD_mul B k
  have hhead : frobNorm ((1 - Z) * truncatedSVD B k) ^ 2 ≤ θ ^ 2 * frobNorm B ^ 2 := by
    have h : frobNorm ((1 - Z) * truncatedSVD B k) ≤ θ * frobNorm B := by
      have he : ((1 - Z) * P) * B = (1 - Z) * truncatedSVD B k := by
        rw [Matrix.mul_assoc, hPB]
      rw [← he]
      exact (frobNorm_mul_le_specNorm_mul_frobNorm ((1 - Z) * P) B).trans
        (mul_le_mul_of_nonneg_right hsym (frobNorm_nonneg B))
    calc frobNorm ((1 - Z) * truncatedSVD B k) ^ 2 ≤ (θ * frobNorm B) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) h 2
      _ = θ ^ 2 * frobNorm B ^ 2 := by ring
  have hid := frobNorm_one_sub_mul_sq_sub_eq_add B k hZ 0
  have htail : 0 ≤ frobNorm (Z * (B - truncatedSVD B k)) ^ 2 := sq_nonneg _
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, add_zero, sub_zero]
    at hid
  linarith

/-- Off-window error. For $1\le k$ and $a\le k\le b$, suppose
$2\sigma_{k-1}(\mathbf{B}) \le \sigma_i(\mathbf{B})$ for $i < a$ and
$\sigma_b(\mathbf{B}) \le \sigma_{k-1}(\mathbf{B})/2$. Write $\mathbf{P}_r$ and $\mathbf{P}'_r$
for the range projectors of $\llbracket\mathbf{B}\rrbracket_r$ and its adjoint, respectively.
Let $\mathbf{P}=\mathbf{P}_k$, $\mathbf{L}=\mathbf{P}_b-\mathbf{P}_a$ and
$\mathbf{L}'=\mathbf{P}'_b-\mathbf{P}'_a$. For an orthogonal projector $\mathbf{Z}$ of
the same rank as $\mathbf{P}$ with $\|(\mathbf{I}-\mathbf{P})\mathbf{Z}\|_2\le\theta$,
$$\|(\mathbf{Z} - \mathbf{P})\mathbf{B} -
\mathbf{L}(\mathbf{Z} - \mathbf{P})\mathbf{B}\mathbf{L}'\|_{\mathsf{F}}^2 \le
\tfrac{5}{3}\,\theta^2\|\mathbf{B}\|_{\mathsf{F}}^2\,.$$
No printed source. -/
theorem frobNorm_sub_mul_mul_sq_le_sq_mul (B : Matrix m n 𝕜) {k a b : ℕ} (hk : 1 ≤ k)
    (hak : a ≤ k) (hkb : k ≤ b)
    (ha : ∀ i < a, 2 * singularValues B (k - 1) ≤ singularValues B i)
    (hb : singularValues B b ≤ singularValues B (k - 1) / 2) {Z : Matrix m m 𝕜}
    (hZ : IsStarProjection Z)
    (hrank : Z.rank = (rangeProjector (truncatedSVD B k)).rank) {θ : ℝ}
    (hgap : specNorm ((1 - rangeProjector (truncatedSVD B k)) * Z) ≤ θ) :
    frobNorm ((Z - rangeProjector (truncatedSVD B k)) * B -
        (rangeProjector (truncatedSVD B b) - rangeProjector (truncatedSVD B a)) *
          (Z - rangeProjector (truncatedSVD B k)) * B *
          (rangeProjector ((truncatedSVD B b)ᴴ) - rangeProjector ((truncatedSVD B a)ᴴ))) ^ 2 ≤
      (5 / 3 : ℝ) * (θ ^ 2 * frobNorm B ^ 2) := by
  have hZk : Z.rank ≤ k := by
    rw [hrank, rank_rangeProjector, rank_truncatedSVD]
    exact min_le_left k B.rank
  have hw := frobNorm_sub_mul_mul_sq_le_of_one_lt B hk (c := 2) (by norm_num)
    hak hkb ha hb hZ hZk
  rw [show ((2 : ℝ) ^ 2 + 1) / (2 ^ 2 - 1) = 5 / 3 by norm_num] at hw
  refine hw.trans ?_
  exact mul_le_mul_of_nonneg_left
    (frobNorm_one_sub_mul_sq_sub_le_sq_mul B hZ hrank hgap) (by norm_num)

/-- For leading orthonormal singular frames of $\mathbf{B}$ and $\mathbf{B}+\mathbf{E}$
of width $k=j+1$ and a positive gap $g=\sigma_j(\mathbf{B})-\sigma_{j+1}(\mathbf{B})$,
the excess squared Frobenius residual of the perturbed left frame over rank-$k$ truncation
is at most $(2\|\mathbf{E}\|_2/g)^2\|\mathbf{B}\|_{\mathsf{F}}^2$. The singular values
of the perturbed matrix may tie at the cutoff. No printed source. -/
theorem HasOrthonormalCols.frobNorm_one_sub_mul_sq_sub_le_of_singularGap_pos
    {B E : Matrix m n 𝕜} {j : ℕ}
    {U U' : Matrix m (Fin (j + 1)) 𝕜} {V V' : Matrix n (Fin (j + 1)) 𝕜}
    (hU : HasOrthonormalCols U) (hV : HasOrthonormalCols V) (hU' : HasOrthonormalCols U')
    (hV' : HasOrthonormalCols V')
    (hBV : B * V = U * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues B i : ℝ) : 𝕜))
    (hBU : Bᴴ * U = V * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues B i : ℝ) : 𝕜))
    (hBV' : (B + E) * V' =
      U' * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues (B + E) i : ℝ) : 𝕜))
    (hBU' : (B + E)ᴴ * U' =
      V' * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues (B + E) i : ℝ) : 𝕜))
    (hgap : 0 < singularGap B (j + 1)) :
    frobNorm ((1 - U' * U'ᴴ) * B) ^ 2 -
        frobNorm ((1 - rangeProjector (truncatedSVD B (j + 1))) * B) ^ 2 ≤
      (2 * specNorm E / singularGap B (j + 1)) ^ 2 * frobNorm B ^ 2 := by
  classical
  have hP := hU.isStarProjection_mul_conjTranspose
  have hQ := hV.isStarProjection_mul_conjTranspose
  have hZ := hU'.isStarProjection_mul_conjTranspose
  have hrank : (U * Uᴴ).rank = (U' * U'ᴴ).rank := by
    rw [← hU.rangeProjector_eq, ← hU'.rangeProjector_eq, rank_rangeProjector,
      rank_rangeProjector, hU.rank_eq, hU'.rank_eq]
  have hangle : specNorm ((1 - U' * U'ᴴ) * (U * Uᴴ)) ≤
      2 * specNorm E / singularGap B (j + 1) := by
    rw [hP.specNorm_one_sub_mul_eq_of_rank_eq hZ hrank, ← Matrix.mul_assoc,
      hU'.specNorm_mul_conjTranspose_right]
    exact (le_max_left _ _).trans
      (hU.max_specNorm_one_sub_mul_le_two_mul_specNorm_div_singularGap
        hV hU' hV' hBV hBU hBV' hBU' hgap)
  have hhead : B * (V * Vᴴ) = (U * Uᴴ) * B := by
    have hu := congrArg Matrix.conjTranspose hBU
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_diagonal_ofReal] at hu
    rw [← Matrix.mul_assoc, hBV, Matrix.mul_assoc U Uᴴ, hu, Matrix.mul_assoc]
  have htop : frobNorm ((1 - U' * U'ᴴ) * B * (V * Vᴴ)) ≤
      2 * specNorm E / singularGap B (j + 1) * frobNorm B := by
    rw [Matrix.mul_assoc, hhead, ← Matrix.mul_assoc]
    exact (frobNorm_mul_le_specNorm_mul_frobNorm _ _).trans
      (mul_le_mul_of_nonneg_right hangle (frobNorm_nonneg _))
  have hgram : Bᴴ * B * V =
      V * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues B i ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_assoc, hBV, ← Matrix.mul_assoc, hBU, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    rw [RCLike.ofReal_pow, sq]
  have htail : frobNorm ((1 - U' * U'ᴴ) * B * (1 - V * Vᴴ)) ^ 2 ≤
      frobNorm ((1 - rangeProjector (truncatedSVD B (j + 1))) * B) ^ 2 := by
    rw [Matrix.mul_assoc, Matrix.sub_mul _ (rangeProjector (truncatedSVD B (j + 1))) B,
      Matrix.one_mul, rangeProjector_truncatedSVD_mul,
      ← hV.frobNorm_sub_mul_mul_conjTranspose_sq_eq_truncatedSVD hgram,
      Matrix.mul_sub B, Matrix.mul_one, ← Matrix.mul_assoc B]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (hZ.one_sub.frobNorm_mul_le _) 2
  rw [hQ.frobNorm_sq_eq_add_mul_right, sub_le_iff_le_add, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (frobNorm_nonneg _) htop 2) htail

omit [DecidableEq m] in
/-- For leading orthonormal singular frames of $\mathbf{B}$ and $\mathbf{B}+\mathbf{E}$
of width $k=j+1$ with positive gap $g=\sigma_j(\mathbf{B})-\sigma_{j+1}(\mathbf{B})$,
take $a\le k\le b$ with singular values before $a$ at least $2\sigma_j(\mathbf{B})$
and the value at $b$ at most
$\sigma_j(\mathbf{B})/2$. The squared Frobenius error outside the two-sided window
is at most $\tfrac{5}{3}(2\|\mathbf{E}\|_2/g)^2\|\mathbf{B}\|_{\mathsf{F}}^2$.
No printed source. -/
theorem HasOrthonormalCols.frobNorm_sub_mul_mul_sq_le_of_singularGap_pos
    {B E : Matrix m n 𝕜} {j : ℕ}
    {U U' : Matrix m (Fin (j + 1)) 𝕜} {V V' : Matrix n (Fin (j + 1)) 𝕜}
    (hU : HasOrthonormalCols U) (hV : HasOrthonormalCols V) (hU' : HasOrthonormalCols U')
    (hV' : HasOrthonormalCols V')
    (hBV : B * V = U * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues B i : ℝ) : 𝕜))
    (hBU : Bᴴ * U = V * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues B i : ℝ) : 𝕜))
    (hBV' : (B + E) * V' =
      U' * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues (B + E) i : ℝ) : 𝕜))
    (hBU' : (B + E)ᴴ * U' =
      V' * Matrix.diagonal fun i : Fin (j + 1) => ((singularValues (B + E) i : ℝ) : 𝕜))
    (hgap : 0 < singularGap B (j + 1)) {a b : ℕ} (ha₁ : a ≤ j + 1) (hb₁ : j + 1 ≤ b)
    (ha : ∀ i < a, 2 * singularValues B j ≤ singularValues B i)
    (hb : singularValues B b ≤ singularValues B j / 2) :
    frobNorm ((U' * U'ᴴ - rangeProjector (truncatedSVD B (j + 1))) * B -
        (rangeProjector (truncatedSVD B b) - rangeProjector (truncatedSVD B a)) *
          (U' * U'ᴴ - rangeProjector (truncatedSVD B (j + 1))) * B *
          (rangeProjector ((truncatedSVD B b)ᴴ) - rangeProjector ((truncatedSVD B a)ᴴ))) ^ 2 ≤
      (5 / 3 : ℝ) * ((2 * specNorm E / singularGap B (j + 1)) ^ 2 * frobNorm B ^ 2) := by
  classical
  have hrank : (U' * U'ᴴ).rank ≤ j + 1 := by
    rw [← hU'.rangeProjector_eq, rank_rangeProjector, hU'.rank_eq, Fintype.card_fin]
  have hw := frobNorm_sub_mul_mul_sq_le_of_one_lt B (Nat.succ_pos j) (c := 2) (by norm_num)
    ha₁ hb₁ ha hb hU'.isStarProjection_mul_conjTranspose hrank
  rw [show ((2 : ℝ) ^ 2 + 1) / (2 ^ 2 - 1) = 5 / 3 by norm_num] at hw
  refine hw.trans ?_
  exact mul_le_mul_of_nonneg_left
    (hU.frobNorm_one_sub_mul_sq_sub_le_of_singularGap_pos hV hU' hV' hBV hBU hBV' hBU' hgap)
    (by norm_num)

end NLAlib
