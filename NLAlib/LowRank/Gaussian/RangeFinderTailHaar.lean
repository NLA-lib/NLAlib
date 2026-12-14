/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Gaussian.RangeFinderTail
public import NLAlib.RandomMatrix.Haar.Transfer

/-!
# The tail of the randomized SVD with a Haar test matrix

For an $n \times \ell$ Haar frame $\mathbf{\Omega}$ (`NLAlib.haarFrame`), the randomized SVD
$\mathsf{rsvd}(\mathbf{A}, \mathbf{\Omega})$ satisfies a refinement of the Gaussian tail
bound in [TroppWebber2023, Theorem 8.1 (RSVD1)]. The error is a function of the
range projector $\mathbf{P}_{\mathbf{A}\mathbf{\Omega}}$, whose law
is that of $\mathbf{P}_{\mathbf{A}\mathbf{G}}$ for a standard Gaussian $\mathbf{G}$ of the same
shape (`NLAlib.hasLaw_rangeProjector_mul_of_hasLaw_haarFrame`), so the Gaussian tail of
`NLAlib.LowRank.Gaussian.RangeFinderTail` transfers. Every shape: no $\ell \le n$. Real
throughout.

For a target rank $k \le \ell$ we have $d = \ell - k + 1 > 0$. The formal statements also
allow $k = \ell + 1$. Then $d=0$, Lean evaluates $tk/d$ to zero and the failure bound
is vacuous because its second term is $2\sqrt{k} \ge 2$. For $k=0$, orthogonal projection
already guarantees the error bound deterministically.

The Gram form holds for every unitarily invariant norm. The Schatten, Frobenius and spectral
bounds follow by choosing the corresponding gauges.

## Main results

* The Gram form, every unitarily invariant norm, in the namespace `NLAlib.SymmetricGauge`:
  `measureReal_matrixNorm_conjTranspose_mul_self_sub_rsvd_gt_le_of_hasLaw_haarFrame`.
* `NLAlib.measureReal_schattenNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame`,
  `NLAlib.measureReal_frobNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame` and
  `NLAlib.measureReal_specNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame` give the bounds in
  Schatten norms for $2 \le p \le \infty$, the Frobenius norm and the spectral norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace NLAlib

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {m n l : Type*} [Fintype m]
  [Fintype n] [Fintype l] {X : Ω → Matrix n l ℝ}

namespace SymmetricGauge

/-- **The tail of the randomized SVD with a Haar test matrix, Gram form**: for an $n \times \ell$
Haar frame $\mathbf{\Omega}$, $d = \ell - k + 1$, every unitarily invariant norm, $s \ge 0$ and
$t > 0$,
$$\bigl\|(\mathbf{A} - \mathsf{rsvd}(\mathbf{A}, \mathbf{\Omega}))^{\mathsf{H}}
(\mathbf{A} - \mathsf{rsvd}(\mathbf{A}, \mathbf{\Omega}))\bigr\|_{\Phi} \le
\|\mathbf{E}^{\mathsf{H}}\mathbf{E}\|_{\Phi} + \Phi(\mathbf{e}_0)\,\frac{tk}{d}\,
\bigl(\|\mathbf{E}\|_{\mathsf{F}} + s\,\sigma_k(\mathbf{A})\bigr)^2\,,\qquad
\mathbf{E} = \mathbf{A} - \llbracket\mathbf{A}\rrbracket_k\,,$$
outside probability <!-- value gaussianPinvFrobTail k d t -->
$e^{-s^2/2} + 2\sqrt{k}\,(d/(2t))^{d/2}/\Gamma(d/2 + 1)$ (the second term is
`gaussianPinvFrobTail k d t`), with $\mathbf{e}_0$ the first unit coordinate sequence: the bound
of the Gaussian statement
`measureReal_matrixNorm_conjTranspose_mul_self_sub_rsvd_gt_le_of_hasLaw_gaussianMatrix`
(in this namespace) verbatim, since the range of $\mathbf{A}\mathbf{\Omega}$ has the same law for
both (`NLAlib.hasLaw_rangeProjector_mul_of_hasLaw_haarFrame`).
[TroppWebber2023, Theorem 8.1 (RSVD1)]; there for Gaussian test matrices and squared Schatten norms,
with the noise term $(utk/d)\|\mathbf{E}\|_{\mathsf{F}}^2$ and the failure probability
$e^{-(u-2)/4} + \sqrt{\pi k}\,(t/e)^{-d/2}$. For $1 \le k \le \ell$ and $u \ge 2$, compare
at $s = \sqrt{u} - 1$ using $\sigma_k(\mathbf{A}) \le \|\mathbf{E}\|_{\mathsf{F}}$.
Result: randomized-svd-tail -/
theorem measureReal_matrixNorm_conjTranspose_mul_self_sub_rsvd_gt_le_of_hasLaw_haarFrame
    [DecidableEq l] (Φ : SymmetricGauge) (A : Matrix m n ℝ) (hX : HasLaw X (haarFrame n l) μ)
    {k d : ℕ} (hd : k + d = Fintype.card l + 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    μ.real {ω | Φ.matrixNorm ((A - truncatedSVD A k)ᴴ * (A - truncatedSVD A k)) +
        Φ (Finsupp.single 0 1) * (t * k / d) *
          (frobNorm (A - truncatedSVD A k) + s * singularValues A k) ^ 2 <
        Φ.matrixNorm ((A - rsvd A (X ω))ᴴ * (A - rsvd A (X ω)))} ≤
      Real.exp (-s ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  classical
  set c := Φ.matrixNorm ((A - truncatedSVD A k)ᴴ * (A - truncatedSVD A k)) +
    Φ (Finsupp.single 0 1) * (t * k / d) *
      (frobNorm (A - truncatedSVD A k) + s * singularValues A k) ^ 2
  have hf : Measurable fun P : Matrix m m ℝ => Φ.matrixNorm ((A - P * A)ᴴ * (A - P * A)) := by
    have h1 : Measurable fun P : Matrix m m ℝ => A - P * A :=
      measurable_const.matrix_sub (measurable_id.matrix_mul measurable_const)
    exact Φ.measurable_matrixNorm.comp
      ((Measurable.matrix_conjTranspose continuous_star.measurable h1).matrix_mul h1)
  have hS : MeasurableSet
      {P : Matrix m m ℝ | c < Φ.matrixNorm ((A - P * A)ᴴ * (A - P * A))} :=
    measurableSet_lt measurable_const hf
  have hT := hasLaw_rangeProjector_mul_of_hasLaw_haarFrame A hX
  have hg : Measurable fun G : Matrix n l ℝ => rangeProjector (A * G) :=
    measurable_rangeProjector.comp (measurable_const.matrix_mul measurable_id)
  have hG :=
    measureReal_matrixNorm_conjTranspose_mul_self_sub_rsvd_gt_le_of_hasLaw_gaussianMatrix Φ A
      (HasLaw.id (μ := gaussianMatrix n l)) hd hs ht
  calc μ.real {ω | c < Φ.matrixNorm ((A - rsvd A (X ω))ᴴ * (A - rsvd A (X ω)))}
      = μ.real ((fun ω => rangeProjector (A * X ω)) ⁻¹'
          {P : Matrix m m ℝ | c < Φ.matrixNorm ((A - P * A)ᴴ * (A - P * A))}) := rfl
    _ = (gaussianMatrix n l).real ((fun G => rangeProjector (A * G)) ⁻¹'
          {P : Matrix m m ℝ | c < Φ.matrixNorm ((A - P * A)ᴴ * (A - P * A))}) := by
        rw [← map_measureReal_apply_of_aemeasurable hT.aemeasurable hS, hT.map_eq,
          map_measureReal_apply hg hS]
    _ ≤ Real.exp (-s ^ 2 / 2) + gaussianPinvFrobTail k d t := hG

end SymmetricGauge

/-! ### The tail of the randomized SVD in the Schatten, Frobenius and spectral norms -/

open SymmetricGauge in
/-- **The tail of the randomized SVD with a Haar test matrix, Schatten norms**: for an
$n \times \ell$ Haar frame $\mathbf{\Omega}$ (`NLAlib.haarFrame`), a target rank $k$ with
$d = \ell - k + 1$ (`hd : k + d = Fintype.card l + 1`), $2 \le p \le \infty$,
$s \ge 0$ and $t > 0$,
$$\|\mathbf{A} - \mathsf{rsvd}(\mathbf{A}, \mathbf{\Omega})\|_{S_p}^2 \le
\|\mathbf{E}\|_{S_p}^2 + \frac{tk}{d}\,
\bigl(\|\mathbf{E}\|_{\mathsf{F}} + s\,\sigma_k(\mathbf{A})\bigr)^2\,,
\qquad \mathbf{E} = \mathbf{A} - \llbracket\mathbf{A}\rrbracket_k\,,$$
outside probability <!-- value gaussianPinvFrobTail k d t -->
$e^{-s^2/2} + 2\sqrt{k}\,(d/(2t))^{d/2}/\Gamma(d/2 + 1)$. Singular values are indexed from
$0$; every shape, no $\ell \le n$. The gauge `lpGauge (p / 2)` in the Haar Gram form above
(`SymmetricGauge.measureReal_matrixNorm_conjTranspose_mul_self_sub_rsvd_gt_le_of_hasLaw_haarFrame`),
at `schattenNorm_conjTranspose_mul_self`.
[TroppWebber2023, Theorem 8.1 (RSVD1)]; the Haar transfer of
`NLAlib.measureReal_schattenNorm_sub_rsvd_sq_gt_le_of_hasLaw_gaussianMatrix` through the law of the
range projector (`NLAlib.hasLaw_rangeProjector_mul_of_hasLaw_haarFrame`).
Result: randomized-svd-tail -/
theorem measureReal_schattenNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame [DecidableEq l]
    (A : Matrix m n ℝ) (hX : HasLaw X (haarFrame n l) μ) {k d : ℕ}
    (hd : k + d = Fintype.card l + 1) {p : ℝ≥0∞} (hp : 2 ≤ p) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) :
    μ.real {ω | schattenNorm p (A - truncatedSVD A k) ^ 2 + t * k / d *
        (frobNorm (A - truncatedSVD A k) + s * singularValues A k) ^ 2 <
        schattenNorm p (A - rsvd A (X ω)) ^ 2} ≤
      Real.exp (-s ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  have hq : 1 ≤ p / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
    exact hp
  have hq0 : p / 2 ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have h2 : 2 * (p / 2) = p := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have := Fact.mk hq
  have h :=
    measureReal_matrixNorm_conjTranspose_mul_self_sub_rsvd_gt_le_of_hasLaw_haarFrame
      (lpGauge (p / 2)) A hX hd hs ht
  simpa only [lpGauge_matrixNorm, schattenNorm_conjTranspose_mul_self hq0, h2,
    lpGauge_apply_single_zero, one_mul] using h

/-- **The tail of the randomized SVD with a Haar test matrix, Frobenius norm**: for an
$n \times \ell$ Haar frame $\mathbf{\Omega}$, a target rank $k$ with $d = \ell - k + 1$
(`hd : k + d = Fintype.card l + 1`), $s \ge 0$ and $t > 0$,
$$\|\mathbf{A} - \mathsf{rsvd}(\mathbf{A}, \mathbf{\Omega})\|_{\mathsf{F}}^2 \le
\|\mathbf{E}\|_{\mathsf{F}}^2 + \frac{tk}{d}\,
\bigl(\|\mathbf{E}\|_{\mathsf{F}} + s\,\sigma_k(\mathbf{A})\bigr)^2\,,
\qquad \mathbf{E} = \mathbf{A} - \llbracket\mathbf{A}\rrbracket_k\,,$$
outside probability <!-- value gaussianPinvFrobTail k d t -->
$e^{-s^2/2} + 2\sqrt{k}\,(d/(2t))^{d/2}/\Gamma(d/2 + 1)$: the Schatten statement at
$p = 2$ (`schattenNorm_two`). Every shape, no $\ell \le n$.
[TroppWebber2023, Theorem 8.1 (RSVD1)]; the Haar transfer of
`NLAlib.measureReal_frobNorm_sub_rsvd_sq_gt_le_of_hasLaw_gaussianMatrix`.
Result: randomized-svd-tail -/
theorem measureReal_frobNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame [DecidableEq l]
    (A : Matrix m n ℝ) (hX : HasLaw X (haarFrame n l) μ) {k d : ℕ}
    (hd : k + d = Fintype.card l + 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    μ.real {ω | frobNorm (A - truncatedSVD A k) ^ 2 + t * k / d *
        (frobNorm (A - truncatedSVD A k) + s * singularValues A k) ^ 2 <
        frobNorm (A - rsvd A (X ω)) ^ 2} ≤
      Real.exp (-s ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  have h := measureReal_schattenNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame A hX hd le_rfl hs ht
  simpa only [schattenNorm_two] using h

/-- **The tail of the randomized SVD with a Haar test matrix, spectral norm**: for an
$n \times \ell$ Haar frame $\mathbf{\Omega}$, a target rank $k$ with $d = \ell - k + 1$
(`hd : k + d = Fintype.card l + 1`), $s \ge 0$ and $t > 0$,
$$\|\mathbf{A} - \mathsf{rsvd}(\mathbf{A}, \mathbf{\Omega})\|_2^2 \le
\sigma_k(\mathbf{A})^2 + \frac{tk}{d}\,
\bigl(\|\mathbf{E}\|_{\mathsf{F}} + s\,\sigma_k(\mathbf{A})\bigr)^2\,,
\qquad \mathbf{E} = \mathbf{A} - \llbracket\mathbf{A}\rrbracket_k\,,$$
outside probability <!-- value gaussianPinvFrobTail k d t -->
$e^{-s^2/2} + 2\sqrt{k}\,(d/(2t))^{d/2}/\Gamma(d/2 + 1)$. Singular values are indexed from
$0$, so $\sigma_k(\mathbf{A})$ is the first one not captured. The Schatten statement at
$p = \infty$ (`schattenNorm_top`, `specNorm_sub_truncatedSVD`). Every shape, no
$\ell \le n$.
[TroppWebber2023, Theorem 8.1 (RSVD1)]; the Haar transfer of
`NLAlib.measureReal_specNorm_sub_rsvd_sq_gt_le_of_hasLaw_gaussianMatrix`.
Result: randomized-svd-tail -/
theorem measureReal_specNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame [DecidableEq l]
    (A : Matrix m n ℝ) (hX : HasLaw X (haarFrame n l) μ) {k d : ℕ}
    (hd : k + d = Fintype.card l + 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    μ.real {ω | singularValues A k ^ 2 + t * k / d *
        (frobNorm (A - truncatedSVD A k) + s * singularValues A k) ^ 2 <
        specNorm (A - rsvd A (X ω)) ^ 2} ≤
      Real.exp (-s ^ 2 / 2) + gaussianPinvFrobTail k d t := by
  have h := measureReal_schattenNorm_sub_rsvd_sq_gt_le_of_hasLaw_haarFrame A hX hd le_top hs ht
  simpa only [schattenNorm_top, specNorm_sub_truncatedSVD] using h

end NLAlib
