/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Functions.ResolventContour

/-!
# Resolvent gain in the right half-plane

A gain bound $K$ controls the resolvent on every circle of centre $c$ and radius
$r < \operatorname{Re} c$. Each point $z$ on the circle satisfies
$\operatorname{Re} z \ge \operatorname{Re} c - r > 0$, so
$$\|(z\mathbf{I}-\mathbf{A})^{-1}\|_2 \le \frac{K}{\operatorname{Re} c - r}.$$
This pointwise estimate requires no spectral enclosure. In positive dimension, a finite
gain rules out an eigenvalue inside such a circle because the resolvent norm diverges
as a nonspectral point approaches the eigenvalue.

## Main definitions

* `NLAlib.HasResolventGain`: a gain bound for the resolvent on the right half-plane.

## Main results

* `NLAlib.specNorm_matrixResolvent_le_of_resolventGain` bounds the resolvent on the circle.
-/

@[expose] public section

open Metric

namespace NLAlib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **resolvent gain** of a complex square matrix on the open right half-plane: `K` is an
upper bound for $\operatorname{Re} z\,\|(z\mathbf{I} - \mathbf{A})^{-1}\|_2$ at every point with
positive real part. See [TrefethenEmbree2005, §18] for the Kreiss matrix theorem.
Here the bound is imposed pointwise. -/
def HasResolventGain (A : Matrix n n ℂ) (K : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.re → specNorm (matrixResolvent A z) ≤ K / z.re

/-- A point of a circle has real part within the radius of the centre's real part. -/
theorem abs_re_sub_le_of_mem_sphere {z c : ℂ} {r : ℝ} (hz : z ∈ sphere c r) :
    |z.re - c.re| ≤ r := by
  have h1 : dist z c = r := by simpa only [mem_sphere] using hz
  have h2 : (z - c).re ≤ ‖z - c‖ := Complex.re_le_norm _
  have h3 : (c - z).re ≤ ‖c - z‖ := Complex.re_le_norm _
  rw [Complex.dist_eq] at h1
  rw [Complex.sub_re, h1] at h2
  rw [Complex.sub_re, norm_sub_rev, h1] at h3
  rw [abs_le]
  constructor <;> linarith

/-- If a complex matrix has resolvent gain bounded by $K$ and $r < \operatorname{Re} c$, then
the resolvent at every point of the circle of centre $c$ and radius $r$ has operator norm
at most $K/(\operatorname{Re} c-r)$. -/
theorem specNorm_matrixResolvent_le_of_resolventGain {A : Matrix n n ℂ} {K : ℝ}
    (hK : HasResolventGain A K) {c : ℂ} {r : ℝ} (hcr : r < c.re) :
    ∀ z ∈ sphere c r, specNorm (matrixResolvent A z) ≤ K / (c.re - r) := by
  have hK0 : 0 ≤ K := (specNorm_nonneg _).trans (by simpa using hK 1 one_pos)
  intro z hz
  have hre : |z.re - c.re| ≤ r := abs_re_sub_le_of_mem_sphere hz
  have hpos : 0 < z.re := by
    have := (abs_le.mp hre).1
    linarith
  have hle : c.re - r ≤ z.re := by
    have := (abs_le.mp hre).1
    linarith
  refine (hK z hpos).trans ?_
  exact div_le_div_of_nonneg_left hK0 (by linarith) hle

end NLAlib
