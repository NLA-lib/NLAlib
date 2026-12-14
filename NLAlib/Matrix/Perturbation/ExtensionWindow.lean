/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Perturbation.BasisExtension

/-!
# The extension window as an explicit inequality

`NLAlib.ExtensionWindow η₀ μ b Q` is the antecedent of the two informative fields of
`NLAlib.IsBasisExtensionErr`, `residual` and `column`; it says
$\sqrt{\|\mathbf{D}\|_{\mathsf{F}}^2 + 3b\mu^2} \le \eta_0$ for the Gram defect
$\mathbf{D}$ of the basis on its support. This file unwraps the square root once, so that a
contract can be discharged from a budget on $\|\mathbf{D}\|_{\mathsf{F}}$ alone:
`NLAlib.extensionWindow_iff_sq` is the equivalence with the squared inequality
$\|\mathbf{D}\|_{\mathsf{F}}^2 + 3b\mu^2 \le \eta_0^2$ for $\eta_0 \ge 0$,
`NLAlib.extensionWindow_of_frob_le` takes a norm budget and a slack, and the two consumption
lemmas apply the fields of the rounded contract at a window that has been derived this way.

`NLAlib.Matrix.Factorizations.CGS2.ExtensionWindowRegime` supplies the parameter $\mu$ of the
two-pass scheme and a regime in which the inequality holds.

## Main results

* `NLAlib.extensionWindow_iff_sq`: the window as a squared inequality.
* `NLAlib.ExtensionWindow.sq_le`, `NLAlib.extensionWindow_of_sq_le`: the two directions.
* `NLAlib.extensionWindow_of_frob_le`: a Frobenius budget and a slack imply the window.
* `NLAlib.IsBasisExtensionErr.frobNorm_sub_mul_sub_mul_le_of_extensionWindow`,
  `NLAlib.IsBasisExtensionErr.column_of_window`: the two fields, consumed.
-/

@[expose] public section

open scoped Matrix

namespace NLAlib

variable {n k b : ℕ} {Q : Matrix (Fin n) (Fin k) ℝ} {W Q' : Matrix (Fin n) (Fin b) ℝ}
  {H : Matrix (Fin k) (Fin b) ℝ} {R : Matrix (Fin b) (Fin b) ℝ} {η₀ μ ε : ℝ}

/-- The window, unwrapped. For $\eta_0 \ge 0$ the extension window is exactly the squared
inequality on the Gram defect on the support and the $b$ new columns,
$\|\mathbf{D}\|_{\mathsf{F}}^2 + 3b\mu^2 \le \eta_0^2$. -/
theorem extensionWindow_iff_sq (hη : 0 ≤ η₀) :
    ExtensionWindow η₀ μ b Q ↔
      frobNorm (gramDefect Q) ^ 2 + 3 * (b : ℝ) * μ ^ 2 ≤ η₀ ^ 2 :=
  Real.sqrt_le_left hη

/-- The extension window gives its squared form. -/
theorem ExtensionWindow.sq_le (h : ExtensionWindow η₀ μ b Q) :
    frobNorm (gramDefect Q) ^ 2 + 3 * (b : ℝ) * μ ^ 2 ≤ η₀ ^ 2 :=
  (extensionWindow_iff_sq ((Real.sqrt_nonneg _).trans h)).mp h

/-- The explicit sufficient condition for the window: a residual budget in squared form,
$\|\mathbf{D}\|_{\mathsf{F}}^2 + 3b\mu^2 \le \eta_0^2$, together with $\eta_0 \ge 0$.
Everything the window is used for follows from this. -/
theorem extensionWindow_of_sq_le (hη : 0 ≤ η₀)
    (h : frobNorm (gramDefect Q) ^ 2 + 3 * (b : ℝ) * μ ^ 2 ≤ η₀ ^ 2) :
    ExtensionWindow η₀ μ b Q :=
  (extensionWindow_iff_sq hη).mpr h

/-- A Frobenius budget and a slack. If the Gram defect on the support is within `d` in the
Frobenius norm and $d^2+3b\mu^2\le\eta_0^2$, then the window holds. The term
$3b\mu^2$ reserves part of the squared budget for newly computed columns. -/
theorem extensionWindow_of_frob_le (hη : 0 ≤ η₀) {d : ℝ}
    (hd : frobNorm (gramDefect Q) ≤ d) (h : d ^ 2 + 3 * (b : ℝ) * μ ^ 2 ≤ η₀ ^ 2) :
    ExtensionWindow η₀ μ b Q := by
  refine extensionWindow_of_sq_le hη ?_
  have h1 : frobNorm (gramDefect Q) ^ 2 ≤ d ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) hd 2
  linarith

namespace IsBasisExtensionErr

/-- The residual field, consumed. At a window that has been derived, the rounded contract's
backward error is unconditional:
$\|\mathbf{W} - \mathbf{Q}\mathbf{H} - \mathbf{Q}'\mathbf{R}\|_{\mathsf{F}} \le
\varepsilon\|\mathbf{W}\|_{\mathsf{F}}$. -/
theorem frobNorm_sub_mul_sub_mul_le_of_extensionWindow (hE : IsBasisExtensionErr η₀ μ ε Q W Q' H R)
    (hW : ExtensionWindow η₀ μ b Q) :
    frobNorm (W - Q * H - Q' * R) ≤ ε * frobNorm W :=
  hE.residual hW

/-- The column field, consumed. At a window that has been derived, every new column is zero
or nearly normalized and nearly orthogonal to the old basis and to the earlier new columns. -/
theorem column_of_window (hE : IsBasisExtensionErr η₀ μ ε Q W Q' H R)
    (hW : ExtensionWindow η₀ μ b Q) (c : Fin b) :
    Q'.col c = 0 ∨
      (|‖WithLp.toLp 2 (Q'.col c)‖ ^ 2 - 1| ≤ μ ∧
        ‖WithLp.toLp 2 (Qᴴ *ᵥ Q'.col c)‖ ^ 2 +
          ∑ c' ∈ Finset.Iio c, (Q'.col c' ⬝ᵥ Q'.col c) ^ 2 ≤ μ ^ 2) :=
  by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hE.column hW c

end IsBasisExtensionErr

end NLAlib
