/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor

/-!
# Selecting the spectral subdivision schedule

Exact rational preprocessing of tolerance and failure requests for the Ops implementation.
The dyadic selectors implement the parameter choices of [Colbrook2026, Section 5.4].
The arithmetic model and precision used by the matrix kernels are supplied at execution.

## Main results

* `NLAlib.SpectralSubdivision.schedule?` computes the two caps and two parameter words.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

/-- Runtime dimensions and scalar parameters for spectral subdivision at a given order. -/
structure Schedule where
  /-- Maximum number of alternating grid cuts along a branch. -/
  depth : ℕ
  /-- Inverse-Newton iterations per cut. -/
  steps : ℕ
  /-- Amplitude before division by the square root of the matrix order. -/
  amplitude : ℚ
  /-- Spacing multiplied by each uniform offset in the root square. -/
  spacing : ℚ
  deriving Repr, DecidableEq

namespace schedule?

/-- The smallest nonnegative exponent whose power of two covers the positive argument. -/
def ceilLog (x : ℚ) : ℕ := Nat.clog 2 x.ceil.toNat
/-- A dyadic request given its nonnegative precision exponent. -/
def dyadic (k : ℕ) : ℚ := 1 / 2 ^ k
/-- The smallest natural number whose square covers the argument. -/
def ceilSqrt (k : ℕ) : ℕ :=
  let s := Nat.sqrt k
  if s * s = k then s else s + 1

end schedule?

open schedule? in
/-- Exact subdivision parameters for the rounded dyadic requests. -/
def scheduleOfBits (n δBits pBits : ℕ) : Schedule :=
  let δ := dyadic δBits
  let β := dyadic pBits / 8
  let order : ℚ := n
  let width := ceilSqrt (max 19 (ceilLog (8 * order ^ 3 / β)))
  let gaussianSize := order * width
  let γ := δ * dyadic (ceilLog (16 * gaussianSize))
  let t : ℚ := 2 ^ ((ceilLog (9 * order ^ 3 / (γ ^ 2 * β)) + 1) / 2)
  let gap := dyadic ((ceilLog (576 * t ^ 8 * order ^ 8 / (β * γ ^ 8)) + 5) / 6)
  let H := ceilLog (64 / gap)
  let depth : ℕ := 2 * H
  let spacing := 8 * dyadic H
  let K := 9 * order * t
  let margin := spacing * β / (8 * order)
  let σ : ℚ := (ceilSqrt (n * 2 ^ 128) : ℚ) / 2 ^ 64
  let μ := min (δ / 12) (min (gap / (192 * σ * t)) (margin / (12 * t)))
  let d := min (μ / depth) (margin / (16 * order * K))
  let s := dyadic ((ceilLog (order ^ 3 / β) + 1) / 2)
  let τ := min (1 / (16 * order)) (s * d / (256 * gaussianSize))
  let steps := ceilLog (162 / margin * ceilLog (8 * K / τ))
  ⟨depth, steps, γ, spacing⟩

/-- Select the level and Newton budgets and the perturbation and grid scales for positive
order and rational tolerance and failure requests strictly between zero and one half.
The requests are rounded down to powers of two. The caps pertain to the fixed Ops tree.
[Colbrook2026, Section 5.4]. -/
def schedule? (n : ℕ) (δ p : ℚ) : Option Schedule :=
  if 0 < n ∧ 0 < δ ∧ δ < 1/2 ∧ 0 < p ∧ p < 1/2 then
    some (scheduleOfBits n (schedule?.ceilLog (1 / δ)) (schedule?.ceilLog (1 / p)))
  else none

/-- Conservative caps and dyadic scales for the end-to-end subdivision analysis. For
positive order and requests strictly between zero and one half, let $b$ be the ceiling
of the base-two logarithm of $64n/(δp)$. Each coordinate is bisected $102b$ times.
The constants allow for the Gaussian gap tail and a rounded triangular solve at each
Newton update. [Colbrook2026, Sections 5–9], with a more conservative schedule. -/
def conservativeSchedule (n : ℕ) (δ p : ℚ) : Schedule :=
  let b := schedule?.ceilLog (64 * n / (δ * p))
  ⟨204 * b, 110 * b, schedule?.dyadic (4 * b), 8 * schedule?.dyadic (102 * b)⟩

end NLAlib.SpectralSubdivision
