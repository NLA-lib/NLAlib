/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.Cholesky.InPlace
public import NLAlib.Ops.Blas.MatrixCopy
public import NLAlib.Ops.Logic.ViewBlock
public import NLAlib.Ops.Logic.MatrixView

/-!
# Cholesky on a matrix view with leading dimension

The logical square is packed into scoped scratch, factored by the existing scalar routine,
then scattered back. Only the logical matrix entries are writable; padding in a parent
matrix is preserved by the rectangular-copy interface. The numerical specification is the
existing packed Cholesky specification, with no replacement factor predicate.

## LAPACK correspondence

The leading dimension and in-place logical view follow `DPOTRF`/`DPOTF2` storage. This
adapter still reads a complete symmetric matrix and writes upper-zero words. LAPACK's lower
variant references only the lower triangle and preserves the strictly upper triangle. The
adapter allocates packing and residual scratch and has no `INFO` output; positive
definiteness is an input hypothesis, not a computed success code.
The empty logical view permits a zero leading dimension, unlike LAPACK's minimum of one.
<https://raw.githubusercontent.com/Reference-LAPACK/lapack/v3.12.1/SRC/dpotf2.f>

## Main results

* `NLAlib.Cholesky.rightLookingStrided_meets`: exact Cholesky on the declared logical view.
-/

@[expose] public section

namespace NLAlib.Cholesky

open Ops

variable {K Op Tst : Type} [Has ScalarOp Op]

/-- Factor a square column-major view with leading dimension `ld`, preserving its padding.
The actual scalar copies pack and scatter logical entries; the factorization is the existing
copied-residual routine. Caller offsets and disjoint parent-matrix windows are supported.
Unlike lower `DPOTRF`, this interface reads the full logical matrix and writes upper zeros. -/
def rightLookingStrided : Routine Op Tst :=
  routine% [n, ld] (A : n × n every ld) → (A) by blocks {
    let packed ← alloc (n * n);
    run copyMatrixRoutine [n, n, ld, n] (A, packed);
    run rightLookingInPlace [n] (packed);
    run copyMatrixRoutine [n, n, n, ld] (packed, A)
  }

variable [Inhabited K]

/-- The declared leading dimension separates columns. The logical input and output words
have exactly the existing packed Cholesky precondition and postcondition, including the
canonical factor, Gram identity and literal upper zeros. Empty logical matrices are admitted. -/
def rightLookingStridedSpec (M : Machine K) (dec : K → ℝ) : Routine.Spec K where
  pre d τ xs := d.getD 0 0 ≤ d.getD 1 0 ∧ (rightLookingSpec M dec).pre [d.getD 0 0] τ xs
  post d := (rightLookingSpec M dec).post [d.getD 0 0]

/-- Packing, exact scalar Cholesky and scattering terminate on a positive-definite logical
matrix with valid live view and sufficient leading dimension. Only the view entries change;
padding, other parent-matrix entries and the tape position are preserved, and scratch is
released. This is a routine judgment, not a finite-range or native LAPACK equivalence claim. -/
theorem rightLookingStrided_meets {M : Machine K} {I : Interp Op Tst K} {dec : K → ℝ}
    (hI : IsScalar M I) (hM : ExactModel dec M) :
    (rightLookingStrided (Op := Op) (Tst := Tst)).Meets I
      (rightLookingStridedSpec M dec) := by
  routine_intro [n, ld] (A) reads (as)
  obtain ⟨hld, hA⟩ := hpre
  change Writes .total I τ _ (Env.frame [n, ld] [A, A])
    (Fp.views [A] [⟨n, some (n, ld)⟩]) _ m
  alloc as packed
  change s_packed.length = m.store.length + 1 at hlen_packed
  have hpackedSize : s_packed.len packed = n * n := hsizes_packed 0 (by simp)
  have hpackedLive : packed < s_packed.length := by dsimp [packed]; omega
  have hsourceLive : A.1 < s_packed.length := by omega
  have hAP : A.1 ≠ packed := by dsimp [packed]; omega
  have hsource : s_packed.readView A.1 A.2 ⟨n, some (n, ld)⟩ = some as :=
    hbelow_packed.readView_of (hlive A (by simp)) has
  call (copyMatrixRoutine_meets hI) [n, n, ld, n] (A, (packed, 0))
    as m₁ hfr₁ hpos₁ (ps) hcopy
  case' hr =>
    change (⟨s_packed, m.pos⟩ : Mem K).readViews [A] [⟨n, some (n, ld)⟩] = some [as]
    exact Mem.readViews_of_cons hsource rfl
  case' hpre => exact fun _ => Nat.le_refl n
  case' hroom =>
    change (⟨n, some (n, n)⟩ : View).Fits 0 (s_packed.len packed) ∧ True
    refine ⟨?_, trivial⟩
    change ∀ i < n * n, 0 + (⟨n, some (n, n)⟩ : View).offset i < s_packed.len packed
    simpa only [View.offset_packedMatrix, Nat.zero_add, hpackedSize] using
      (fun (i : ℕ) (hi : i < n * n) => hi)
  have hcopy' : ps = as := hcopy
  have hpacked : m₁.store.readBlock packed 0 (n * n) = some ps := by
    simpa only [Store.readView_packedMatrix] using hps
  call (rightLookingInPlace_meets hI hM) [n] ((packed, 0))
    as m₂ hfr₂ hpos₂ (ls) hfactor
  case' hpre =>
    change (decodeMatrix dec n n ps).PosDef
    rw [hcopy']
    exact hA
  have hlsView : m₂.store.readView packed 0 ⟨n, some (n, n)⟩ = some ls := by
    simpa only [Store.readView_packedMatrix] using hls
  call (copyMatrixRoutine_meets hI) [n, n, n, ld] ((packed, 0), A)
    as m₃ hfr₃ hpos₃ (ys) hscatter
  case' hr =>
    change m₂.readViews [(packed, 0)] [⟨n, some (n, n)⟩] = some [ls]
    exact Mem.readViews_of_cons hlsView rfl
  case' hpre => exact fun _ => hld
  obtain rfl : ys = ls := hscatter
  rintro s₂ hs₂ hB
  refine ⟨by change m₃.pos = m.pos; omega, [ys], Mem.readViews_of_cons
    (hB.readView_of (hlive A (by simp)) hys) rfl, ?_⟩
  change (rightLookingSpec M dec).post [n] (τ.shift m.pos) [as] [ys]
  simpa only [rightLookingSpec, hcopy'] using hfactor

end NLAlib.Cholesky
