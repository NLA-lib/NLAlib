/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.LU.Certification
public import NLAlib.Matrix.Factorizations.LU.ZeroPivot

/-!
# Declared stored-entry LU problem with zero pivots whose active column vanishes

The certificate `NLAlib.LU.Certification.algorithm_checked` admits only matrices with nonzero
canonical elimination pivots, so it says nothing about a singular input. The program, its work
and its scratch are the same here; only the admitted set changes, to
`NLAlib.IsZeroPivotCompatible`. Every admitted matrix — including every singular one whose zero
pivots have zeros below them, and the all-ones matrix of order two — is factored by the fixed
program, and the decoded outputs are its canonical factors, which satisfy `NLAlib.IsLU`.

The accounting is inherited unchanged from `NLAlib.LU.Certification.work` and
`NLAlib.LU.Certification.scratch`: the instruction polynomial $22n^3+141n^2+241n+46$, the
additional scratch $n^2+2n+3$, and the three caller buffers of
`NLAlib.LU.Certification.bytes_inputs`.

## Main definitions

* `NLAlib.LU.Certification.zeroPivotInputs`: the zero-compatible matrix-only domain.
* `NLAlib.LU.Certification.zeroPivotSpecification`: the same program and budgets, with
  `NLAlib.LU.factorSpecZeroPivot` as its specification.

## Main results

* `NLAlib.LU.Certification.zeroPivot_checked`: the full construction, at every order.
* `NLAlib.LU.Certification.isLU_of_zeroPivotSpec_post`: the reported factors are the canonical
  `NLAlib.IsLU` factors of the input, for a singular input as well.
* `NLAlib.LU.Certification.zeroPivot_accepts_onesTwo`: the all-ones matrix of order two is an
  admitted input.
-/

@[expose] public section

namespace NLAlib.LU.Certification

open Ops

/-- Every real square matrix whose canonical zero pivots have zeros below them, with two blank
square output buffers: the admitted set of `NLAlib.IsZeroPivotCompatible`, which contains every
matrix with no zero pivot and every matrix whose only zero pivot is the last. The identity
witnesses that the set is inhabited at every order. -/
def zeroPivotInputs : Inputs ℝ 1 3 :=
  DenseFactorization.matrixInputs [fun n => n * n, fun n => n * n]
    (fun _ A => IsZeroPivotCompatible A)
    (fun n => ⟨1, fun j _ _ hzero => absurd hzero (ne_of_gt
      ((Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).gaussState_apply_self_pos
        j))⟩)

/-- The zero-compatible matrix-only domain, matched to the actual routine interface. -/
def zeroPivotDomain :
    (factor (Op := ScalarIndex.Operation) (Tst := ScalarIndex.Queries)).Domain ℝ 1 3 where
  toInputs := zeroPivotInputs
  fits := by
    domain_fits
    all_goals simp [zeroPivotInputs, DenseFactorization.matrixInputs, Codec.matrix,
      EntryCodec.scalar]

/-- The problem derived from its source and blank output slots, with no unstored data. -/
abbrev zeroPivotProblem : Problem ℝ 1 3 := zeroPivotDomain.problem

/-- Joint local scalar and query contracts on the same real-word machine. -/
noncomputable def zeroPivotModel (M : Machine ℝ) :
    AccessModel ScalarIndex.Operation ScalarIndex.Queries zeroPivotProblem :=
  ScalarIndex.model zeroPivotProblem M id

/-- The source block read by the routine, supplied by the domain's matrix codec. -/
def zeroPivotInputBlocks (d : Fin 1 → ℕ) (x : zeroPivotProblem.Input d) : List (List ℝ) :=
  zeroPivotDomain.blocks d x.val.1

/-- Every admitted input is charged for its source and both blank square outputs.
The admitted set does not enter the accounting. -/
theorem bytes_zeroPivotDomain (d : Fin 1 → ℕ) : zeroPivotDomain.bytes d = 3 * d 0 * d 0 :=
  bytes_inputs d

/-- The source uses the declared column-major matrix codec; the blank factors contribute no
input words to the routine. -/
theorem blocks_zeroPivotDomain (d : Fin 1 → ℕ) (A : zeroPivotDomain.In d) :
    zeroPivotDomain.blocks d A = [(EntryCodec.scalar ℝ).packFinMatrix A] := rfl

/-- Reported canonical factors, the complete off-output source and shape frame, and the closed
work, span and memory bounds of the fixed real-word LU program. -/
noncomputable def zeroPivotSpecification (M : Machine ℝ) :
    Specification ScalarIndex.Operation ScalarIndex.Queries zeroPivotProblem :=
  (factor (Op := ScalarIndex.Operation) (Tst := ScalarIndex.Queries)).framedSpecification
    (fun _ _ => factorSpecZeroPivot id) (zeroPivotModel M).resources zeroPivotInputBlocks
    zeroPivotDomain.bytes work scratch

/-- The actual scalar LU routine certifies the zero-compatible problem. Success is proved from
the local scalar laws, exactness of the machine and the input's zero-pivot compatibility, rather
than assumed for a computed trace. -/
noncomputable def zeroPivotAlgorithm (M : Machine ℝ) (hM : ExactModel id M) :
    Algorithm (zeroPivotModel M) (zeroPivotSpecification M) := by
  apply zeroPivotDomain.certifyFramed (fun _ _ => factorSpecZeroPivot id) work scratch
  · intro d hd X I hI
    obtain ⟨hs, _, hc, _⟩ := ScalarIndex.laws hI
    exact factor_meets_zeroPivot hs hc hM
  · intro d hd A hA τ
    rw [blocks_zeroPivotDomain]
    change Matrix (Fin (d 0)) (Fin (d 0)) ℝ at A
    change IsZeroPivotCompatible A at hA
    change IsZeroPivotCompatible
      (decodeMatrix id (d 0) (d 0) ((EntryCodec.scalar ℝ).packFinMatrix A))
    unfold decodeMatrix
    rw [EntryCodec.matrix_packFinMatrix]
    simpa only [Matrix.map_id] using hA
  · intro d hd
    exact staticPeak_program_le d
  · intro o d
    exact le_rfl
  · intro k d
    exact le_rfl
  · intro q d
    exact le_rfl
  · intro d hd
    exact (eval_countPoly_program d).le

/-- The fixed scalar LU program, certified on the zero-compatible domain: at every order,
including zero, every real matrix whose canonical zero pivots have zeros below them is factored
under every admitted local interpreter and tape, and the decoded outputs are its canonical
lower and upper factors. The work, span and memory bounds are those of
`NLAlib.LU.Certification` — the same program, the same closed cubic and the same scratch — and
no execution or hardware-performance hypothesis is supplied. -/
theorem zeroPivot_checked (M : Machine ℝ) (hM : ExactModel id M) :
    zeroPivotDomain.ExecutionGuarantees (zeroPivotAlgorithm M hM) :=
  zeroPivotDomain.executionGuarantees _

/-- The postcondition identifies the two decoded blocks as canonical factors.
Zero-pivot compatibility then gives the mathematical LU factorization. -/
theorem isLU_of_zeroPivotSpec_post {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : IsZeroPivotCompatible A) (τ : Tape ℝ) (ls us : List ℝ)
    (hpost : (factorSpecZeroPivot id).post [N] τ
      [(EntryCodec.scalar ℝ).packFinMatrix A] [ls, us]) :
    IsLU A (decodeMatrix id N N ls) (decodeMatrix id N N us) := by
  have hp : decodeMatrix id N N ls = luLower A ∧
      decodeMatrix id N N us = luUpper A := by
    simpa [factorSpecZeroPivot, factorSpec, decodeMatrix, EntryCodec.matrix_packFinMatrix]
      using hpost
  rw [hp.1, hp.2]
  exact hA.isLU

/-- The singular all-ones matrix of order two is an admitted input of this problem, while it is
not admitted by the nonzero-pivot domain of `NLAlib.LU.Certification`. -/
theorem zeroPivot_accepts_onesTwo : zeroPivotInputs.accepts (fun _ => 2) onesTwo :=
  isZeroPivotCompatible_onesTwo

/-- The original domain excludes this same singular matrix. -/
theorem not_accepts_onesTwo : ¬ inputs.accepts (fun _ => 2) onesTwo :=
  fun h => not_forall_gaussState_onesTwo_ne_zero fun i => h i

end NLAlib.LU.Certification
