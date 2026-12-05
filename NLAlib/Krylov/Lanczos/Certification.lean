/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Krylov.Lanczos.Rounded.Models
public import NLAlib.Ops.Profiles.StandardOracles
public import NLAlib.Krylov.Lanczos.Rounded.Solve

/-!
# Canonical resource certification of ordinary Lanczos

The fixed ordinary Lanczos tree has a total certificate for explicitly supplied right-hand-side,
basis and coefficient buffers. A declared standard operation model provides jointly realized
primitive contracts. The certificate accounts for every primitive, query and structural
instruction on the same successful execution that returns the packed numerical output.

The full size-only count is the syntactic static manifest of the fixed instrumented tree.
Its original-operation projection is the existing explicit Lanczos operation budget. Work and
sequential span apply the declared weights to this full manifest. Resident memory includes
all supplied output capacity as well as the input, with scoped and primitive scratch added.
All payload units are abstract cells; backend operator storage requires its own accounting.

## Main results

* `NLAlib.Krylov.Lanczos.Certification.algorithm`: canonical total standard-model certificate.
* `NLAlib.Krylov.Lanczos.Certification.original_staticBudget`: explicit primitive projection.
* `NLAlib.Krylov.Lanczos.Certification.initialBytes_problem`: complete supplied payload.
-/

@[expose] public section

namespace NLAlib.Krylov.Lanczos.Certification

open Ops
open scoped Matrix

variable {K : Type} [Inhabited K]

/-- The admitted inputs of Lanczos: at the sizes of `domain`, every right-hand side, a vector of
`d 0` words held by the first operand; the basis and the coefficients are blank. The size-only
domain can express reduction applicability and precision caps without a restriction on the
right-hand side. The matrix is not stored: it is a parameter of the model. -/
def inputs (domain : (Fin 2 → ℕ) → Prop) (admitted : ∃ d, domain d) :
    (solveRoutine (Op := Standard.Operation) (Tst := CmpTst)).Domain K 2 3 where
  valid := domain
  In d := Fin (d 0) → K
  accepts _ _ := True
  slot d := ![.stored (Codec.vector (d 0)) id, .blank ((d 1 + 1) * d 0), .blank (2 * d 1 + 2)]
  fits := by domain_fits
  faithful d x y _ h := (Codec.vector (d 0)).encode_injective (by
    have h0 := h 0
    simpa only [Slot.input, Matrix.cons_val_zero, Option.some.injEq, id] using h0)
  admitted := admitted
  inhabited _ _ := ⟨fun _ => default, trivial⟩

/-- The right-hand side, and blank basis and coefficients: the problem of Lanczos. -/
abbrev problem (domain : (Fin 2 → ℕ) → Prop) (admitted : ∃ d, domain d) : Problem K 2 3 :=
  (inputs (K := K) domain admitted).problem

variable {domain : (Fin 2 → ℕ) → Prop} {admitted : ∃ d, domain d}

/-- The input and all output capacity count toward resident modeled payload, regardless of
whether early breakdown leaves some output slots zero. -/
theorem initialBytes_problem (d : Fin 2 → ℕ)
    (x : (problem (K := K) domain admitted).Input d) :
    (problem (K := K) domain admitted).initialBytes d x =
      d 0 + (d 1 + 1) * d 0 + (2 * d 1 + 2) := by
  refine ((inputs (K := K) domain admitted).initialBytes_eq x).trans ?_
  simp [inputs, Slot.len, Codec.vector, List.ofFn_succ]
  ring

/-- One fixed tree, with only its dimension and cap supplied by the canonical environment. -/
def program : Program Standard.Operation CmpTst 2 3 := solveRoutine.close 2 3

/-- The canonical size environment is precisely the public Lanczos buffer interface. -/
theorem environment_eq (d : Fin 2 → ℕ) :
    Program.environment (b := 3) d = Env.frame [d 0, d 1] [(0, 0), (1, 0), (2, 0)] := by
  rfl

/-- The complete instruction budget is computed syntactically before any input is executed.
It includes index expressions, addressing, allocations, control and all primitive/query calls. -/
noncomputable def staticBudget (d : Fin 2 → ℕ) :
    Count (Standard.Operation ⊕ Bookkeeping) CmpTst := staticCost program d

/-- Projecting the full manifest recovers the explicit Lanczos primitive and query budget.
The complete canonical certificate still bounds structural counts before this projection. -/
theorem original_staticBudget (d : Fin 2 → ℕ) :
    Count.original (staticBudget d) = solveCount (Op := Standard.Operation) (Tst := CmpTst)
      (d 0) (d 1) := by
  rw [staticBudget, staticCost, original_stmtCost_instrument]
  change stmtCost solve [d 0, d 1, 0, 0, 0] = _
  exact stmtCost_solve ..

/-- Every declared standard resource configuration accepts the entire fixed program. -/
theorem wellTyped_program (scheme : Standard.Scheme) (cost : Standard.Costing)
    (work scratch : List ℕ → ℕ) :
    program.wellTyped (Standard.resources scheme cost work scratch) (fun _ => .cell) = true := by
  rfl

/-- The independent full manifest bounds scratch plus the core's explicit query reservation. -/
theorem staticPeak_program_le (R : ResourceModel Standard.Operation CmpTst)
    (d : Fin 2 → ℕ) :
    staticPeak R program d ≤
      solvePeak R.workspace (d 0) + R.queryReserve (staticBudget d) := by
  rw [staticPeak_eq]
  exact Nat.add_le_add_right (stmtPeak_solve_le R.workspace (d 0) (d 1) 0 0 0) _

/-- Full canonical bounds and the numerical packed-output relation for the same execution.
The full count/work/span use the syntactic size-only manifest; memory separately includes all
supplied resident buffer capacity and the declared scoped/primitive/query scratch. -/
noncomputable def specification
    (model : Standard.Model (problem (K := K) domain admitted) (fun d => d 0))
    (E : (Fin 2 → ℕ) → ℝ) :
    Specification Standard.Operation CmpTst (problem (K := K) domain admitted) where
  budget := staticBudget
  scratch d := solvePeak model.access.workspace (d 0)
  work d := model.resources.work (staticBudget d)
  span d := model.resources.span (staticBudget d)
  memory d := d 0 + (d 1 + 1) * d 0 + (2 * d 1 + 2) +
    solvePeak model.access.workspace (d 0)
  good d x _ _ m := m.pos = 0 ∧ ∃ vs cs,
    m.store.readBlock 1 0 ((d 1 + 1) * d 0) = some vs ∧
    m.store.readBlock 2 0 (2 * d 1 + 2) = some cs ∧
    Rounded.Output model.decode (model.matrix d x) (fun i => model.decode (x.val.1 i))
      (E d) (d 1) vs cs

/-- Declared primitive contracts and explicit spectral-free Lanczos precision assumptions
certify successful canonical execution for every admitted size and every supplied word input.
Symmetry, scheme applicability, a common accuracy envelope and the normwise matvec allowance
are mathematical data/model hypotheses. No execution or desired output is assumed. The same
actual execution satisfies all instruction, work, sequential span and payload bounds. -/
noncomputable def algorithm
    (model : Standard.Model (problem (K := K) domain admitted) (fun d => d 0))
    (cost : Standard.Costing) (matvecWork matvecScratch : List ℕ → ℕ)
    (hresources : model.resources =
      Standard.resources model.scheme cost matvecWork matvecScratch)
    (em E : (Fin 2 → ℕ) → ℝ)
    (hok : ∀ d, domain d → model.scheme.admits (d 0))
    (haccuracy : ∀ d, domain d → Standard.Accuracy (em d)
      (model.scheme.roundoff model.unit) (E d) (model.scheme.errors model.unit) (d 0))
    (hbudget : ∀ d, domain d → ∀ x, model.scheme.roundoff (model.matvecAllowance d x) ≤
      em d * specNorm (model.matrix d x))
    (hAT : ∀ d, domain d → ∀ x, (model.matrix d x)ᵀ = model.matrix d x) :
    Algorithm model.access (specification model E) :=
  (inputs (K := K) domain admitted).algorithmAt
    (fun d x => Rounded.solveSpec model.decode (model.matrix d x) (E d))
    (ht := by
        change program.wellTyped model.resources (fun _ => .cell) = true
        rw [hresources]; exact wellTyped_program ..)
    (fun d hd x I hI => by
      obtain ⟨hS, hB, hA, hCmp⟩ := model.laws hI
      obtain ⟨hu, hd', ha, hc⟩ := model.scheme.errors_nonneg model.unit_nonneg (d 0)
      have hacc := haccuracy d hd
      have hp := Rounded.Precision.of_budgets hacc.nonneg hacc.small hu hd' ha hc
        hacc.matvec hacc.scalar hacc.dot hacc.axpy hacc.scal
      exact Rounded.solveRoutine_meets hS model.scalar hB (hok d hd) (hA.mono (hbudget d hd x)) hCmp
        (hAT d hd x) hp)
    (fun d _ x τ => rfl)
    (fun d _ x τ m' _ hpos ys hys hrel c _ => by
      read_outputs hys as (vs, cs)
      have hb : decv model.decode (d 0) (List.ofFn x.val.1) =
          fun i => model.decode (x.val.1 i) := decv_ofFn_apply _ _
      exact ⟨hpos, vs, cs, hvs, hcs, hb ▸ hrel⟩)
    (fun _ _ => le_rfl)
    (fun d _ => by
      have h0 : model.resources.queryReserve (staticBudget d) = 0 := by
        rw [hresources]
        exact ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl) _
      exact (staticPeak_program_le model.resources d).trans (le_of_eq (by rw [h0]; rfl)))
    (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)
    (fun d _ x => by
      rw [initialBytes_problem]
      exact le_rfl)

/-- The product is the one oracle of a certificate in a model whose operator `A d` is fixed by
the sizes: scalar arithmetic and the vector operations have one contract at every size and
input, and the contract of the product does not depend on the stored input. The matrix is in no
buffer, and the cost of the certificate is counted in calls of the product and in vector
operations. -/
noncomputable def oracles
    (model : Standard.Model (problem (K := K) domain admitted) (fun d => d 0))
    (A : (d : Fin 2 → ℕ) → Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
    (hOp : model.ReadsOperator (inputs (K := K) domain admitted) fun d _ => A d) :
    (inputs (K := K) domain admitted).Oracles model.access :=
  model.oracles _ _ hOp

/-- An explicit exact standard backend for the identity operator. Every dimension, cap and
right-hand side is admitted by the caller's size domain, and all numerical budgets are zero. -/
noncomputable def exactReferenceModel (domain : (Fin 2 → ℕ) → Prop)
    (admitted : ∃ d, domain d) (cost : Standard.Costing)
    (matvecWork matvecScratch : List ℕ → ℕ) :
    Standard.Model (problem (K := ℝ) domain admitted) (fun d => d 0) :=
  Standard.referenceModel _ _ .exact 0 le_rfl cost matvecWork matvecScratch

/-- The exact reference model reads the identity operator at every size, so its product is its
one declared oracle. -/
noncomputable def exactReferenceOracles (domain : (Fin 2 → ℕ) → Prop)
    (admitted : ∃ d, domain d) (cost : Standard.Costing)
    (matvecWork matvecScratch : List ℕ → ℕ) :
    (inputs (K := ℝ) domain admitted).Oracles
      (exactReferenceModel domain admitted cost matvecWork matvecScratch).access :=
  oracles _ (fun _ => 1) ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A concrete canonical certificate exists for every cap and every supplied real input in
the exact identity-operator model. This witnesses the numerical and nonempty-input obligations
without assuming any successful execution or desired output. -/
noncomputable def exactReferenceAlgorithm (domain : (Fin 2 → ℕ) → Prop)
    (admitted : ∃ d, domain d) (cost : Standard.Costing)
    (matvecWork matvecScratch : List ℕ → ℕ) :
    Algorithm (exactReferenceModel domain admitted cost matvecWork matvecScratch).access
      (specification (exactReferenceModel domain admitted cost matvecWork matvecScratch)
        (fun _ => 0)) := by
  refine algorithm (exactReferenceModel domain admitted cost matvecWork matvecScratch)
    cost matvecWork matvecScratch rfl (fun _ => 0) (fun _ => 0) ?_ ?_ ?_ ?_
  · intro d hd
    trivial
  · intro d hd
    constructor <;> norm_num [exactReferenceModel, Standard.referenceModel,
      Standard.Model.ofKernels, Standard.Scheme.roundoff, Standard.Scheme.errors,
      Blas.seq.err, Blas.level1Err, Blas.seqSumErr]
  · intro d hd x
    simp [exactReferenceModel, Standard.referenceModel, Standard.Model.ofKernels,
      Standard.Scheme.roundoff]
  · intro d hd x
    simp [exactReferenceModel, Standard.referenceModel, Standard.Model.ofKernels]

/-- What the certificate states: at every admitted size, for every admitted input, every
interpretation satisfying the contracts of the model and every tape, the run of the fixed program
from the supplied buffers succeeds within the scratch, the budget, the work, the span and the
memory of the
specification, and its final memory satisfies the output condition
(`NLAlib.Ops.Inputs.ExecutionGuarantees`). The matrix is not in memory:
it is reached only through the products of the model, and the work is counted in those
products and the vector operations. -/
theorem algorithm_checked
    (model : Standard.Model (problem (K := K) domain admitted) (fun d => d 0))
    (cost : Standard.Costing) (matvecWork matvecScratch : List ℕ → ℕ)
    (hresources : model.resources =
      Standard.resources model.scheme cost matvecWork matvecScratch)
    (em E : (Fin 2 → ℕ) → ℝ)
    (hok : ∀ d, domain d → model.scheme.admits (d 0))
    (haccuracy : ∀ d, domain d → Standard.Accuracy (em d)
      (model.scheme.roundoff model.unit) (E d) (model.scheme.errors model.unit) (d 0))
    (hbudget : ∀ d, domain d → ∀ x, model.scheme.roundoff (model.matvecAllowance d x) ≤
      em d * specNorm (model.matrix d x))
    (hAT : ∀ d, domain d → ∀ x, (model.matrix d x)ᵀ = model.matrix d x) :
    (inputs (K := K) domain admitted).ExecutionGuarantees
      (algorithm model cost matvecWork matvecScratch hresources em E hok haccuracy hbudget hAT) :=
  (inputs (K := K) domain admitted).executionGuarantees _

end NLAlib.Krylov.Lanczos.Certification
