/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Prod
public import NLAlib.Ops.Certification
public import NLAlib.Ops.Reference.Equivalence

/-!
# Additive bounds on an accepted execution

Measure the actual instruction counts under a second price convention.
The original specification and its bounds still hold for the same output.

## Main results

* `NLAlib.Ops.Algorithm.boundedBy_budget` transfers a certified count budget.
* `NLAlib.Ops.Algorithm.boundedBy_original` uses a bound on the uninstrumented tree.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Prices use the operation or query and its evaluated dimension list.
Apply `Count.lift` to sum them. Products record several measures at once. -/
abbrev Price (Op Tst A : Type) := Op ⊕ Tst → List ℕ → A

namespace Algorithm

variable {Op Tst K A : Type} {r b : ℕ} {P : Problem K r b}
  {M : AccessModel Op Tst P} {S : Specification Op Tst P}
  (alg : Algorithm M S) [AddCommMonoid A] [PartialOrder A] [CanonicallyOrderedAdd A]

/-- At this size the accepted execution also satisfies a bound on a secondary
measurement of its actual counts. This retains all original resource guarantees. -/
def BoundedBy (d : Fin r → ℕ) (measure : Count (Op ⊕ Bookkeeping) Tst →+ A)
    (bound : A) : Prop :=
  P.valid d → ∀ (x : P.Input d) (I : Interp Op Tst K), M.contracts d x I → ∀ τ,
    S.Accepts alg.program I M.resources τ d x
      (fun c m => S.good d x τ c m ∧ measure c ≤ bound)

private theorem mono {X : Type} [AddCommMonoid X] [PartialOrder X] [CanonicallyOrderedAdd X]
    (f : X →+ A) : Monotone f := by
  intro x y h
  obtain ⟨z, rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact le_self_add

/-- Apply any additive measure to the certificate's budget, including control.
A more precise budget supplied by the algorithm is preserved. -/
theorem boundedBy_budget (d : Fin r → ℕ) (measure : Count (Op ⊕ Bookkeeping) Tst →+ A)
    {bound : A} (h : measure (S.budget d) ≤ bound) : alg.BoundedBy d measure bound := by
  intro hd x I hi τ
  obtain ⟨st, he, hp, hc, hw, hs, hm, hg⟩ := alg.correct d hd x I hi τ
  exact ⟨st, he, hp, hc, hw, hs, hm, hg, (mono measure hc).trans h⟩

/-- An additional price schedule needs no changes to the model or program. -/
theorem boundedBy_price (d : Fin r → ℕ) (price : Price (Op ⊕ Bookkeeping) Tst A) :
    alg.BoundedBy d (Count.lift price) (Count.lift price (S.budget d)) :=
  alg.boundedBy_budget d _ le_rfl

/-- Use a routine's static arithmetic or traffic theorem directly, even if
the algorithm advertises a different budget. Structural instructions remain
in the original work and span. -/
theorem boundedBy_original (d : Fin r → ℕ) (measure : Count Op Tst →+ A) {bound : A}
    (h : measure (stmtCost alg.program.body (Program.environment (b := b) d).idx) ≤ bound) :
    alg.BoundedBy d (measure.comp Count.original) bound := by
  intro hd x I hi τ
  obtain ⟨st, he, hp, hc, hw, hs, hm, hg⟩ := alg.correct d hd x I hi τ
  refine ⟨st, he, hp, hc, hw, hs, hm, hg, ?_⟩
  have ht := (exec_static ((Reference.execution_iff_exec ..).mp he)).1
  apply (mono (measure.comp Count.original) ht).trans
  rw [AddMonoidHom.comp_apply, staticCost, original_stmtCost_instrument]
  exact h

end Algorithm

end NLAlib.Ops
