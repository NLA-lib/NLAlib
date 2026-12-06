/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Randomized

/-!
# Accuracy events on bounded executions

A randomized claim fixes a tape law and an accuracy event on the output and counts. When the
machine admits the input and its primitives meet the finite contracts on the sampled tapes,
the same failure bound applies to the checked execution with its actual payload and work.

## Main results

* `NLAlib.Ops.RandomizedClaim.holds_finite` transfers a claim to the same machine and tape law.
-/

@[expose] public section

namespace NLAlib.Ops.RandomizedClaim

open MeasureTheory

variable {Op Tst K : Type} {r b : ℕ} {P : Problem K r b}
  {M : AccessModel Op Tst P} {S : Specification Op Tst P} {A : Algorithm M S}

/-- The probability of failing to return a finite outcome that meets the claimed accuracy
event is at most the original failure bound. The backend’s abstract operations must satisfy
the original contracts and interpretation hypotheses. Admission and budgets are fixed before
sampling, and the finite primitive contracts must hold for each tape of the supplied law. -/
theorem holds_finite (C : RandomizedClaim A) (d : Fin r → ℕ) (hd : P.valid d)
    (x : P.Input d) (hx : C.admits d x) (F : KernelMachine Op Tst K) (L : KernelLimits)
    (hI : M.contracts d x F.abstractInterp) (hInt : C.interprets d x F.abstractInterp)
    (ha : A.program.checkBounds F M.resources P.formats L d (P.initial d x) = .ok ())
    (hm : S.memory d ≤ L.payloadBytes)
    (hw : Count.lift (A := ℕ) (fun _ _ => 1) (S.budget d) ≤ L.instructions)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (tape : Ω → Tape K) (hLaw : C.law d x Ω μ tape)
    (hF : ∀ ω, M.FinitePrimitives S F L d x (tape ω)) :
    μ.real {ω | ¬ ∃ out, S.FiniteOutcome A.program F M.resources L (tape ω) d x out ∧
      C.event d x (tape ω) out.toSt.cost out.mem} ≤ C.bound d x := by
  refine (measureReal_mono ?_).trans (C.holds d hd x hx _ hI hInt Ω μ tape hLaw)
  intro ω hbad hacc
  obtain ⟨st, hr, -, -, -, -, -, hevent⟩ := hacc
  obtain ⟨out, ho⟩ := A.finiteOutcome F L d hd x (tape ω) (hF ω) ha hm hw
  have hrun := (Program.accessSafe_of_execBounded ho.execution).1
  obtain rfl := Reference.Execution.unique _ _ _ hr hrun
  exact hbad ⟨out, ho, hevent⟩

end NLAlib.Ops.RandomizedClaim
