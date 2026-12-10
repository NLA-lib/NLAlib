/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Randomized

/-!
# Randomized claims for multiple certificates of one program

For two total certificates of the same program and access model, the counted execution on
each tape is unique. Its accuracy event and tape law can be reused with either certificate.

## Main results

* `NLAlib.Ops.RandomizedClaim.ofSameProgram` attaches an existing accuracy claim to a
  certificate that proves different resource or output bounds for the same program.
-/

@[expose] public section

namespace NLAlib.Ops.RandomizedClaim

open MeasureTheory

/-- Transfer a claim between total certificates of one program. The second certificate
establishes all its resource bounds on the execution that satisfies the original event. -/
def ofSameProgram {Op Tst K : Type} {r b : ℕ} {P : Problem K r b}
    {M : AccessModel Op Tst P} {S S' : Specification Op Tst P} {A : Algorithm M S}
    (C : RandomizedClaim A) (B : Algorithm M S') (h : A.program = B.program) :
    RandomizedClaim B where
  law := C.law
  admits := C.admits
  interprets := C.interprets
  event := C.event
  bound := C.bound
  realizable := C.realizable
  holds := fun d hd x hx I hI hint Ω _ μ _ tape hlaw => by
    refine (measureReal_mono ?_).trans (C.holds d hd x hx I hI hint Ω μ tape hlaw)
    intro ω hbad hacc
    obtain ⟨st, hr, -, -, -, -, -, hevent⟩ := hacc
    obtain ⟨st', hr', hp, hc, hw, hs, hm, -⟩ := B.correct d hd x I hI (tape ω)
    rw [h] at hr
    obtain rfl := Reference.Execution.unique _ _ _ hr hr'
    exact hbad ⟨st, hr, hp, hc, hw, hs, hm, hevent⟩

end NLAlib.Ops.RandomizedClaim
