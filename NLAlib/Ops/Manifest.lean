/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.RoutineProblem

/-!
# Programs with dimension-dependent primitive prices

An algorithm can use a weighted manifest even when a single instruction costs
more than one unit. Work and span include the structural instructions and the
resident payload includes the declared input and output slots.

## Main results

* `NLAlib.Ops.Inputs.algorithmOfWp` closes a total execution proof with the tree budget.
* `NLAlib.Ops.Routine.Domain.algorithmOfMeets` closes a routine judgment.
-/

@[expose] public section

namespace NLAlib.Ops

variable {K Op Tst : Type} {r b : ℕ}

namespace Inputs

variable (D : Inputs K r b) (M : AccessModel Op Tst D.problem) (p : Program Op Tst r b)
  (post : (d : Fin r → ℕ) → D.In d → Tape K → Mem K → Prop)

/-- The complete static manifest and the output property on the original input. -/
noncomputable def manifest : Specification Op Tst D.problem where
  budget := staticCost p
  scratch := staticPeak M.resources p
  work d := M.resources.work (staticCost p d)
  span d := M.resources.span (staticCost p d)
  memory d := D.bytes d + staticPeak M.resources p d
  good d x τ _ := post d x.val.1 τ

/-- A typed program that meets its output property from the declared slots, with
the program's entire instrumented budget charged at the supplied prices. -/
noncomputable def algorithmOfWp
    (hwp : ∀ d, D.valid d → ∀ (x : D.problem.Input d) (I : Interp Op Tst K),
      M.contracts d x I → ∀ τ, Wp .total I τ p.body (Program.environment (b := b) d)
        (post d x.val.1 τ) (D.memory d x.val.1))
    (ht : p.wellTyped M.resources D.problem.formats = true := by rfl) :
    Algorithm M (D.manifest M p post) := by
  refine Algorithm.ofWp p ht ?_ (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_
  · intro d hd x I hI τ
    rw [D.initial_eq x]
    obtain ⟨m, he, hp⟩ := hwp d hd x I hI τ
    exact ⟨m, he, fun _ _ => hp⟩
  · intro d _ x
    rw [D.initialBytes_eq_bytes x]
    exact le_rfl

end Inputs

namespace Routine.Domain

variable {R : Routine Op Tst} (D : R.Domain K r b)
  (M : AccessModel Op Tst D.problem) (S : (d : Fin r → ℕ) → D.In d → Routine.Spec K)

/-- Instantiate the routine manifest with the blocks and payload of its domain. -/
noncomputable def manifest : Specification Op Tst D.problem :=
  R.manifest (fun d x => S d x.val.1) M.resources (fun d x => D.blocks d x.val.1) D.bytes

/-- Close a routine on a slot layout at arbitrary prices. The output relation and
tape advancement are precisely those of the original routine. -/
noncomputable def algorithmOfMeets
    (hmeets : ∀ d, D.valid d → ∀ (x : D.problem.Input d) (I : Interp Op Tst K),
      M.contracts d x I → R.Meets I (S d x.val.1))
    (hpre : ∀ d, D.valid d → ∀ x, D.accepts d x → ∀ τ : Tape K,
      (S d x).pre (List.ofFn d) τ (D.blocks d x))
    (ht : (R.close r b).wellTyped M.resources D.problem.formats = true := by rfl)
    (hfit : R.bindsFit b = true := by rfl) (hflat : R.flat = true := by rfl)
    (hcontig : R.contiguous = true := by rfl) : Algorithm M (D.manifest M S) :=
  D.algorithm S hmeets hpre
    (fun _ _ _ _ _ _ hp ys hy hpost _ _ => ⟨hp, ys, hy, hpost⟩)
    (hmemory := fun _ _ x => by rw [D.initialBytes_eq_bytes x]; exact le_rfl)
    (ht := ht) (hfit := hfit) (hflat := hflat) (hcontig := hcontig)

end Routine.Domain

end NLAlib.Ops
