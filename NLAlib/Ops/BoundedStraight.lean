/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.BoundedLaunch
public import NLAlib.Ops.StraightCount

/-!
# Finite execution from a test-free program's static resources

## Main results

* `NLAlib.Ops.Program.exists_execBounded_of_straight` gives successful checked execution
  with the exact output, scratch and instruction counts of an admitted test-free tree.
-/

@[expose] public section

namespace NLAlib.Ops

/-- An admitted test-free program returns its ordinary result on the bounded executor when
its static scratch plus resident payload and its complete instruction count fit the budgets.
Arithmetic and tape guards remain active during the ordinary run. -/
theorem Program.exists_execBounded_of_straight {Op Tst K : Type} {r b : ℕ}
    {p : Program Op Tst r b} {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst}
    {formats : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape K} {d : Fin r → ℕ}
    {m m' : Mem K} (hs : p.body.Straight)
    (hr : p.run (F.interp L.indexValues) R formats τ d m = some m')
    (ha : p.checkBounds F R formats L d m = .ok ())
    (hm : p.residentBytes formats m + staticPeak R p d ≤ L.payloadBytes)
    (hw : Count.lift (A := ℕ) (fun _ _ => 1) (staticCost p d) ≤ L.instructions) :
    ∃ out, p.execBounded F R formats L τ d m = .ok out ∧ out.mem = m' ∧
      out.peak = staticPeak R p d ∧ out.toSt.cost = staticCost p d := by
  change Ops.run p _ R formats τ d m = some m' at hr
  rw [← exec_mem] at hr
  obtain ⟨st, hex, hmem⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hc, hp⟩ := exec_eq_static_of_straight hs hex
  obtain ⟨out, ho, he⟩ := Program.exists_execBounded_of_execution
    ((Reference.execution_iff_exec ..).mpr hex) ha (hp ▸ hm) (hc ▸ hw)
  exact ⟨out, ho, (congrArg St.mem he).trans hmem, (congrArg St.peak he).trans hp,
    (congrArg St.cost he).trans hc⟩

end NLAlib.Ops
