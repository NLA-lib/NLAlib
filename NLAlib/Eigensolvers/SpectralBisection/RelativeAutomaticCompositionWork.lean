/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAutomaticComposition
public import NLAlib.Ops.SingleCallWork

/-!
# Cost of the automatic driver and its actual inner invocation

Both implementations charge the same driver overhead. The remaining work is the difference
between the measured counters at entry and return of the inner solver on its computed sizes.
On the zero branch this increment is zero.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_work_decomposition` charges the scalar driver.
* `NLAlib.SpectralBisection.RelativeAutomatic.runDense_work_decomposition` charges the driver
  with supplied multiplication and QR routines.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops
open NLAlib.SpectralBisection.RelativeAutomatic.Composition

/-- Complete driver overhead outside the inner bisection, in charged operations. -/
def driverOverhead (n a b : ℕ) := 158*n^2 + 2110*n + 2080*(a+b) + 34237

namespace Composition

/-- Expansion of the dense model changes only the designated solve and the closed siblings
of the context. -/
theorem scalarContext_eq_link :
    scalarContext = denseContext.link SpectralSubdivision.scalarTable := by rfl

private abbrev overheadPoly : CountPoly :=
  [(34237, []), (2110, [0]), (2080, [2]), (2080, [1]), (158, [0,0])]

private theorem eval_overheadPoly (n a b : ℕ) :
    CountPoly.eval [n,a,b] overheadPoly = driverOverhead n a b := by
  poly_eval [overheadPoly, driverOverhead]

private def driverOp : DenseOp ⊕ Bookkeeping → Bool
  | .inl (.matrix _) => false
  | _ => true

/-- The driver overhead uses no matrix calls, regardless of the matrix price functions. -/
theorem dense_driverOverhead (w v : MatrixOp → List ℕ → ℕ) (n a b : ℕ) :
    let R := Dense.resources w v
    stmtWeightedCost (Sum.elim R.operationWork R.coreWork) R.queryWork
      (denseContext.plug .abort).instrument (Program.environment (b := 5) ![n,a,b]).idx ≤
      driverOverhead n a b := by
  dsimp only
  have he : ∀ o, driverOp o = true →
      (Sum.elim (Dense.resources w v).operationWork (Dense.resources w v).coreWork) o =
        (fun _ : List ℕ => 1) := by
    rintro (o | core) h
    · cases o <;> first | rfl | contradiction
    · rfl
  rw [stmtWeightedCost_eq_on_allOps _ (fun _ _ => 1) _ driverOp he _ (by rfl)]
  apply (stmtWeightedCost_le_countPoly (fun _ _ => le_rfl) (fun _ _ => le_rfl) _
    (Program.boundedBy_sizeBounds (b := 5) ![n,a,b])).trans_eq
  have hp : (denseContext.plug .abort).instrument.countPoly (Program.sizeBounds 3 5) =
      overheadPoly := by kernel_rfl
  rw [hp]
  exact eval_overheadPoly n a b

/-- The scalar version has the same checked overhead polynomial. -/
theorem scalar_driverOverhead (n a b : ℕ) :
    stmtWeightedCost (Sum.elim resources.operationWork resources.coreWork) resources.queryWork
      (scalarContext.plug .abort).instrument (Program.environment (b := 5) ![n,a,b]).idx ≤
      driverOverhead n a b := by
  apply (stmtWeightedCost_le_countPoly (fun o _ => by cases o <;> exact le_rfl)
    (fun _ _ => le_rfl) _ (Program.boundedBy_sizeBounds (b := 5) ![n,a,b])).trans_eq
  have hp : (scalarContext.plug .abort).instrument.countPoly (Program.sizeBounds 3 5) =
      overheadPoly := by kernel_rfl
  rw [hp]
  exact eval_overheadPoly n a b

end Composition

/-- Full supplied-model cost equals the measured inner increment up to the driver envelope.
The witness contains the exact inner memory, frame, and before/after counters. -/
theorem runDense_work_decomposition {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (hr : runDense F a b mm qr w v A δ p τ = some st) :
    let I := denseInterp F.machine id (EntryCodec.pair ℝ) mm qr
    let R := Dense.resources w v
    ∃ k, SingleCall.Measured I.instrument (instrumentWorkspace R.workspace) τ R.work
        denseInner.instrument k
        (denseContext.firstEntry I τ (Program.environment (b := 5) ![n,a,b]) (memory A δ p)) ∧
      R.work st.cost ≤ driverOverhead n a b + k := by
  dsimp only
  obtain ⟨k, hk, h⟩ := denseContext.exec_work dense denseInner denseContext_plug _ _ hr
  exact ⟨k, hk, h.trans (Nat.add_le_add_right (dense_driverOverhead w v n a b) _)⟩

/-- The fully scalar driver measures its linked inner solver. The entry memory is the one
reached by the dense prefix under the interpreter induced by these same scalar routines. -/
theorem run_work_decomposition {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {δ p : ℝ} {τ : Tape ℝ} {st}
    (hr : run F a b A δ p τ = some st) :
    let I := interp F
    ∃ k, SingleCall.Measured I.instrument (instrumentWorkspace resources.workspace) τ resources.work
        scalarInner.instrument k (denseContext.firstEntry (I.link SpectralSubdivision.scalarTable) τ
          (Program.environment (b := 5) ![n,a,b]) (memory A δ p)) ∧
      resources.work st.cost ≤ driverOverhead n a b + k := by
  dsimp only
  obtain ⟨k, hk, h⟩ := scalarContext.exec_work scalar scalarInner scalarContext_plug _ _ hr
  rw [scalarContext_eq_link, SingleCall.firstEntry_link] at hk
  exact ⟨k, hk, h.trans (Nat.add_le_add_right (scalar_driverOverhead n a b) _)⟩

end NLAlib.SpectralBisection.RelativeAutomatic
