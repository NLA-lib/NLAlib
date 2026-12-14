/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.GaussianFactors
public import NLAlib.Ops.Profiles.IndexedOracle

/-!
# Cost of tape-driven low-rank approximation

Each sample adds one draw and one live scratch entry. Queries and local arithmetic
use the deterministic bound, including the SVD price chosen by the caller.

## Main results

* `NLAlib.LowRank.Gaussian.one_budget` and `NLAlib.LowRank.Gaussian.two_budget`
  transfer the deterministic budgets.
* `NLAlib.LowRank.Gaussian.budgetCost_prices` separates sampling from local work.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian

open Ops Ops.RealKernels

local notation "Core" => DenseSpectralOracleOp

/-- Retain a core primitive and its complete dimension list. -/
noncomputable def embed (o : Core) (d : List ℕ) : Count Operation CmpTst :=
  Count.one (.inl o) d

/-- Count the start draws and keep every deterministic charge. -/
noncomputable def budgetCost (u : ℕ) (c : Count Core CmpTst) : Count Operation CmpTst :=
  u • Count.one (.inr (.draw Stream.gauss)) [] + Count.substitute embed c

/-- Extend the dense prices by the cost of one Gaussian draw. -/
def price (sv : ℕ → ℕ → ℕ) (w : ℕ) : Operation ⊕ CmpTst → List ℕ → ℕ
  | .inl (.inl o), d => SpectralKernels.arithmeticPrice sv (.inl o) d
  | .inl (.inr _), _ => w
  | .inr q, d => SpectralKernels.arithmeticPrice sv (.inr q) d

/-- The only additional charge is the chosen price per draw. -/
theorem budgetCost_prices (u : ℕ) (c : Count Core CmpTst) (sv : ℕ → ℕ → ℕ) (w : ℕ) :
    Count.oracleCost (budgetCost u c) = Count.oracleCost c ∧
    Count.lift (price sv w) (budgetCost u c) = u * w + SpectralKernels.localWork sv c := by
  have h (a : Count Core CmpTst) :
      Count.oracleCost (Count.substitute embed a) = Count.oracleCost a ∧
      Count.lift (price sv w) (Count.substitute embed a) = SpectralKernels.localWork sv a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha.1, ha.2, hb.1, hb.2]
    | single k n =>
      obtain ⟨o | q, d⟩ := k
      · simp [Count.substitute, Count.lift_single, embed, Count.one, Count.oracleCost,
          SpectralKernels.localWork, price, Has.proj]
      · simp [Count.substitute, Count.lift_single, Count.test, Count.oracleCost,
          SpectralKernels.localWork, price]
  rw [budgetCost, map_add, map_add, (h c).1, (h c).2, map_nsmul, map_nsmul]
  simp [Count.oracleCost, Count.one, Count.lift_single, price, Has.proj]

/-- The input sketches are internal. The core is called with zero operand offsets.
Scratch counts explicit allocations and excludes kernel-private workspace. -/
structure Budget (B : Routine Operation CmpTst) (R : Routine Core CmpTst)
    (d offs : List ℕ) (u : ℕ) : Prop where
  /-- The declared number of tape positions. -/
  draws : B.draws d = some u
  /-- The wrapper accepts just the output port. -/
  ports : B.ports = R.ports.drop (offs.length - 1)
  /-- The componentwise static budget. -/
  count : stmtCost B.body (d ++ [0]) ≤ budgetCost u (stmtCost R.body (d ++ offs))
  /-- The sampled blocks live until the core returns. -/
  peak : stmtPeak (fun _ _ => 0) B.body (d ++ [0]) ≤
    u + stmtPeak (fun _ _ => 0) R.body (d ++ offs)

/-- Apply a sampling budget to a counted execution. The price charges each draw once.
The scratch peak counts explicit allocations, with zero private workspace for primitives. -/
theorem Budget.exec {B : Routine Operation CmpTst} {R : Routine Core CmpTst}
    {d offs : List ℕ} {u z : ℕ} (h : Budget B R d offs u)
    (sv : ℕ → ℕ → ℕ) (w : ℕ) {I : Interp Operation CmpTst ℝ} {τ : Tape ℝ}
    {a b : St Operation CmpTst ℝ}
    (run : evalCounted I (fun _ _ => 0) τ B.body (Env.frame d [(z, 0)]) a = some b) :
    Count.lift (price sv w) b.cost ≤ Count.lift (price sv w) a.cost +
      (u * w + SpectralKernels.localWork sv (stmtCost R.body (d ++ offs))) ∧
    Count.oracleCost b.cost ≤ Count.oracleCost a.cost +
      Count.oracleCost (stmtCost R.body (d ++ offs)) ∧
    b.peak ≤ max a.peak (a.cur + (u + stmtPeak (fun _ _ => 0) R.body (d ++ offs))) := by
  obtain ⟨hw, hq, hp⟩ := Count.oracle_resources (price sv w) run
  obtain ⟨eq, ew⟩ := budgetCost_prices u (stmtCost R.body (d ++ offs)) sv w
  rw [← ew, ← eq]
  exact ⟨hw.trans (Nat.add_le_add_left (Count.lift_mono _ h.count) _),
    hq.trans (add_le_add_right (Count.oracleCost_mono h.count) _),
    hp.trans (max_le_max le_rfl (Nat.add_le_add_left h.peak _))⟩

private theorem prices : includeCore.Prices embed := fun _ _ => le_rfl

private theorem peak (R : Routine Core CmpTst) (idx : List ℕ) :
    stmtPeak (fun _ _ => 0) (R.body.link includeCore) idx ≤
      stmtPeak (fun _ _ => 0) R.body idx := by
  apply stmtPeak_link_le_zero_add includeCore 0
  intro o r he
  contradiction

variable {R : Routine Core CmpTst} {d : List ℕ} {x y : IExp} {u v : ℕ}

/-- One start block adds its length to the scratch budget and the sample count. -/
theorem one_budget (hd : IExp.evalList (d ++ [0]) (Routine.closeDims R.nd) = some d)
    (h : x.eval d = some u) (hx : x.eval (d ++ [0]) = some u) :
    Budget (one R x) R d [0, 0] u := by
  refine ⟨h, rfl, ?_, ?_⟩
  · simpa [one, drawBlock, stmtCost, hx, hd, sampleVector, useCost, budgetCost, Has.inj]
      using stmtCost_link_le prices R.body (d ++ [0, 0])
  · simpa [one, drawBlock, stmtPeak, hx, hd, sampleVector]
      using peak R (d ++ [0, 0])

/-- Two starts share one cursor, and both blocks remain live during the solve. -/
theorem two_budget (hd : IExp.evalList (d ++ [0]) (Routine.closeDims R.nd) = some d)
    (h : (x.add y).eval d = some (u + v))
    (hx : x.eval (d ++ [0]) = some u) (hy : y.eval (d ++ [0]) = some v) :
    Budget (two R x y) R d [0, 0, 0] (u + v) := by
  refine ⟨h, rfl, ?_, ?_⟩
  · simpa [two, drawBlock, stmtCost, hx, hy, hd, sampleVector, useCost, budgetCost, Has.inj,
      add_smul, add_assoc]
      using stmtCost_link_le prices R.body (d ++ [0, 0, 0])
  · simpa [two, drawBlock, stmtPeak, hx, hy, hd, sampleVector, add_assoc]
      using peak R (d ++ [0, 0, 0])

/-- The sampling, query, local work and explicit storage budget for `earlyGNFactors`. -/
theorem earlyGNFactors_budget (m n l p k : ℕ) :
    Budget earlyGNFactors Oracle.earlyGNFactors
      [m, n, l, p, k] [0, 0, 0] (n * l + m * p) :=
  two_budget (u := n * l) (v := m * p) rfl rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `earlyRSVDFactors`. -/
theorem earlyRSVDFactors_budget (m n l k : ℕ) :
    Budget earlyRSVDFactors Oracle.earlyRSVDFactors
      [m, n, l, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `generalizedNystromFactors`. -/
theorem generalizedNystromFactors_budget (m n l p : ℕ) :
    Budget generalizedNystromFactors Oracle.generalizedNystromFactors
      [m, n, l, p] [0, 0, 0] (n * l + m * p) :=
  two_budget (u := n * l) (v := m * p) rfl rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `rsvdFactors`. -/
theorem rsvdFactors_budget (m n l : ℕ) :
    Budget rsvdFactors Oracle.rsvdFactors
      [m, n, l] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `nystromFactors`. -/
theorem nystromFactors_budget (n l : ℕ) :
    Budget nystromFactors Oracle.nystromFactors
      [n, l] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `rsiFactors`. -/
theorem rsiFactors_budget (m n l q : ℕ) :
    Budget rsiFactors Oracle.rsiFactors
      [m, n, l, q] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `nystromSIFactors`. -/
theorem nystromSIFactors_budget (n l q : ℕ) :
    Budget nystromSIFactors Oracle.nystromSIFactors
      [n, l, q] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `nystromBKIFactors`. -/
theorem nystromBKIFactors_budget (n l q : ℕ) :
    Budget nystromBKIFactors Oracle.nystromBKIFactors
      [n, l, q] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `rbkiSumFactors`. -/
theorem rbkiSumFactors_budget (m n l p r d : ℕ) :
    Budget rbkiSumFactors Oracle.rbkiSumFactors
      [m, n, l, p, r, d] [0, 0, 0] (n * l + n * p) :=
  two_budget (u := n * l) (v := n * p) rfl rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `rbkiFactors`. -/
theorem rbkiFactors_budget (m n l q : ℕ) :
    Budget rbkiFactors Oracle.rbkiFactors
      [m, n, l, q] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateGNFactors`. -/
theorem lateGNFactors_budget (m n l p k : ℕ) :
    Budget lateGNFactors Oracle.lateGNFactors
      [m, n, l, p, k] [0, 0, 0] (n * l + m * p) :=
  two_budget (u := n * l) (v := m * p) rfl rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateRSVDFactors`. -/
theorem lateRSVDFactors_budget (m n l k : ℕ) :
    Budget lateRSVDFactors Oracle.lateRSVDFactors
      [m, n, l, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateNystromFactors`. -/
theorem lateNystromFactors_budget (n l k : ℕ) :
    Budget lateNystromFactors Oracle.lateNystromFactors
      [n, l, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateRSIFactors`. -/
theorem lateRSIFactors_budget (m n l q k : ℕ) :
    Budget lateRSIFactors Oracle.lateRSIFactors
      [m, n, l, q, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateNystromSIFactors`. -/
theorem lateNystromSIFactors_budget (n l q k : ℕ) :
    Budget lateNystromSIFactors Oracle.lateNystromSIFactors
      [n, l, q, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateNystromBKIFactors`. -/
theorem lateNystromBKIFactors_budget (n l q k : ℕ) :
    Budget lateNystromBKIFactors Oracle.lateNystromBKIFactors
      [n, l, q, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateRBKIFactors`. -/
theorem lateRBKIFactors_budget (m n l q k : ℕ) :
    Budget lateRBKIFactors Oracle.lateRBKIFactors
      [m, n, l, q, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `lateRBKISumFactors`. -/
theorem lateRBKISumFactors_budget (m n l p r d k : ℕ) :
    Budget lateRBKISumFactors Oracle.lateRBKISumFactors
      [m, n, l, p, r, d, k] [0, 0, 0] (n * l + n * p) :=
  two_budget (u := n * l) (v := n * p) rfl rfl rfl rfl

/-- The sampling, query, local work and explicit storage budget for `earlyLateRSVDFactors`. -/
theorem earlyLateRSVDFactors_budget (m n l j k : ℕ) :
    Budget earlyLateRSVDFactors Oracle.earlyLateRSVDFactors
      [m, n, l, j, k] [0, 0] (n * l) :=
  one_budget rfl rfl rfl

end NLAlib.LowRank.Gaussian
