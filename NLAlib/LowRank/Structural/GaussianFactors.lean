/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.Gaussian

/-!
# Factored approximations from a Gaussian tape

Each solver has a single output buffer and no input buffer. The sizes are those
of the corresponding deterministic solver. The execution statements identify
the factor product for each tape and account for the consumed prefix.

## Main results

* `NLAlib.LowRank.Gaussian.rsvdFactors_writes` identifies the range projection.
* `NLAlib.LowRank.Gaussian.generalizedNystromFactors_writes` uses two disjoint windows.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian

open Ops Ops.RealKernels Oracle
open scoped Matrix

variable {m n l p z : ℕ} {s : Mem ℝ} {τ : Tape ℝ} {I : Interp Operation CmpTst ℝ}
  {A : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin n) (Fin n) ℝ}

/-- Supply the sketches to `NLAlib.LowRank.Oracle.earlyGNFactors` from the tape. -/
def earlyGNFactors : Routine Operation CmpTst :=
  two Oracle.earlyGNFactors (.mul (.var 1) (.var 2))
    (.mul (.var 0) (.var 3))

/-- The factor product equals the matrix
$\mathsf{earlyTruncatedGeneralizedNystrom}(\mathbf{A},\mathbf{X},\mathbf{P},k)$. -/
theorem earlyGNFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (hz : z < s.store.length)
    (hc : m * p + p * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let P := block τ (s.pos + n * l) m p
    let w := p
    Writes .total I τ earlyGNFactors.body (Env.frame [m, n, l, p, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l + m * p ∧
        Factored t z w (earlyTruncatedGeneralizedNystrom A X P k)) s := by
  exact two_writes (R := Oracle.earlyGNFactors) (cut := none) (k := p)
    (n := n) (l := l) (r := m) (p := p) hS rfl rfl rfl
    (fun X P => earlyTruncatedGeneralizedNystrom A X P k)
    (fun hx hp hb hu hz hc =>
      Oracle.earlyGNFactors_writes h k hx hp hb hu hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.earlyRSVDFactors` from the tape. -/
def earlyRSVDFactors : Routine Operation CmpTst :=
  one Oracle.earlyRSVDFactors (.mul (.var 1) (.var 2))

/-- The factor product equals the matrix
$\mathsf{earlyTruncatedRSVD}(\mathbf{A},\mathbf{X},k)$. -/
theorem earlyRSVDFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (retained m l k) + (retained m l k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (retained m l k)
    Writes .total I τ earlyRSVDFactors.body (Env.frame [m, n, l, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (earlyTruncatedRSVD A X k)) s := by
  exact one_writes (R := Oracle.earlyRSVDFactors) (cut := none) (k := (retained m l k))
    (n := n) (l := l) hS rfl rfl
    (fun X => earlyTruncatedRSVD A X k)
    (fun hx hb hz hc =>
      Oracle.earlyRSVDFactors_writes h k hx hb hz hc) hz hc

/-- Supply the sketches to `NLAlib.LowRank.Oracle.generalizedNystromFactors` from the tape. -/
def generalizedNystromFactors : Routine Operation CmpTst :=
  two Oracle.generalizedNystromFactors (.mul (.var 1) (.var 2))
    (.mul (.var 0) (.var 3))

/-- The factor product equals the matrix
$\mathsf{generalizedNystrom}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem generalizedNystromFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (hz : z < s.store.length)
    (hc : m * p + p * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let P := block τ (s.pos + n * l) m p
    let w := p
    Writes .total I τ generalizedNystromFactors.body (Env.frame [m, n, l, p] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l + m * p ∧
        Factored t z w (NLAlib.generalizedNystrom A X P)) s := by
  exact two_writes (R := Oracle.generalizedNystromFactors) (cut := none) (k := p)
    (n := n) (l := l) (r := m) (p := p) hS rfl rfl rfl
    (fun X P => NLAlib.generalizedNystrom A X P)
    (fun hx hp hb hu hz hc =>
      Oracle.generalizedNystromFactors_writes h hx hp hb hu hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.rsvdFactors` from the tape. -/
def rsvdFactors : Routine Operation CmpTst :=
  one Oracle.rsvdFactors (.mul (.var 1) (.var 2))

/-- The factor product equals the matrix
$\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem rsvdFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore))
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := l
    Writes .total I τ rsvdFactors.body (Env.frame [m, n, l] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (NLAlib.rsvd A X)) s := by
  exact one_writes (R := Oracle.rsvdFactors) (cut := none) (k := l)
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.rsvd A X)
    (fun hx hb hz hc =>
      Oracle.rsvdFactors_writes h hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.nystromFactors` from the tape. -/
def nystromFactors : Routine Operation CmpTst :=
  one Oracle.nystromFactors (.mul (.var 0) (.var 1))

/-- The factor product equals the matrix
$\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem nystromFactors_writes [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := l
    Writes .total I τ nystromFactors.body (Env.frame [n, l] [(z, 0)])
      (Store.inBlock z 0 (n * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (NLAlib.nystrom H X)) s := by
  exact one_writes (R := Oracle.nystromFactors) (cut := none) (k := l)
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.nystrom H X)
    (fun hx hb hz hc =>
      Oracle.nystromFactors_writes h hH hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.rsiFactors` from the tape. -/
def rsiFactors : Routine Operation CmpTst :=
  one Oracle.rsiFactors (.mul (.var 1) (.var 2))

/-- The factor product equals the matrix
$\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem rsiFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q : ℕ)
    (hz : z < s.store.length)
    (hc : m * l + l * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := l
    Writes .total I τ rsiFactors.body (Env.frame [m, n, l, q] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (NLAlib.rsvd A ((Aᴴ * A) ^ q * X))) s := by
  exact one_writes (R := Oracle.rsiFactors) (cut := none) (k := l)
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.rsvd A ((Aᴴ * A) ^ q * X))
    (fun hx hb hz hc =>
      Oracle.rsiFactors_writes h q hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.nystromSIFactors` from the tape. -/
def nystromSIFactors : Routine Operation CmpTst :=
  one Oracle.nystromSIFactors (.mul (.var 0) (.var 1))

/-- The factor product equals the matrix
$\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem nystromSIFactors_writes [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian) (q : ℕ)
    (hz : z < s.store.length)
    (hc : n * l + l * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := l
    Writes .total I τ nystromSIFactors.body (Env.frame [n, l, q] [(z, 0)])
      (Store.inBlock z 0 (n * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (NLAlib.nystrom H (H ^ q * X))) s := by
  exact one_writes (R := Oracle.nystromSIFactors) (cut := none) (k := l)
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.nystrom H (H ^ q * X))
    (fun hx hb hz hc =>
      Oracle.nystromSIFactors_writes h hH q hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.nystromBKIFactors` from the tape. -/
def nystromBKIFactors : Routine Operation CmpTst :=
  one Oracle.nystromBKIFactors (.mul (.var 0) (.var 1))

/-- The factor product equals the matrix
$\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem nystromBKIFactors_writes [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q : ℕ)
    (hz : z < s.store.length)
    (hc : n * (q * l) + (q * l) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (q * l)
    Writes .total I τ nystromBKIFactors.body (Env.frame [n, l, q] [(z, 0)])
      (Store.inBlock z 0 (n * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (NLAlib.nystromBKI H X q)) s := by
  exact one_writes (R := Oracle.nystromBKIFactors) (cut := none) (k := (q * l))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.nystromBKI H X q)
    (fun hx hb hz hc =>
      Oracle.nystromBKIFactors_writes h hH q hx hb hz hc) hz hc

/-- Supply the sketches to `NLAlib.LowRank.Oracle.rbkiSumFactors` from the tape. -/
def rbkiSumFactors : Routine Operation CmpTst :=
  two Oracle.rbkiSumFactors (.mul (.var 1) (.var 2))
    (.mul (.var 1) (.var 3))

/-- The factor product equals the matrix
$\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem rbkiSumFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d : ℕ)
    (hz : z < s.store.length)
    (hc : m * (r * (p + l) + d * l) + (r * (p + l) + d * l) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let Z := block τ (s.pos + n * l) n p
    let w := (r * (p + l) + d * l)
    Writes .total I τ rbkiSumFactors.body (Env.frame [m, n, l, p, r, d] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l + n * p ∧
        Factored t z w (NLAlib.rbkiSum A X Z (r + d) r)) s := by
  exact two_writes (R := Oracle.rbkiSumFactors) (cut := none) (k := (r * (p + l) + d * l))
    (n := n) (l := l) (r := n) (p := p) hS rfl rfl rfl
    (fun X Z => NLAlib.rbkiSum A X Z (r + d) r)
    (fun hx hp hb hu hz hc =>
      Oracle.rbkiSumFactors_writes h r d hx hp hb hu hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.rbkiFactors` from the tape. -/
def rbkiFactors : Routine Operation CmpTst :=
  one Oracle.rbkiFactors (.mul (.var 1) (.var 2))

/-- The factor product equals the matrix
$\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem rbkiFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q : ℕ)
    (hz : z < s.store.length)
    (hc : m * (q * l) + (q * l) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (q * l)
    Writes .total I τ rbkiFactors.body (Env.frame [m, n, l, q] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        Factored t z w (NLAlib.rbki A X q)) s := by
  exact one_writes (R := Oracle.rbkiFactors) (cut := none) (k := (q * l))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.rbki A X q)
    (fun hx hb hz hc =>
      Oracle.rbkiFactors_writes h q hx hb hz hc) hz hc

/-- Supply the sketches to `NLAlib.LowRank.Oracle.lateGNFactors` from the tape. -/
def lateGNFactors : Routine Operation CmpTst :=
  two Oracle.lateGNFactors (.mul (.var 1) (.var 2))
    (.mul (.var 0) (.var 3))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{generalizedNystrom}(\mathbf{A},\mathbf{X},\mathbf{P})$. -/
theorem lateGNFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (capped m n p k) + (capped m n p k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let P := block τ (s.pos + n * l) m p
    let w := (capped m n p k)
    Writes .total I τ lateGNFactors.body (Env.frame [m, n, l, p, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l + m * p ∧
        BestFactors t z w k (NLAlib.generalizedNystrom A X P)) s := by
  exact two_writes (R := Oracle.lateGNFactors) (cut := (some k))
    (k := (capped m n p k))
    (n := n) (l := l) (r := m) (p := p) hS rfl rfl rfl
    (fun X P => NLAlib.generalizedNystrom A X P)
    (fun hx hp hb hu hz hc =>
      Oracle.lateGNFactors_writes h k hx hp hb hu hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.lateRSVDFactors` from the tape. -/
def lateRSVDFactors : Routine Operation CmpTst :=
  one Oracle.lateRSVDFactors (.mul (.var 1) (.var 2))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{rsvd}(\mathbf{A},\mathbf{X})$. -/
theorem lateRSVDFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped m n l k)
    Writes .total I τ lateRSVDFactors.body (Env.frame [m, n, l, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (NLAlib.rsvd A X)) s := by
  exact one_writes (R := Oracle.lateRSVDFactors) (cut := (some k))
    (k := (capped m n l k))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.rsvd A X)
    (fun hx hb hz hc =>
      Oracle.lateRSVDFactors_writes h k hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.lateNystromFactors` from the tape. -/
def lateNystromFactors : Routine Operation CmpTst :=
  one Oracle.lateNystromFactors (.mul (.var 0) (.var 1))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{nystrom}(\mathbf{H},\mathbf{X})$. -/
theorem lateNystromFactors_writes [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian) (k : ℕ)
    (hz : z < s.store.length)
    (hc : n * (capped n n l k) + (capped n n l k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped n n l k)
    Writes .total I τ lateNystromFactors.body (Env.frame [n, l, k] [(z, 0)])
      (Store.inBlock z 0 (n * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (NLAlib.nystrom H X)) s := by
  exact one_writes (R := Oracle.lateNystromFactors) (cut := (some k))
    (k := (capped n n l k))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.nystrom H X)
    (fun hx hb hz hc =>
      Oracle.lateNystromFactors_writes h hH k hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.lateRSIFactors` from the tape. -/
def lateRSIFactors : Routine Operation CmpTst :=
  one Oracle.lateRSIFactors (.mul (.var 1) (.var 2))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{rsvd}(\mathbf{A},(\mathbf{A}^{\mathsf{T}}\mathbf{A})^q\mathbf{X})$. -/
theorem lateRSIFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (capped m n l k) + (capped m n l k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped m n l k)
    Writes .total I τ lateRSIFactors.body (Env.frame [m, n, l, q, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (NLAlib.rsvd A ((Aᴴ * A) ^ q * X))) s := by
  exact one_writes (R := Oracle.lateRSIFactors) (cut := (some k))
    (k := (capped m n l k))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.rsvd A ((Aᴴ * A) ^ q * X))
    (fun hx hb hz hc =>
      Oracle.lateRSIFactors_writes h q k hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.lateNystromSIFactors` from the tape. -/
def lateNystromSIFactors : Routine Operation CmpTst :=
  one Oracle.lateNystromSIFactors (.mul (.var 0) (.var 1))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{nystrom}(\mathbf{H},\mathbf{H}^q\mathbf{X})$. -/
theorem lateNystromSIFactors_writes [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.IsHermitian) (q k : ℕ)
    (hz : z < s.store.length)
    (hc : n * (capped n n l k) + (capped n n l k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped n n l k)
    Writes .total I τ lateNystromSIFactors.body (Env.frame [n, l, q, k] [(z, 0)])
      (Store.inBlock z 0 (n * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (NLAlib.nystrom H (H ^ q * X))) s := by
  exact one_writes (R := Oracle.lateNystromSIFactors) (cut := (some k))
    (k := (capped n n l k))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.nystrom H (H ^ q * X))
    (fun hx hb hz hc =>
      Oracle.lateNystromSIFactors_writes h hH q k hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.lateNystromBKIFactors` from the tape. -/
def lateNystromBKIFactors : Routine Operation CmpTst :=
  one Oracle.lateNystromBKIFactors (.mul (.var 0) (.var 1))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{nystromBKI}(\mathbf{H},\mathbf{X},q)$. -/
theorem lateNystromBKIFactors_writes [IsBatchedOracle (I.link includeCore) H]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (hH : H.PosSemidef) (q k : ℕ)
    (hz : z < s.store.length)
    (hc : n * (capped n n (q * l) k) + (capped n n (q * l) k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped n n (q * l) k)
    Writes .total I τ lateNystromBKIFactors.body (Env.frame [n, l, q, k] [(z, 0)])
      (Store.inBlock z 0 (n * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (NLAlib.nystromBKI H X q)) s := by
  exact one_writes (R := Oracle.lateNystromBKIFactors) (cut := (some k))
    (k := (capped n n (q * l) k))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.nystromBKI H X q)
    (fun hx hb hz hc =>
      Oracle.lateNystromBKIFactors_writes h hH q k hx hb hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.lateRBKIFactors` from the tape. -/
def lateRBKIFactors : Routine Operation CmpTst :=
  one Oracle.lateRBKIFactors (.mul (.var 1) (.var 2))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{rbki}(\mathbf{A},\mathbf{X},q)$. -/
theorem lateRBKIFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (q k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (capped m n (q * l) k) + (capped m n (q * l) k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped m n (q * l) k)
    Writes .total I τ lateRBKIFactors.body (Env.frame [m, n, l, q, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (NLAlib.rbki A X q)) s := by
  exact one_writes (R := Oracle.lateRBKIFactors) (cut := (some k))
    (k := (capped m n (q * l) k))
    (n := n) (l := l) hS rfl rfl
    (fun X => NLAlib.rbki A X q)
    (fun hx hb hz hc =>
      Oracle.lateRBKIFactors_writes h q k hx hb hz hc) hz hc

/-- Supply the sketches to `NLAlib.LowRank.Oracle.lateRBKISumFactors` from the tape. -/
def lateRBKISumFactors : Routine Operation CmpTst :=
  two Oracle.lateRBKISumFactors (.mul (.var 1) (.var 2))
    (.mul (.var 1) (.var 3))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{rbkiSum}(\mathbf{A},\mathbf{X},\mathbf{Z},r+d,r)$. -/
theorem lateRBKISumFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (r d k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (capped m n (r * (p + l) + d * l) k) +
        (capped m n (r * (p + l) + d * l) k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let Z := block τ (s.pos + n * l) n p
    let w := (capped m n (r * (p + l) + d * l) k)
    Writes .total I τ lateRBKISumFactors.body (Env.frame [m, n, l, p, r, d, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l + n * p ∧
        BestFactors t z w k (NLAlib.rbkiSum A X Z (r + d) r)) s := by
  exact two_writes (R := Oracle.lateRBKISumFactors) (cut := (some k))
    (k := (capped m n (r * (p + l) + d * l) k))
    (n := n) (l := l) (r := n) (p := p) hS rfl rfl rfl
    (fun X Z => NLAlib.rbkiSum A X Z (r + d) r)
    (fun hx hp hb hu hz hc =>
      Oracle.lateRBKISumFactors_writes h r d k hx hp hb hu hz hc) hz hc

/-- Supply the sketch to `NLAlib.LowRank.Oracle.earlyLateRSVDFactors` from the tape. -/
def earlyLateRSVDFactors : Routine Operation CmpTst :=
  one Oracle.earlyLateRSVDFactors (.mul (.var 1) (.var 2))

/-- The factor product equals a best rank-$k$ approximation to
$\mathsf{earlyTruncatedRSVD}(\mathbf{A},\mathbf{X},j)$. -/
theorem earlyLateRSVDFactors_writes [IsBatchedOracle (I.link includeCore) A]
    (hS : IsSample I) (h : ExactLocal (I.link includeCore)) (j k : ℕ)
    (hz : z < s.store.length)
    (hc : m * (capped m n (retained m l j) k) +
        (capped m n (retained m l j) k) * n ≤ s.store.len z) :
    let X := block τ s.pos n l
    let w := (capped m n (retained m l j) k)
    Writes .total I τ earlyLateRSVDFactors.body (Env.frame [m, n, l, j, k] [(z, 0)])
      (Store.inBlock z 0 (m * w + w * n))
      (fun t => t.pos = s.pos + n * l ∧
        BestFactors t z w k (earlyTruncatedRSVD A X j)) s := by
  exact one_writes (R := Oracle.earlyLateRSVDFactors) (cut := (some k))
    (k := (capped m n (retained m l j) k))
    (n := n) (l := l) hS rfl rfl
    (fun X => earlyTruncatedRSVD A X j)
    (fun hx hb hz hc =>
      Oracle.earlyLateRSVDFactors_writes h j k hx hb hz hc) hz hc

end NLAlib.LowRank.Gaussian
