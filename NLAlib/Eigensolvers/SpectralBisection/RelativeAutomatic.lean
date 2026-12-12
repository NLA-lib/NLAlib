/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Alg
public import NLAlib.Eigensolvers.SpectralSubdivision.Scalar
public import NLAlib.Eigensolvers.Schur.NormEstimate
public import NLAlib.Ops.Profiles.StdModelCalls
public import NLAlib.Ops.Blas.Fill
public import NLAlib.Ops.Scalar.LogTwo

/-!
# Automatic Hermitian bisection with relative scalar errors

The same dense program can run with supplied kernels or after scalar expansion.
The two size capacities bound budget selection and are independent of the real word model.

## Main results

* `NLAlib.SpectralBisection.RelativeAutomatic.run_resources`
  bounds the work and scratch of a completed scalar run.
-/

@[expose] public section
namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops

/-- Copy the smaller of two stored real values. -/
def minimum : Stmt DenseOp ScalarIndex.Queries := ops% [] (x, y) → (z) {
  if (Has.inj CmpTst.le) [] (x, y) { call (DenseOp.scalar .copy) [] (x) → (z) }
  else { call (DenseOp.scalar .copy) [] (y) → (z) }
}

/-- Count successive doublings up to the configured capacity. Reject exhaustion if the
target is still above the last value. Two extra levels provide slack in the schedule. -/
def logBudget : Stmt DenseOp ScalarIndex.Queries := ops% [fuel] (x) → (z) {
  let power ← alloc 1;
  let j ← alloc 1;
  run ceilLogTwo [fuel] (x, power, j);
  if (Has.inj CmpTst.lt) [] (power, x) { abort } else {
    call (DenseOp.scalar (.lit 2)) [] () → (power);
    call (DenseOp.scalar .add) [] (j, power) → (z)
  }
}

/-- Compute all five inner parameters with scalar calls, comparisons and counted doublings. -/
def schedule : Stmt DenseOp ScalarIndex.Queries := ops% [n, fuel] (delta, prob) → (par, L, cap) {
  let t ← alloc 65;
  call (Has.inj IndexOp.toScalar) [n] () → (t);
  call (DenseOp.scalar (.lit 1)) [] () → (par);
  call (DenseOp.scalar (.lit 2)) [] () → (t[2]);
  call (DenseOp.scalar (.lit 5)) [] () → (t[3]);
  call (DenseOp.scalar (.lit 64)) [] () → (t[4]);
  call (DenseOp.scalar (.lit 52)) [] () → (t[5]);
  call (DenseOp.scalar (.lit 96)) [] () → (t[6]);
  call (DenseOp.scalar (.lit 12)) [] () → (t[7]);
  call (DenseOp.scalar (.lit 16)) [] () → (t[8]);
  call (DenseOp.scalar (.lit (3/4))) [] () → (t[9]);
  call (DenseOp.scalar (.lit (1/65536))) [] () → (t[10]);
  call (DenseOp.scalar (.lit (5/2))) [] () → (t[11]);
  -- Inner tolerance and maximum depth.
  call (DenseOp.scalar .sqrt) [] (t) → (t[12]);
  call (DenseOp.scalar .add) [] (t[12], par) → (t[14]);
  call (DenseOp.scalar .mul) [] (t[4], t[14]) → (t[15]);
  call (DenseOp.scalar .div) [] (delta, t[15]) → (t[16]);
  run minimum [] (t[10], t[16], par[1]);
  call (DenseOp.scalar .div) [] (par, par[1]) → (t[18]);
  run logBudget [fuel] (t[18], t[19]);
  call (DenseOp.scalar .add) [] (t[19], t[3]) → (L);
  -- Threshold denominator and numerator, followed by a stored threshold.
  call (DenseOp.scalar .add) [] (L, par) → (t[22]);
  run minimum [] (t, t[22], t[23]);
  call (DenseOp.scalar .mul) [] (t, t[23]) → (t[24]);
  call (DenseOp.scalar (.lit 3)) [] () → (t[25]);
  run minimum [] (t, t[25], t[26]);
  call (DenseOp.scalar .mul) [] (t[24], t[26]) → (t[27]);
  call (DenseOp.scalar .sqrt) [] (t[27]) → (t[28]);
  call (DenseOp.scalar .mul) [] (t[6], t[24]) → (t[29]);
  call (DenseOp.scalar .div) [] (t[29], prob) → (t[30]);
  run logBudget [fuel] (t[30], t[31]);
  call (DenseOp.scalar .sqrt) [] (t[31]) → (t[32]);
  call (DenseOp.scalar .sqrt) [] (t[2]) → (t[33]);
  call (DenseOp.scalar .mul) [] (t[2], t[33]) → (t[34]);
  call (DenseOp.scalar .mul) [] (t[34], t[12]) → (t[35]);
  call (DenseOp.scalar .add) [] (t[35], t[32]) → (t[36]);
  call (DenseOp.scalar .mul) [] (L, L) → (t[37]);
  call (DenseOp.scalar .mul) [] (t[5], t[37]) → (t[38]);
  call (DenseOp.scalar .mul) [] (t[2], L) → (t[39]);
  call (DenseOp.scalar .sub) [] (t[39], par) → (t[40]);
  call (DenseOp.scalar .mul) [] (t[38], t[40]) → (t[41]);
  call (DenseOp.scalar .mul) [] (t[41], t[28]) → (t[42]);
  call (DenseOp.scalar .mul) [] (t[42], t[36]) → (t[43]);
  call (DenseOp.scalar .sub) [] (L, par) → (t[44]);
  call (DenseOp.scalar .mul) [] (t[44], t[44]) → (t[45]);
  call (DenseOp.scalar .mul) [] (t[45], par[1]) → (t[46]);
  call (DenseOp.scalar .sqrt) [] (prob) → (t[47]);
  call (DenseOp.scalar .mul) [] (t[46], t[47]) → (t[48]);
  call (DenseOp.scalar .div) [] (t[48], t[43]) → (t[49]);
  call (DenseOp.scalar .mul) [] (t[9], t[49]) → (par[2]);
  -- Newton–Schulz iteration cap at the stored sign threshold.
  call (DenseOp.scalar .mul) [] (t[7], t) → (t[52]);
  call (DenseOp.scalar .mul) [] (t[52], L) → (t[53]);
  call (DenseOp.scalar .mul) [] (t[53], t[22]) → (t[54]);
  call (DenseOp.scalar .div) [] (t[54], prob) → (t[55]);
  run logBudget [fuel] (t[55], t[56]);
  call (DenseOp.scalar .mul) [] (t[2], t[56]) → (t[57]);
  call (DenseOp.scalar .mul) [] (t[8], t) → (t[58]);
  call (DenseOp.scalar .div) [] (t[58], par[2]) → (t[59]);
  run logBudget [fuel] (t[59], t[60]);
  run logBudget [fuel] (t[60], t[61]);
  call (DenseOp.scalar .add) [] (t[11], t[57]) → (t[62]);
  call (DenseOp.scalar .add) [] (t[62], t[61]) → (t[63]);
  call (DenseOp.scalar .add) [] (t[63], t[2]) → (cap)
}

/-- Divide in magnitude and restore the sign so conjugate entries round symmetrically. -/
def normalize : Stmt DenseOp ScalarIndex.Queries := ops% [len] (a, scale) → (b) {
  for i < len {
    if (Has.inj CmpTst.isPos) [] (a[i]) { call (DenseOp.scalar .div) [] (a[i], scale) → (b[i]) }
    else {
      call (DenseOp.scalar .neg) [] (a[i]) → (b[i]);
      call (DenseOp.scalar .div) [] (b[i], scale) → (b[i]);
      call (DenseOp.scalar .neg) [] (b[i]) → (b[i])
    }
  }
}

/-- Read the computed limits, solve on the normalized matrix, and restore the eigenvalue units. -/
def solveAndRescale : Stmt DenseOp ScalarIndex.Queries :=
  ops% [n, a, b] (B, par, limits, scale) → (Q, eig) {
    let depth ← index (Has.inj IdxTst.toNat) (limits) ≤ n + a + 32;
    let steps ← index (Has.inj IdxTst.toNat) (limits[1]) ≤ 16 * a + 32 * n + 8 * b + 512;
    run (bisectionProgram (Op := DenseOp) (Tst := ScalarIndex.Queries)).body
      [n, depth, steps] (B, par, Q, eig);
    run (scalarBroadcast (DenseOp.scalar .mul)) [n] (eig, scale, eig)
  }

/-- Whole solver on a resident complex matrix and two real requests, with supplied kernels. -/
def dense : Program DenseOp ScalarIndex.Queries 3 5 := ⟨ops% [n, a, b] (A, delta, prob) → (Q, eig) {
  let z ← alloc 1;
  run Schur.frobNormStage [n] (A, z);
  if (Has.inj CmpTst.isZero) [] (z) {
    run PairMatrix.identityRoutine [n] (Q);
    run (fillMap (DenseOp.scalar (.lit 0))) [n] (eig)
  } else {
    let scale ← alloc 1;
    let B ← alloc (2 * n * n);
    let par ← alloc 3;
    let limits ← alloc 2;
    call (DenseOp.scalar .add) [] (z, z) → (scale);
    call (DenseOp.scalar .add) [] (scale, scale) → (scale);
    run normalize [2 * n * n] (A, scale, B);
    run schedule [n, 32 * (n + a + b + 16)] (delta, prob, par, limits, limits[1]);
    run solveAndRescale [n, a, b] (B, par, limits, scale, Q, eig)
  }
}⟩

/-- The same driver with classical matrix multiplication and full Givens QR. -/
def scalar : Program SpectralSubdivision.ScalarOperation ScalarIndex.Queries 3 5 :=
  dense.link SpectralSubdivision.scalarTable

/-- Every call including automatic setup belongs to the scalar, sampling and index catalog. -/
theorem scalar_stdCalls : StdModel.checkCalls scalar StdModel.CallGroups.sampled = true := by rfl

/-- Unit work per primitive instruction and no primitive scratch after expanding matrix kernels. -/
def resources : ResourceModel SpectralSubdivision.ScalarOperation ScalarIndex.Queries :=
  { ScalarIndex.resources with
    operation := fun
      | .inl (.inl o) => Dense.signature (.scalar o)
      | .inl (.inr o) => Dense.signature (.sample o)
      | .inr o => Dense.signature (.index o)
    workspace := fun _ _ => 0
    operationWork := fun _ _ => 1
    operationSpan := fun _ _ => 1
    operation_span_le := fun _ _ => le_rfl }

/-- The scalar implementation's primitive operands have the declared storage signatures. -/
theorem scalar_wellTyped : scalar.wellTyped resources (fun _ => .cell) = true := by rfl

/-- The dense version checks for every choice of kernel prices and scratch bounds. -/
theorem dense_wellTyped (w v : MatrixOp → List ℕ → ℕ) :
    dense.wellTyped (Dense.resources w v) (fun _ => .cell) = true := by rfl

/-- Real-valued scalar functions with the library relative-error contract. -/
structure Arithmetic (u : ℝ) where
  /-- Functions used for each scalar call. -/
  machine : Machine ℝ
  /-- A uniform relative bound on those functions. -/
  accurate : StdModel u id machine
  /-- Nonnegative relative allowance. -/
  nonnegative : 0 ≤ u

/-- Each of the two rounded doublings grows a nonnegative estimate by at least 3/2
when unit roundoff is at most 1/4. A half-relative lower Frobenius estimate thus gives
a strict positive radius for every nonzero input norm. -/
theorem radius_lower {u f z : ℝ} (F : Arithmetic u) (hu : u ≤ 1 / 4)
    (hf : 0 ≤ f) (hz : f / 2 ≤ z) :
    9 * f / 8 ≤ F.machine.add (F.machine.add z z) (F.machine.add z z) := by
  have step (x : ℝ) (hx : 0 ≤ x) : 3 * x / 2 ≤ F.machine.add x x := by
    have h := F.accurate.add x x
    change |F.machine.add x x - (x + x)| ≤ u * |x + x| at h
    rw [abs_of_nonneg (add_nonneg hx hx)] at h
    have h' := (abs_le.mp h).1
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hx]
  have ha := step z (by linarith)
  have hb := step (F.machine.add z z) (by linarith)
  linarith

/-- The scalar reference interpreter reads draws from the tape and compares stored reals. -/
noncomputable def interp {u : ℝ} (F : Arithmetic u) :
    Interp SpectralSubdivision.ScalarOperation ScalarIndex.Queries ℝ :=
  { ScalarIndex.interp F.machine id with
    call := (Interp.ofFns (Tst := ScalarIndex.Queries) (fun o => match o with
      | .inl (.inl q) => F.machine.fn q
      | .inl (.inr (SampleOp.draw stream)) => BlockFn.draw stream
      | .inr q => F.machine.indexOperation q)).call }

/-- Five resident buffers. Packing interleaves complex components without arithmetic. -/
def memory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) : Mem ℝ :=
  ⟨[(matrixWords A).map some, [some δ], [some p],
    List.replicate (2 * (n * n)) none, List.replicate n none], 0⟩

/-- Execute the scalar routine in relative arithmetic with fixed request capacities. -/
noncomputable def run {u : ℝ} (F : Arithmetic u) (a b : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) (τ : Tape ℝ) :=
  exec scalar (interp F) resources (fun _ => .cell) τ ![n, a, b] (memory A δ p)

/-- Run with supplied matrix kernels and their dimension-dependent prices and workspace. -/
noncomputable def runDense {u : ℝ} (F : Arithmetic u) (a b : ℕ)
    (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    (work space : MatrixOp → List ℕ → ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (δ p : ℝ) (τ : Tape ℝ) :=
  exec dense (denseInterp F.machine id (EntryCodec.pair ℝ) mm qr)
    (Dense.resources work space) (fun _ => .cell) τ ![n, a, b] (memory A δ p)

private theorem priced_static {O Q : Type} {r b : ℕ} {prog : Program O Q r b}
    {I : Interp O Q ℝ} {R : ResourceModel O Q} {fmts : Fin b → StorageFormat}
    {τ : Tape ℝ} {d : Fin r → ℕ} {m : Mem ℝ} {st}
    (h : exec prog I R fmts τ d m = some st) :
    R.work st.cost ≤ R.work (staticCost prog d) ∧ st.peak ≤ staticPeak R prog d := by
  obtain ⟨hc, hp⟩ := exec_static h
  exact ⟨R.work_mono hc, hp⟩

/-- Bound total priced work and peak scratch of a completed execution, including the schedule. -/
theorem run_resources {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {δ p : ℝ} {τ : Tape ℝ} {st}
    (h : run F a b A δ p τ = some st) :
    resources.work st.cost ≤ resources.work (staticCost scalar ![n, a, b]) ∧
    st.peak ≤ staticPeak resources scalar ![n, a, b] :=
  priced_static (prog := scalar) (R := resources) h

/-- Dimension-priced work and scratch for the full supplied-kernel driver. -/
theorem runDense_resources {u : ℝ} {F : Arithmetic u} {a b n : ℕ}
    {mm : MatMulMap (ℝ × ℝ)} {qr : QRMap (ℝ × ℝ)} {w v} {A : Matrix (Fin n) (Fin n) ℂ}
    {δ p : ℝ} {τ : Tape ℝ} {st} (h : runDense F a b mm qr w v A δ p τ = some st) :
    (Dense.resources w v).work st.cost ≤ (Dense.resources w v).work (staticCost dense ![n, a, b]) ∧
    st.peak ≤ staticPeak (Dense.resources w v) dense ![n, a, b] :=
  priced_static (prog := dense) (R := Dense.resources w v) h

end NLAlib.SpectralBisection.RelativeAutomatic
