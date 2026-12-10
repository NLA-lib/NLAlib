/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.Schedule
public import NLAlib.Ops.Blas.Fill

/-!
# Counted automatic Frobenius scaling for Hermitian bisection

The schedule uses exact elementary parameter arithmetic with explicit conversion to working
precision. Every operation occupies its own instruction in the program. The matrix and both
requested scalar parameters enter through buffers. The random tape is the executor's tape.

## Main results

* `NLAlib.SpectralBisection.automaticDenseProgram` includes the scalar schedule and both
  Frobenius-scale conversions in the dense bisection execution.
* `NLAlib.SpectralBisection.automaticDenseProgram_resources` bounds the complete execution's
  operation count, priced work and peak memory.
-/

@[expose] public section
namespace NLAlib.SpectralBisection
open Ops

/-- Elementary exact real functions used to plan the finite precision computation. -/
inductive ParameterUnary where
  /-- Square root. -/
  | sqrt
  /-- Floor, clipped at zero. -/
  | floor
  /-- Ceiling, clipped at zero. -/
  | ceil
  /-- Natural logarithm. -/
  | log
  /-- Base-two logarithm. -/
  | logTwo
  /-- Real exponential. -/
  | exp
  /-- Dyadic upper scale of a nonnegative norm word, preserving zero. -/
  | binaryScale
  /-- Convert a real input to its stored working-precision word. -/
  | round
  deriving DecidableEq

/-- Elementary two-argument functions in the parameter evaluator. -/
inductive ParameterBinary where
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division. -/
  | div
  /-- Minimum. -/
  | min
  deriving DecidableEq

/-- Operations charged in addition to the dense numerical instructions. -/
inductive ParameterOp where
  /-- Load an exact rational constant. -/
  | constant (value : ℚ)
  /-- Evaluate a one-argument function. -/
  | unary (f : ParameterUnary)
  /-- Evaluate a two-argument function. -/
  | binary (f : ParameterBinary)
  deriving DecidableEq

/-- Semantics of each elementary parameter operation on real words. -/
noncomputable def ParameterOp.function (round : ℝ → ℝ) : ParameterOp → BlockFn ℝ
  | .constant q => .const (q : ℝ)
  | .unary f => .un fun x => some <| match f with
    | .sqrt => Real.sqrt x
    | .floor => (⌊x⌋₊ : ℝ)
    | .ceil => (⌈x⌉₊ : ℝ)
    | .log => Real.log x
    | .logTwo => Real.logb 2 x
    | .exp => Real.exp x
    | .binaryScale => if x = 0 then 0 else (2 : ℝ) ^ (Int.log 2 x + 2)
    | .round => round x
  | .binary f => .bin fun x y => some <| match f with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .div => x / y
    | .min => min x y

variable {Op Tst : Type} [Has ParameterOp Op]

/-- Each parameter instruction returns the elementary function applied to its input words. -/
def ParameterContracts (I : Interp Op Tst ℝ) (round : ℝ → ℝ) : Prop :=
  ∀ f : ParameterOp, I.IsFn .total (Has.inj f) (f.function round) AnyOperands

/-- Compute the unit radius, inner tolerance and stored threshold, depth and iteration cap. -/
def automaticSchedule [Has IndexOp Op] : Stmt Op Tst := ops% [n] (delta, prob) → (par, L, cap) {
  let t ← alloc 65;
  call (Has.inj IndexOp.toScalar) [n] () → (t);
  call (Has.inj (ParameterOp.constant 1)) [] () → (par);
  call (Has.inj (ParameterOp.constant 2)) [] () → (t[2]);
  call (Has.inj (ParameterOp.constant 5)) [] () → (t[3]);
  call (Has.inj (ParameterOp.constant 64)) [] () → (t[4]);
  call (Has.inj (ParameterOp.constant 52)) [] () → (t[5]);
  call (Has.inj (ParameterOp.constant 96)) [] () → (t[6]);
  call (Has.inj (ParameterOp.constant 12)) [] () → (t[7]);
  call (Has.inj (ParameterOp.constant 16)) [] () → (t[8]);
  call (Has.inj (ParameterOp.constant (3/4))) [] () → (t[9]);
  call (Has.inj (ParameterOp.constant (1/32768))) [] () → (t[10]);
  call (Has.inj (ParameterOp.constant (5/2))) [] () → (t[11]);
  -- Inner tolerance and maximum depth.
  call (Has.inj (ParameterOp.unary .sqrt)) [] (t) → (t[12]);
  call (Has.inj (ParameterOp.unary .floor)) [] (t[12]) → (t[13]);
  call (Has.inj (ParameterOp.binary .add)) [] (t[13], par) → (t[14]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[4], t[14]) → (t[15]);
  call (Has.inj (ParameterOp.binary .div)) [] (delta, t[15]) → (t[16]);
  call (Has.inj (ParameterOp.binary .min)) [] (t[10], t[16]) → (par[1]);
  call (Has.inj (ParameterOp.binary .div)) [] (par, par[1]) → (t[18]);
  call (Has.inj (ParameterOp.unary .logTwo)) [] (t[18]) → (t[19]);
  call (Has.inj (ParameterOp.unary .ceil)) [] (t[19]) → (t[20]);
  call (Has.inj (ParameterOp.binary .add)) [] (t[20], t[3]) → (L);
  -- Threshold denominator and numerator, followed by conversion to working precision.
  call (Has.inj (ParameterOp.binary .add)) [] (L, par) → (t[22]);
  call (Has.inj (ParameterOp.binary .min)) [] (t, t[22]) → (t[23]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t, t[23]) → (t[24]);
  call (Has.inj (ParameterOp.unary .exp)) [] (par) → (t[25]);
  call (Has.inj (ParameterOp.binary .min)) [] (t, t[25]) → (t[26]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[24], t[26]) → (t[27]);
  call (Has.inj (ParameterOp.unary .sqrt)) [] (t[27]) → (t[28]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[6], t[24]) → (t[29]);
  call (Has.inj (ParameterOp.binary .div)) [] (t[29], prob) → (t[30]);
  call (Has.inj (ParameterOp.unary .log)) [] (t[30]) → (t[31]);
  call (Has.inj (ParameterOp.unary .sqrt)) [] (t[31]) → (t[32]);
  call (Has.inj (ParameterOp.unary .sqrt)) [] (t[2]) → (t[33]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[2], t[33]) → (t[34]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[34], t[12]) → (t[35]);
  call (Has.inj (ParameterOp.binary .add)) [] (t[35], t[32]) → (t[36]);
  call (Has.inj (ParameterOp.binary .mul)) [] (L, L) → (t[37]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[5], t[37]) → (t[38]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[2], L) → (t[39]);
  call (Has.inj (ParameterOp.binary .sub)) [] (t[39], par) → (t[40]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[38], t[40]) → (t[41]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[41], t[28]) → (t[42]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[42], t[36]) → (t[43]);
  call (Has.inj (ParameterOp.binary .sub)) [] (L, par) → (t[44]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[44], t[44]) → (t[45]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[45], par[1]) → (t[46]);
  call (Has.inj (ParameterOp.unary .sqrt)) [] (prob) → (t[47]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[46], t[47]) → (t[48]);
  call (Has.inj (ParameterOp.binary .div)) [] (t[48], t[43]) → (t[49]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[9], t[49]) → (t[50]);
  call (Has.inj (ParameterOp.unary .round)) [] (t[50]) → (par[2]);
  -- Newton–Schulz iteration cap at the stored sign threshold.
  call (Has.inj (ParameterOp.binary .mul)) [] (t[7], t) → (t[52]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[52], L) → (t[53]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[53], t[22]) → (t[54]);
  call (Has.inj (ParameterOp.binary .div)) [] (t[54], prob) → (t[55]);
  call (Has.inj (ParameterOp.unary .logTwo)) [] (t[55]) → (t[56]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[2], t[56]) → (t[57]);
  call (Has.inj (ParameterOp.binary .mul)) [] (t[8], t) → (t[58]);
  call (Has.inj (ParameterOp.binary .div)) [] (t[58], par[2]) → (t[59]);
  call (Has.inj (ParameterOp.unary .logTwo)) [] (t[59]) → (t[60]);
  call (Has.inj (ParameterOp.unary .logTwo)) [] (t[60]) → (t[61]);
  call (Has.inj (ParameterOp.binary .add)) [] (t[11], t[57]) → (t[62]);
  call (Has.inj (ParameterOp.binary .add)) [] (t[62], t[61]) → (t[63]);
  call (Has.inj (ParameterOp.unary .ceil)) [] (t[63]) → (cap)
}

/-- Apply a two-input parameter operation to every entry of a vector in place with
one fixed scalar word. The Boolean selects the position of the fixed operand. -/
def parameterMapWithWord (f : ParameterBinary) (wordFirst : Bool) : Stmt Op Tst :=
  if wordFirst then ops% [n] (x, w) → () {
    for i < n { call (Has.inj (ParameterOp.binary f)) [] (w, x[i]) → (x[i]) }
  } else ops% [n] (x, w) → () {
    for i < n { call (Has.inj (ParameterOp.binary f)) [] (x[i], w) → (x[i]) }
  }

/-- Run the full driver using the two capacity bounds of the input format. -/
def automaticBisectionProgram [Has ScalarOp Op] [Has IndexOp Op] [Has MatrixOp Op]
    [Has SampleOp Op] [Has CmpTst Tst] [Has IdxTst Tst] : Program Op Tst 3 5 := ⟨
  ops% [n, a, b] (A, delta, prob) → (Q, eig) {
    let par ← alloc 3;
    let limits ← alloc 2;
    let B ← alloc (2 * (n * n));
    let z ← alloc 1;
    let scale ← alloc 1;
    run automaticSchedule [n] (delta, prob, par, limits, limits[1]);
    run (unaryMap (Has.inj ScalarOp.copy)) [2 * (n * n)] (A, B);
    run Schur.frobNormStage [n] (B, z);
    call (Has.inj (ParameterOp.unary .binaryScale)) [] (z) → (scale);
    if (Has.inj CmpTst.isZero) [] (scale) {
      run PairMatrix.identityRoutine [n] (Q);
      run (fillMap (Has.inj (ScalarOp.lit 0))) [n] (eig)
    } else {
      run (parameterMapWithWord .div false) [2 * (n * n)] (B, scale);
      let depth ← index (Has.inj IdxTst.toNat) (limits) ≤ n + a + 20;
      let steps ← index (Has.inj IdxTst.toNat) (limits[1]) ≤ 8 * a + 16 * n + 4 * b + 200;
      run (solve node) [n, depth, steps] (B, par, Q, eig);
      run (parameterMapWithWord .mul true) [n] (eig, scale)
    }
  }⟩

/-- Dense numerical instructions extended with the elementary parameter arithmetic. -/
abbrev AutomaticOp := DenseOp ⊕ ParameterOp

/-- Scalar arithmetic uses the dense side of the automatic signature. -/
scoped instance automaticScalar : Has ScalarOp AutomaticOp := Has.sumLeft _ _ _ inferInstance

/-- Dimension literals and copies use the dense side of the automatic signature. -/
scoped instance automaticIndex : Has IndexOp AutomaticOp := Has.sumLeft _ _ _ inferInstance

/-- The automatic signature uses the dense sampling operations. -/
scoped instance automaticSample : Has SampleOp AutomaticOp := Has.sumLeft _ _ _ inferInstance

/-- The automatic signature uses the dense matrix kernels. -/
scoped instance automaticMatrix : Has MatrixOp AutomaticOp := Has.sumLeft _ _ _ inferInstance

/-- The automatic solver at the dense scalar, matrix, sampling and parameter signature. -/
def automaticDenseProgram : Program AutomaticOp (CmpTst ⊕ IdxTst) 3 5 :=
  automaticBisectionProgram

/-- Execute the dense numerical instructions with the given interpreter and the schedule
instructions with the elementary parameter functions. Both share the same word store. -/
noncomputable def automaticInterp (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (round : ℝ → ℝ) : Interp AutomaticOp (CmpTst ⊕ IdxTst) ℝ where
  call := Sum.elim I.call (Interp.ofFns (Tst := CmpTst ⊕ IdxTst)
    (fun f : ParameterOp => f.function round)).call
  test := I.test
  index := I.index

/-- The extended dense interpreter realizes the specified parameter operations. -/
theorem automaticInterp_parameterContracts (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ)
    (round : ℝ → ℝ) : ParameterContracts (automaticInterp I round) round := by
  intro f
  exact Interp.ofFns_isFn (Tst := CmpTst ⊕ IdxTst)
    (fun g : ParameterOp => g.function round) .total f AnyOperands

/-- Charges the supplied matrix kernels, scalar parameter operations, and every dynamic
instruction. Parameter prices and auxiliary workspace refer to one call of the named operation. -/
def automaticResources (matrixWork matrixSpace : MatrixOp → List ℕ → ℕ)
    (parameterWork parameterSpace : ParameterOp → ℕ) :
    ResourceModel AutomaticOp (CmpTst ⊕ IdxTst) :=
  let R := Dense.resources matrixWork matrixSpace
  { formats := R.formats
    operation := Sum.elim R.operation fun f => match f with
      | .constant _ => ⟨[], [.cell]⟩
      | .unary _ => ⟨[.cell], [.cell]⟩
      | .binary _ => ⟨[.cell, .cell], [.cell]⟩
    testInputs := R.testInputs
    indexInputs := R.indexInputs
    workspace := Sum.elim R.workspace (fun f _ => parameterSpace f)
    queryWorkspace := R.queryWorkspace
    operationWork := Sum.elim R.operationWork (fun f _ => parameterWork f)
    operationSpan := Sum.elim R.operationSpan (fun f _ => parameterWork f)
    queryWork := R.queryWork
    querySpan := R.querySpan
    coreWork := R.coreWork
    coreSpan := R.coreSpan
    operation_span_le := fun o ds => by
      cases o with
      | inl f => exact R.operation_span_le f ds
      | inr _ => exact le_rfl
    query_span_le := R.query_span_le
    core_span_le := R.core_span_le }

/-- A matrix whose real and imaginary components are already words of the selected
working format. The fixed-point witnesses have no execution cost. -/
abbrev StoredMatrix (round : ℝ → ℝ) (n : ℕ) :=
  Matrix (Fin n) (Fin n) ({x : ℝ // round x = x} × {x : ℝ // round x = x})

/-- Mathematical values of the stored words, used in accuracy statements. -/
def StoredMatrix.decode {round : ℝ → ℝ} {n : ℕ} (A : StoredMatrix round n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ⟨(A i j).1.val, (A i j).2.val⟩

/-- The reference input loader fixes a decoded stored matrix componentwise. -/
theorem StoredMatrix.load_decode {round : ℝ → ℝ} {n : ℕ} (A : StoredMatrix round n) :
    FrobeniusScaling.load round A.decode = A.decode := by
  ext i j
  exact Complex.ext (A i j).1.property (A i j).2.property

/-- Input entries and the two scalar requests are resident. The two output buffers reserve
the full basis and the real eigenvalue vector. The working copy preserves the input words. -/
def automaticMemory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℚ) (p : ℝ) : Mem ℝ :=
  ⟨[(matrixWords A).map some, [some (δ : ℝ)], [some p],
    List.replicate (2 * (n * n)) none, List.replicate n none], 0⟩

/-- The five external buffers occupy two square complex matrices, a real vector, and
two parameter words. -/
theorem automaticMemory_resident {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (δ : ℚ) (p : ℝ) :
    automaticDenseProgram.residentBytes (fun _ => .cell) (automaticMemory A δ p) =
      4 * (n * n) + n + 2 := by
  simp [Program.residentBytes, automaticMemory, List.ofFn_succ, Store.len, StorageFormat.cell,
    StorageFormat.bytes]
  omega

/-- The full program passes the format checker for all parameter and matrix cost assignments. -/
theorem automaticDenseProgram_wellTyped (matrixWork matrixSpace : MatrixOp → List ℕ → ℕ)
    (parameterWork parameterSpace : ParameterOp → ℕ) :
    automaticDenseProgram.wellTyped (automaticResources matrixWork matrixSpace
      parameterWork parameterSpace) (fun _ => .cell) = true := by
  rfl

/-- Counts, priced work, and resident-plus-peak memory for every completed run of the
full automatic driver. The resource bounds are the syntax-derived budgets at the input sizes. -/
theorem automaticDenseProgram_resources {K : Type} {I : Interp AutomaticOp (CmpTst ⊕ IdxTst) K}
    {R : ResourceModel AutomaticOp (CmpTst ⊕ IdxTst)} {formats : Fin 5 → StorageFormat}
    {τ : Tape K} {d : Fin 3 → ℕ} {m : Mem K}
    {st : St (AutomaticOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) K}
    (run : exec automaticDenseProgram I R formats τ d m = some st) :
    st.cost ≤ staticCost automaticDenseProgram d ∧
    R.work st.cost ≤ R.work (staticCost automaticDenseProgram d) ∧
    automaticDenseProgram.residentBytes formats m + st.peak ≤
      automaticDenseProgram.residentBytes formats m + staticPeak R automaticDenseProgram d := by
  obtain ⟨count, peak⟩ := exec_static run
  exact ⟨count, R.work_mono count, Nat.add_le_add_left peak _⟩

/-- Input-format limits and prices for one execution model. Positive requests have
$\delta \ge 2^{-a}$ and $p \ge 2^{-b}$ in a format with exponent limits $a,b$. -/
structure AutomaticProfile where
  /-- Lower exponent limit for positive accuracy requests. -/
  accuracyExponent : ℕ
  /-- Lower exponent limit for positive failure probabilities. -/
  failureExponent : ℕ
  /-- Work of each dense matrix primitive at the indicated dimensions. -/
  matrixWork : MatrixOp → List ℕ → ℕ
  /-- Temporary word cells required by each matrix primitive. -/
  matrixSpace : MatrixOp → List ℕ → ℕ
  /-- Work of each parameter operation, including exact elementary functions. -/
  parameterWork : ParameterOp → ℕ
  /-- Temporary word cells required by each parameter operation. -/
  parameterSpace : ParameterOp → ℕ

/-- The full execution model fixed by the profile. -/
def AutomaticProfile.resources (F : AutomaticProfile) :=
  automaticResources F.matrixWork F.matrixSpace F.parameterWork F.parameterSpace

/-- The program knows the matrix order and the supported exponent ranges of its scalar ports. -/
def AutomaticProfile.dims (F : AutomaticProfile) (n : ℕ) : Fin 3 → ℕ :=
  ![n, F.accuracyExponent, F.failureExponent]

/-- Run the automatic solver on the input matrix, accuracy, failure probability and tape,
with fixed primitive semantics, prices and format. The returned state contains both output
buffers and the execution's counters. -/
noncomputable def AutomaticProfile.run (F : AutomaticProfile)
    (I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ) (round : ℝ → ℝ) {n : ℕ}
    (A : StoredMatrix round n) (δ : ℚ) (p : ℝ) (τ : Tape ℝ) :=
  exec automaticDenseProgram (automaticInterp I round) F.resources (fun _ => .cell) τ
    (F.dims n) (automaticMemory A.decode δ p)

/-- Whole-call count, priced work, and peak resident memory of the four-input entry point. -/
theorem AutomaticProfile.run_resources (F : AutomaticProfile)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} {round : ℝ → ℝ} {n : ℕ}
    {A : StoredMatrix round n} {δ : ℚ} {p : ℝ} {τ : Tape ℝ}
    {st : St (AutomaticOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ}
    (h : F.run I round A δ p τ = some st) :
    st.cost ≤ staticCost automaticDenseProgram (F.dims n) ∧
    F.resources.work st.cost ≤ F.resources.work (staticCost automaticDenseProgram (F.dims n)) ∧
    automaticDenseProgram.residentBytes (fun _ => .cell) (automaticMemory A.decode δ p) + st.peak ≤
      4 * (n * n) + n + 2 + staticPeak F.resources automaticDenseProgram (F.dims n) := by
  obtain ⟨hc, hw, hp⟩ := automaticDenseProgram_resources h
  exact ⟨hc, hw, (automaticMemory_resident A.decode δ p) ▸ hp⟩

end NLAlib.SpectralBisection
