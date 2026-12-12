/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticScalar
public import NLAlib.Ops.Profiles.SampledBinary
public import NLAlib.Ops.Blas.MaxAbs

/-!
# Hermitian bisection with binary scalar instructions

The scalar programs expand dense kernels into their scalar trees. The automatic driver
also admits supplied matrix kernels with shape-dependent work and workspace. The supplied-radius
tree uses only basic arithmetic, square root, index operations and tape reads. The
automatic variant uses dyadic upper estimates for logarithms in the planning formula
and the constant three for its occurrence of the number $e$. These substitutions alter
the selected schedule. Its resource bound is independent of numerical accuracy.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.supplied_calls`: exact restriction on scalar families.
* `NLAlib.SpectralBisection.BinaryPrograms.supplied_run`: linkage to the supplied-radius body.
* `NLAlib.SpectralBisection.BinaryPrograms.automatic_resources`: actual work and peak bounds.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

/-- Embed a four-operation instruction. -/
def base (o : BasicOp) : SampledBinary.Operation := .inl (.inl o)
/-- Embed a binary-format instruction. -/
def binOp (o : BinaryOp) : SampledBinary.Operation := .inl (.inr o)

/-- Rename machine instructions to the corresponding binary family; tape streams and
stored-index operations retain their original arguments. -/
def scalarTable :
    Table SpectralSubdivision.ScalarOperation SampledBinary.Operation ScalarIndex.Queries
  | .inl (.inl (.lit q)) => .inr (base (.lit q))
  | .inl (.inl .add) => .inr (base .add)
  | .inl (.inl .sub) => .inr (base .sub)
  | .inl (.inl .mul) => .inr (base .mul)
  | .inl (.inl .div) => .inr (base .div)
  | .inl (.inl .neg) => .inr (base .neg)
  | .inl (.inl .copy) => .inr (base .copy)
  | .inl (.inl .sqrt) => .inr (binOp .sqrt)
  | .inl (.inr s) => .inr (.inr (.inl s))
  | .inr i => .inr (.inr (.inr i))

/-- Supplied-radius bisection on stored binary words, with scalar dense kernels. -/
def supplied : Program SampledBinary.Operation ScalarIndex.Queries 3 4 :=
  bisectionProgram.link (SpectralSubdivision.scalarTable.comp scalarTable)

/-- Among the binary extension calls, supplied-radius bisection uses only square root. -/
theorem supplied_calls :
    supplied.body.allOps (fun o => match o with
      | .inl (.inr b) => b == BinaryOp.sqrt
      | _ => true) = true := by rfl

/-- The supplied-radius backend agrees on every tape and memory with the original
program under the interpretation induced by these same scalar kernels. -/
theorem supplied_run {K : Type} (I : Interp SampledBinary.Operation ScalarIndex.Queries K)
    (τ : Tape K) (d : Fin 3 → ℕ) (m : Mem K) :
    supplied.run I SampledBinary.resources (fun _ => .cell) τ d m =
      bisectionProgram.run (I.link (SpectralSubdivision.scalarTable.comp scalarTable))
        (Dense.resources (fun _ _ => 1) (fun _ _ => 0)) (fun _ => .cell) τ d m :=
  Program.run_link _ _ _ _ _ _ _ _ _ (wellTyped_bisectionProgram _ _) (by rfl)

/-- The binary backend also runs the original, narrower scalar program. Pulling back
the interpretation agrees on every tape, including failures and final stored words. -/
theorem supplied_eval_scalar {K : Type} (F : WordFormat K) (τ : Tape K) (ρ : Env) (m : Mem K) :
    eval (SampledBinary.interp F) τ supplied.body ρ m =
      eval ((SampledBinary.interp F).link scalarTable) τ bisectionScalarProgram.body ρ m := by
  change eval _ _ (bisectionProgram.body.link (SpectralSubdivision.scalarTable.comp scalarTable))
    _ _ = _
  rw [← Stmt.link_comp]
  exact Ops.run_link _ _ _ _ _ _

/-- Count a supplied-radius run with the matrix and its three parameters already
stored as words of the selected binary format. -/
noncomputable def suppliedRun {K : Type} [Inhabited K] (F : WordFormat K) (d : Fin 3 → ℕ)
    (A : Matrix (Fin (d 0)) (Fin (d 0)) (K × K)) (R δ β : K) (τ : Tape K) :=
  let P := problem (K := K) (· = d) ⟨d, rfl⟩
  let x := (inputs (K := K) (· = d) ⟨d, rfl⟩).toInputs.input d (A, ![R, δ, β]) trivial
  exec supplied (SampledBinary.interp F) SampledBinary.resources P.formats τ d (P.initial d x)

/-- Select the smaller stored word by exact comparison and copy. -/
def minimum : Stmt SampledBinary.Operation ScalarIndex.Queries := ops% [] (x, y) → (z) {
  if (Has.inj CmpTst.le) [] (x, y) { call (base .copy) [] (x) → (z) }
  else { call (base .copy) [] (y) → (z) }
}

/-- Add two to the binary exponent of the input, stored in one word. -/
def upperLog : Stmt SampledBinary.Operation ScalarIndex.Queries := ops% [] (x) → (y) {
  let k ← alloc 2;
  call (binOp .exponent) [] (x) → (k);
  call (base (.lit 2)) [] () → (k[1]);
  call (base .add) [] (k, k[1]) → (y)
}

/-- Compute the dyadic scaling radius, with zero handled separately. -/
def scale : Stmt SampledBinary.Operation ScalarIndex.Queries := ops% [] (x) → (y) {
  if (Has.inj CmpTst.isZero) [] (x) { call (base .copy) [] (x) → (y) }
  else {
    let k ← alloc 2;
    run upperLog [] (x, k);
    call (base (.lit 1)) [] () → (k[1]);
    call (binOp .scaleB) [] (k[1], k) → (y)
  }
}

/-- Specialize the automatic schedule to binary arithmetic. For its two logarithms the
estimate is the binary exponent plus two. Its only exponential is at one, bounded by
three. A stored threshold is copied. All other arithmetic is rounded by the selected
word format. -/
def scheduleTable : Table AutomaticScalarOp SampledBinary.Operation ScalarIndex.Queries
  | .inl o => scalarTable o
  | .inr (.constant q) => .inr (base (.lit q))
  | .inr (.unary .sqrt) => .inr (binOp .sqrt)
  | .inr (.unary .floor) => .inr (binOp .floor)
  | .inr (.unary .ceil) => .inr (binOp .ceil)
  | .inr (.unary .log) | .inr (.unary .logTwo) => .inl ⟨0, 1, 1, upperLog⟩
  | .inr (.unary .exp) => .inl ⟨0, 1, 1, ops% [] (x) → (y) {
      call (base (.lit 3)) [] () → (y) }⟩
  | .inr (.unary .binaryScale) => .inl ⟨0, 1, 1, scale⟩
  | .inr (.unary .round) => .inr (base .copy)
  | .inr (.binary .add) => .inr (base .add)
  | .inr (.binary .sub) => .inr (base .sub)
  | .inr (.binary .mul) => .inr (base .mul)
  | .inr (.binary .div) => .inr (base .div)
  | .inr (.binary .min) => .inl ⟨0, 2, 1, minimum⟩

/-- Rename the standard scalar instruction group into the binary operation model. -/
def basicTable : Table ScalarOp SampledBinary.Operation ScalarIndex.Queries :=
  fun o => scalarTable (.inl (.inl o))

/-- The strided BLAS maximum-absolute-value loop at unit stride on packed input components. -/
def maxMagnitude : Stmt SampledBinary.Operation ScalarIndex.Queries := ops% [len] (x) → (z) {
  run ((maxAbsValue (Op := ScalarOp) (Tst := ScalarIndex.Queries)).body.link basicTable)
    [len, 1] (x, z)
}

/-- Sign-symmetric scaling of one component; the exponent buffer is distinct from
the output. Input and output may coincide. -/
def scaleComponent : Stmt SampledBinary.Operation ScalarIndex.Queries := ops% [] (x, k) → (y) {
  if (Has.inj CmpTst.isPos) [] (x) {
    call (binOp .scaleB) [] (x, k) → (y)
  } else {
    call (base .neg) [] (x) → (y);
    call (binOp .scaleB) [] (y, k) → (y);
    call (base .neg) [] (y) → (y)
  }
}

/-- Scale each component by the stored exponent. Negative inputs are scaled in magnitude
and then negated, preserving oddness even when the rounding rule resolves a tie asymmetrically.
Exact in-place use of the output block is permitted. -/
def scaleComponents : Stmt SampledBinary.Operation ScalarIndex.Queries :=
  ops% [len] (x, k) → (y) {
    for i < len { run scaleComponent [] (x[i], k, y[i]) }
  }

/-- Shared binary driver. It extracts an exponent from the largest input component before
the Frobenius pass. The combined exponent is applied directly to the original matrix
and to the final eigenvalues, including when its power of two cannot be stored. -/
def rangeSafeDriver {O : Type} (embed : SampledBinary.Operation → O)
    (lower : Table AutomaticOp O ScalarIndex.Queries) : Program O ScalarIndex.Queries 3 5 :=
  let keep : Table SampledBinary.Operation O ScalarIndex.Queries := fun o => .inr (embed o)
  let schedule := (automaticSchedule (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).link lower
  let norm := (Schur.frobNormStage (O := AutomaticOp) (Q := ScalarIndex.Queries)).link lower
  let inner := (bisectionProgram (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).body.link lower
  let identity := (PairMatrix.identity (Op := AutomaticOp) (Tst := ScalarIndex.Queries)).link lower
  let zeros := (fillMap (Tst := ScalarIndex.Queries)
    (Has.inj (ScalarOp.lit 0) : AutomaticOp)).link lower
  ⟨ops% [n, a, b] (A, delta, prob) → (Q, eig) {
    let peak ← alloc 1;
    run (maxMagnitude.link keep) [2 * (n * n)] (A, peak);
    if (Has.inj CmpTst.isZero) [] (peak) {
      run identity [n] (Q);
      run zeros [n] (eig)
    } else {
      let par ← alloc 3;
      let limits ← alloc 2;
      let B ← alloc (2 * (n * n));
      let k ← alloc 4;
      run schedule [n] (delta, prob, par, limits, limits[1]);
      call (embed (binOp .exponent)) [] (peak) → (k);
      call (embed (base .neg)) [] (k) → (k[1]);
      run (scaleComponents.link keep) [2 * (n * n)] (A, k[1], B);
      run norm [n] (B, k[2]);
      run (upperLog.link keep) [] (k[2], k[3]);
      call (embed (base .add)) [] (k, k[3]) → (k);
      call (embed (base .neg)) [] (k) → (k[1]);
      run (scaleComponents.link keep) [2 * (n * n)] (A, k[1], B);
      let depth ← index (Has.inj IdxTst.toNat) (limits) ≤ n + a + 20;
      let steps ← index (Has.inj IdxTst.toNat) (limits[1]) ≤ 8 * a + 16 * n + 4 * b + 200;
      run inner [n, depth, steps] (B, par, Q, eig);
      run (scaleComponents.link keep) [n] (eig, k, eig)
    }
  }⟩

/-- The dyadic-schedule automatic driver with scalar multiplication and Givens QR. -/
def automatic : Program SampledBinary.Operation ScalarIndex.Queries 3 5 :=
  rangeSafeDriver id (automaticScalarTable.comp scheduleTable)

/-- The whole lowered driver passes the operand, result and storage format checker. -/
theorem automatic_wellTyped :
    automatic.wellTyped SampledBinary.resources (fun _ => .cell) = true := by rfl

/-- The automatic program's five resident buffers, packed directly from stored inputs. -/
def memory {K : Type} {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) : Mem K :=
  ⟨[((EntryCodec.pair K).packFinMatrix A).map some, [some δ], [some p],
    List.replicate (2 * (n * n)) none, List.replicate n none], 0⟩

/-- Execute the fixed automatic solver from a stored matrix and stored scalar requests.
The bounded index capacities use the format’s request exponent. Matrix packing only arranges input
words in column-major order. -/
noncomputable def run {K : Type} (F : WordFormat K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K) :=
  exec automatic (SampledBinary.interp F) SampledBinary.resources (fun _ => .cell) τ
    ![n, SampledBinary.requestExponent F, SampledBinary.requestExponent F]
    (memory A δ p)

/-- Every returning binary execution obeys the entire program's static unit-work and
peak payload bounds, including the schedule and sampling. -/
theorem automatic_resources {K : Type} (F : WordFormat K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K)
    {st : St (SampledBinary.Operation ⊕ Bookkeeping) ScalarIndex.Queries K}
    (h : run F A δ p τ = some st) :
    let k := SampledBinary.requestExponent F
    SampledBinary.resources.work st.cost ≤
      SampledBinary.resources.work (staticCost automatic ![n, k, k]) ∧
    automatic.residentBytes (fun _ => .cell) (memory A δ p) + st.peak ≤
      4 * (n * n) + n + 2 + staticPeak SampledBinary.resources automatic ![n, k, k] := by
  obtain ⟨hc, hp⟩ := exec_static h
  refine ⟨SampledBinary.resources.work_mono hc, add_le_add ?_ hp⟩
  simp [Program.residentBytes, memory, List.ofFn_succ, Store.len, EntryCodec.pair,
    StorageFormat.cell, StorageFormat.bytes]
  omega

/-- Binary word operations alongside the dense matrix kernel catalog. -/
abbrev KernelOperation := SampledBinary.Operation ⊕ MatrixOp

/-- Keep dense kernel calls and lower parameter instructions with the same binary schedule. -/
def kernelTable : Table AutomaticOp KernelOperation ScalarIndex.Queries :=
  let keep : Table SampledBinary.Operation KernelOperation ScalarIndex.Queries :=
    fun o => .inr (.inl o)
  let words := scalarTable.comp keep
  fun op => match op with
  | .inl (.matrix m) => .inr (.inr m)
  | .inl (.scalar o) => words (.inl (.inl o))
  | .inl (.sample o) => words (.inl (.inr o))
  | .inl (.index o) => words (.inr o)
  | .inr o => scheduleTable.comp keep (.inr o)

/-- Automatic binary-schedule bisection with supplied multiplication and full QR. -/
def automaticKernels : Program KernelOperation ScalarIndex.Queries 3 5 :=
  rangeSafeDriver Sum.inl kernelTable

/-- The triangular solve in the dense catalog is unused in the whole program. -/
theorem automaticKernels_no_trsm :
    automaticKernels.body.allOps (fun o => match o with
      | .inr .trsm => false
      | _ => true) = true := by rfl

/-- Charge one operation per binary instruction and price each kernel at its own dimensions. -/
def kernelResources (work space : MatrixOp → List ℕ → ℕ) :
    ResourceModel KernelOperation ScalarIndex.Queries where
  formats := [.cell]
  operation := Sum.elim SampledBinary.signature (fun m => Dense.signature (.matrix m))
  testInputs := SampledBinary.resources.testInputs
  indexInputs := SampledBinary.resources.indexInputs
  workspace := Sum.elim (fun _ _ => 0) space
  queryWorkspace _ _ := 0
  operationWork := Sum.elim (fun _ _ => 1) work
  operationSpan := Sum.elim (fun _ _ => 1) work
  queryWork _ _ := 1
  querySpan _ _ := 1
  coreWork _ _ := 1
  coreSpan _ _ := 1
  operation_span_le _ _ := le_rfl
  query_span_le _ _ := le_rfl
  core_span_le _ _ := le_rfl

/-- Execute binary words using their format and matrix kernels on packed complex word pairs. -/
noncomputable def kernelInterp {K : Type} [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) :
    Interp KernelOperation ScalarIndex.Queries K where
  call := Sum.elim (SampledBinary.interp F).call (Interp.ofFns (Tst := ScalarIndex.Queries)
    (fun m : MatrixOp => match m with
      | .hermitianSquare => matrixSquareFn (EntryCodec.pair K) (fun {_} A => mm A A)
      | .mul => matrixMulFn (EntryCodec.pair K) mm
      | .qr => matrixQRFn (EntryCodec.pair K) qr
      | .trsm => matrixTrsmFn (EntryCodec.pair K) (fun _ _ => none))).call
  test := (SampledBinary.interp F).test
  index := (SampledBinary.interp F).index

/-- The supplied-kernel program passes the format checker for any kernel prices. -/
theorem automaticKernels_wellTyped (work space : MatrixOp → List ℕ → ℕ) :
    automaticKernels.wellTyped (kernelResources work space) (fun _ => .cell) = true := by rfl

/-- Count the binary driver with supplied kernels, using the same inputs and profile capacities. -/
noncomputable def kernelRun {K : Type} [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K) :=
  let k := SampledBinary.requestExponent F
  exec automaticKernels (kernelInterp F mm qr) (kernelResources work space) (fun _ => .cell)
    τ ![n, k, k] (memory A δ p)

/-- Weighted work and resident-plus-scratch bounds for the full supplied-kernel driver. -/
theorem kernelRun_resources {K : Type} [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (work space : MatrixOp → List ℕ → ℕ)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (K × K)) (δ p : K) (τ : Tape K)
    {st : St (KernelOperation ⊕ Bookkeeping) ScalarIndex.Queries K}
    (h : kernelRun F mm qr work space A δ p τ = some st) :
    let k := SampledBinary.requestExponent F
    let R := kernelResources work space
    R.work st.cost ≤ R.work (staticCost automaticKernels ![n, k, k]) ∧
    automaticKernels.residentBytes (fun _ => .cell) (memory A δ p) + st.peak ≤
      4 * (n * n) + n + 2 + staticPeak R automaticKernels ![n, k, k] := by
  obtain ⟨hc, hp⟩ := exec_static h
  refine ⟨(kernelResources work space).work_mono hc, add_le_add ?_ hp⟩
  simp [Program.residentBytes, memory, List.ofFn_succ, Store.len, EntryCodec.pair,
    StorageFormat.cell, StorageFormat.bytes]
  omega

end NLAlib.SpectralBisection.BinaryPrograms
