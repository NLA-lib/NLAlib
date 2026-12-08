/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.OutputCheck
public import NLAlib.Matrix.FinitePrecision.GivensPrograms
public import NLAlib.Matrix.FinitePrecision.GivensCoefficients
public import NLAlib.Matrix.FinitePrecision.StoredProducts
public import NLAlib.Ops.Profiles.ScalarInteger
public import NLAlib.Ops.Link

/-!
# Spectral subdivision linked to scalar arithmetic

The three dense kernels expand to fixed scalar trees for products, Givens QR and checked
right triangular substitution. Samples and bounded
index queries remain visible. Returned factors may be checked against the original input.

## Main results

* `NLAlib.SpectralSubdivision.scalarSchurProgram` is the linked subdivision tree.
* `NLAlib.SpectralSubdivision.runScalarTyped_sound` checks its output and its actual budgets.
-/

@[expose] public section

namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- Scalar arithmetic and draws, with distinct unsigned index operations. -/
abbrev ScalarOperation := (ScalarOp ⊕ SampleOp) ⊕ IndexOp

variable {O Q : Type} [Has ScalarOp O]

/-- Packed rectangular complex multiplication, staged through fresh storage so both
input operands can be read completely before the output is replaced. -/
def packedMultiply : Stmt O Q :=
    ops% [m, p, n] (A, B) → (C) {
  let T ← alloc (2 * m * n);
  run matMulOn [m, p, n, m, p, m, 0] (A, B, T);
  run PairMatrix.copyRoutine [m, n] (T, C)
}

/-- Eliminate the lower of two adjacent entries and accumulate the adjoint in the full basis. -/
def eliminatePair [Has CmpTst Q] : Stmt O Q := ops% [m, n, j, k] (T, U, C, S, W) → () {
  run coefficientsWithScratch []
    (T[2 * (j * m + k)], T[2 * (j * m + k + 1)], W, C, S);
  run rotateRowsOn [m, k, j, n - j] (T, C, S, W, T);
  call (Has.inj (ScalarOp.lit 0)) [] () → (T[2 * (j * m + k + 1)]);
  call (Has.inj (ScalarOp.lit 0)) [] () → (T[2 * (j * m + k + 1) + 1]);
  run rotateColumnsOn [m, k, 0, m] (U, C, S, W, U)
}

/-- Full QR of a packed rectangular matrix using adjacent complex Givens rotations.
The full square basis is accumulated even at zero pivots; a zero coefficient pair gives
the identity rotation. [GolubVanLoan2013, §5.2]. -/
def fullGivensQR [Has CmpTst Q] : Stmt O Q := ops% [m, n] (A) → (U, R) {
  let T ← alloc (2 * m * n);
  let C ← alloc 2;
  let S ← alloc 2;
  let W ← alloc 10;
  run PairMatrix.copyRoutine [m, n] (A, T);
  run PairMatrix.identityRoutine [m] (U);
  for j < n {
    for t < m - (j + 1) {
      run eliminatePair [m, n, j, m - (t + 2)] (T, U, C, S, W)
    }
  };
  run PairMatrix.copyRoutine [m, n] (T, R)
}

/-- Solve $XR=B$ for a packed $r$ by $n$ right-hand side and an upper triangular
factor of order $n$. Stage all rows before writing the output, including when it aliases
an input. Status one records a zero pivot, status zero a completed solve. -/
def packedRightSolve [Has CmpTst Q] : Stmt O Q := ops% [r, n] (R, B) → (X, bad) {
  let T ← alloc (2 * r * n);
  let v ← alloc (2 * n);
  let acc ← alloc 2;
  let scratch ← alloc 4;
  call (Has.inj (ScalarOp.lit 0)) [] () → (bad);
  for i < r {
    for j < n { run PairMatrix.copyRoutine [1, 1] (B[2 * (j * r + i)], v[2 * j]) };
    run ShiftedQR.substitutionLoop [n] (R, v, acc, scratch, bad, v, bad);
    for j < n { run PairMatrix.copyRoutine [1, 1] (v[2 * j], T[2 * (j * r + i)]) }
  };
  run PairMatrix.copyRoutine [r, n] (T, X)
}

/-- Inject the scalar kernels into the numerical side of the typed index machine. -/
local instance scalarInjection : Has ScalarOp ScalarOperation :=
  Has.sumLeft ScalarOp (ScalarOp ⊕ SampleOp) IndexOp inferInstance

/-- Replace the three matrix kernels by scalar bodies. Scalar, index and sample calls retain
their original operands and streams. -/
def scalarTable : Table DenseOp ScalarOperation ScalarIndex.Queries
  | .matrix .mul => .inl ⟨3, 2, 1, packedMultiply⟩
  | .matrix .qr => .inl ⟨2, 1, 2, fullGivensQR⟩
  | .matrix .trsm => .inl ⟨2, 2, 2, packedRightSolve⟩
  | .scalar s => .inr (.inl (.inl s))
  | .sample s => .inr (.inl (.inr s))
  | .index i => .inr (.inr i)

/-- The subdivision solver on stored interleaved scalar words after expanding its matrix
operations. Its source count and explicit scratch include all three kernel bodies. -/
def scalarSchurProgram : Program ScalarOperation ScalarIndex.Queries 3 5 :=
  schurProgram.link scalarTable

/-- Unit scalar and sample prices in the supplied resident format. -/
def scalarDrawResources (f : StorageFormat) : ResourceModel (ScalarOp ⊕ SampleOp) CmpTst :=
  { ScalarInteger.scalarResources f with
    operation := Sum.elim (ScalarInteger.scalarResources f).operation fun _ => ⟨[], [f]⟩
    workspace := fun _ _ => 0
    operationWork := fun _ _ => 1
    operationSpan := fun _ _ => 1
    operation_span_le := fun _ _ => le_rfl }

/-- Extend the scalar machine with one typed word per draw from the specified stream. -/
def scalarDrawModel {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w) :
    TypedMemory.Model V (scalarDrawResources P.scalar) :=
  { P.scalars.model P.scalar with
    operation := fun
      | .inl s => (P.scalars.model P.scalar).operation s
      | .inr (.draw stream) =>
        TypedMemory.Block.uniform P.scalar ⟨[], [.cell]⟩ (BlockFn.draw stream) }

/-- Execute the linked program with scalar data, bounded unsigned indices, an explicit
tape and finite payload and instruction budgets. -/
def runScalarTyped {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w)
    (L : KernelLimits) (τ : Tape (TypedMemory.Word V)) (d : Fin 3 → ℕ)
    (m : Mem (TypedMemory.Word V)) :=
  IntegerMemory.run scalarSchurProgram (scalarDrawModel P) P.unsigned P.dimensionCast
    (fun _ => P.scalar) L τ d m

/-- Every bounded return from the linked scalar program, including fallback, respects
the launch limits, static operation counts and static peak scratch. No printed source. -/
theorem runScalarTyped_resources {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w)
    {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {d : Fin 3 → ℕ}
    {m : Mem (TypedMemory.Word V)} {out}
    (hr : runScalarTyped P L τ d m = .ok out) :
    let R := IntegerMemory.resources w (scalarDrawResources P.scalar) P.dimensionCast
    let tree : Program ScalarOperation ScalarIndex.Queries 3 5 :=
      ⟨scalarSchurProgram.body.resolveScratch R 5⟩
    tree.residentBytes (fun _ => P.scalar) m + out.peak ≤ L.payloadBytes ∧
      out.log.length ≤ L.instructions ∧ out.toSt.cost ≤ staticCost tree d ∧
      out.peak ≤ staticPeak R tree d := by
  unfold runScalarTyped IntegerMemory.run at hr
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  obtain ⟨he, hm, hi⟩ := Program.execution_of_execBounded (TypedMemory.checked_of_run hr).2.2
  obtain ⟨hw, hp⟩ := exec_static ((Reference.execution_iff_exec ..).mp he)
  exact ⟨hm, hi, hw, hp⟩

/-- On a successful scalar-linked run with an accepted rational output check, the
decoded factors satisfy the reconstruction and orthogonality bounds at the requested
tolerance. The finite instruction and payload limits apply to the expanded scalar kernels.
The exact rational checker is external. No printed source. -/
theorem runScalarTyped_sound {V : StorageFormat → Type} {w : ℕ} (P : ScalarInteger.Profile V w)
    {L : KernelLimits} {τ : Tape (TypedMemory.Word V)} {d : Fin 3 → ℕ}
    {m : Mem (TypedMemory.Word V)} {out} {δ : ℚ} {decode : TypedMemory.Word V → Option ℚ}
    (hr : runScalarTyped P L τ d m = .ok out)
    (hc : checkOutput decode (d 0) δ m out.mem = true) :
    let R := IntegerMemory.resources w (scalarDrawResources P.scalar) P.dimensionCast
    let tree : Program ScalarOperation ScalarIndex.Queries 3 5 :=
      ⟨scalarSchurProgram.body.resolveScratch R 5⟩
    tree.residentBytes (fun _ => P.scalar) m + out.peak ≤ L.payloadBytes ∧
      out.log.length ≤ L.instructions ∧ out.toSt.cost ≤ staticCost tree d ∧
      out.peak ≤ staticPeak R tree d ∧
      ∃ A Q T,
        (out.mem.store.get 4 0 >>= decode) = some 0 ∧
        readCheckMatrix decode (d 0) m.store 0 = some A ∧
        readCheckMatrix decode (d 0) out.mem.store 2 = some Q ∧
        readCheckMatrix decode (d 0) out.mem.store 3 = some T ∧
        (checkScalarHom.mapMatrix T).IsUpperTriangular ∧
        specNorm (checkScalarHom.mapMatrix A - checkScalarHom.mapMatrix Q *
          checkScalarHom.mapMatrix T * (checkScalarHom.mapMatrix Q)ᴴ) ≤ (δ : ℝ) ∧
        specNorm ((checkScalarHom.mapMatrix Q)ᴴ * checkScalarHom.mapMatrix Q - 1) ≤ (δ : ℝ) := by
  obtain ⟨hm, hi, hw, hp⟩ := runScalarTyped_resources P hr
  exact ⟨hm, hi, hw, hp, checkOutput_sound hc⟩

end NLAlib.SpectralSubdivision
