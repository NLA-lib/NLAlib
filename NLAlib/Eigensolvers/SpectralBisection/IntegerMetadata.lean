/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.InitialSizes
public import NLAlib.Ops.Profiles.DenseInteger

/-!
# Finite integer metadata at the spectral bisection recursion boundary

The size arena and the leaf-kind output contain unsigned integers. The corresponding
matrix, basis and eigenvalue arenas contain scalar words. Each entry point executes the
same program tree that the bisection solver invokes.

## Main results

* `NLAlib.SpectralBisection.IntegerMetadata.initializeSizes` initializes the unsigned size arena.
* `NLAlib.SpectralBisection.IntegerMetadata.finishLevel` uses the stored sizes to initialize
  the final eigenvector and eigenvalue blocks.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.IntegerMetadata

open Ops

variable {V : StorageFormat → Type} {w : ℕ}

/-- Initialize the size arena with the root dimension followed by all empty slots. -/
def initializeSizes (P : ScalarInteger.Profile V w) (limits : KernelLimits)
    (tape : Tape (TypedMemory.Word V)) (n levels : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (r := 2) (b := 1) ⟨initialSizes⟩ (fun _ => IntegerMemory.indexFormat w)
    limits tape ![n, levels] m

/-- Every initialized cell is an unsigned word. The root contains the actual dimension and
empty slots contain zero, independently of the precision of the scalar backend. -/
theorem initializedSizes (P : ScalarInteger.Profile V w) (n : Fin (2 ^ w)) {levels : ℕ}
    {limits : KernelLimits} {tape : Tape (TypedMemory.Word V)} {m : Mem (TypedMemory.Word V)}
    {out} (hroom : n.val * (levels + 2) + 1 ≤ m.store.len 0)
    (h : initializeSizes P limits tape n.val levels m = .ok out) :
    out.mem.pos = m.pos ∧ out.mem.store.readBlock 0 0 (n.val * (levels + 2) + 1) =
      some ((List.range (n.val * (levels + 2) + 1)).map fun i =>
        (⟨IntegerMemory.indexFormat w, P.unsigned.symm (if i = 0 then n else 0)⟩ :
          TypedMemory.Word V)) := by
  obtain ⟨_, hr⟩ := P.typed_of_run (p := ⟨initialSizes⟩) h
  have he := TypedMemory.eval_of_run hr
  let F := P.scalars.model P.scalar
  have hw := initialSizes_writes_of_words (τ := tape) (b := 0) (off := 0)
    (IntegerMemory.writesIndexWord F P.unsigned P.dimensionCast 0)
    (IntegerMemory.writesIndexWord F P.unsigned P.dimensionCast n) (by simpa using hroom)
  obtain ⟨μ, hm, _, hp, hread⟩ := hw
  have eq : μ = out.mem := Option.some.inj (hm.symm.trans he)
  subst μ
  refine ⟨hp, hread.trans ?_⟩
  congr 2
  funext i
  split <;> rfl

/-- Produce the scalar basis and eigenvalues of a terminal node and its unsigned kind.
The buffers hold the input matrix, output basis, eigenvalues, and kind, in order. -/
def terminal (P : ScalarInteger.Profile V w) (diagonal : Bool) (limits : KernelLimits)
    (tape : Tape (TypedMemory.Word V)) (k : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (r := 1) (b := 4) ⟨leaf diagonal⟩
    ![P.scalar, P.scalar, P.scalar, IntegerMemory.indexFormat w] limits tape ![k] m

/-- Read each active size in the unsigned arena and initialize its scalar basis and
eigenvalues. Each stored size is checked against the remaining room at its node. -/
def finishLevel (P : ScalarInteger.Profile V w) (limits : KernelLimits)
    (tape : Tape (TypedMemory.Word V)) (n depth : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (r := 2) (b := 3) ⟨bottomLevel⟩
    ![IntegerMemory.indexFormat w, P.scalar, P.scalar] limits tape ![n, depth] m

/-- Run the full spectral-bisection tree. The external matrix, parameter, basis and
eigenvalue buffers are scalar. The solver allocates unsigned size, kind and split arenas.
The numerical split query floors the stored, clamped trace and checks its active-node bound. -/
def solve (P : ScalarInteger.Profile V w) (B : DenseInteger.Kernels (V P.scalar))
    (limits : KernelLimits) (tape : Tape (TypedMemory.Word V)) (n levels fuel : ℕ)
    (m : Mem (TypedMemory.Word V)) :=
  DenseInteger.run P B bisectionProgram (fun _ => P.scalar) limits tape ![n, levels, fuel] m

end NLAlib.SpectralBisection.IntegerMetadata
