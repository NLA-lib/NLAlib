/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.RelativeAdaptive
public import NLAlib.Ops.Profiles.AdaptiveCallSupport

/-!
# Primitive calls in Shah's automatic diagonalization

## Main results

* `adaptiveDense_allOps` checks the linked kernel program, including both searches and every branch.
* `adaptiveDense_count_eq_zero` gives its excluded primitives zero multiplicity at every shape.
* `adaptiveScalar_allOps` and `adaptiveScalar_count_eq_zero` cover the scalar implementation.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.RelativeAutomatic
open Ops SpectralSubdivision

/-- The kernel program uses scalar arithmetic, two index operations, two tape streams,
and three matrix operations. -/
def denseAllows : DenseOp → Bool
  | .scalar _ | .index .lit | .index .toScalar => true
  | .sample (.draw stream) => stream == Stream.unif || stream == Stream.gauss
  | .matrix .mul | .matrix .hermitianSquare | .matrix .qr => true
  | _ => false

/-- The linked scalar program has the same index and tape restrictions. -/
def scalarAllows : ScalarOperation → Bool
  | .inl (.inl _) | .inr .lit | .inr .toScalar => true
  | .inl (.inr (.draw stream)) => stream == Stream.unif || stream == Stream.gauss
  | .inr .copy => false

/-- All branches of the supplied-kernel driver pass the primitive support check. -/
theorem adaptiveDense_allOps : adaptiveDense.body.allOps denseAllows = true := rfl

/-- All branches of the scalar-linked driver pass the primitive support check. -/
theorem adaptiveScalar_allOps : adaptiveScalar.body.allOps scalarAllows = true := rfl

/-- Excluded kernel-driver primitives have zero count at every shape. -/
theorem adaptiveDense_count_eq_zero {K : Type} {I : Interp DenseOp ScalarIndex.Queries K}
    {R : ResourceModel DenseOp ScalarIndex.Queries} {formats : Fin 5 → StorageFormat}
    {τ : Tape K} {d : Fin 1 → ℕ} {m : Mem K} {st : Reference.State DenseOp ScalarIndex.Queries K}
    (ran : adaptiveDense.Executes I R formats τ d m (some st))
    {o : DenseOp} (excluded : denseAllows o = false) (ds : List ℕ) :
    st.cost (.inl (.inl o), ds) = 0 :=
  AdaptiveProgram.count_eq_zero_of_allOps adaptiveDense_allOps ran excluded ds

/-- Every returned run has zero right triangular solves, at every tuple of call dimensions. -/
theorem adaptiveDense_trsm_count_eq_zero {K : Type} {I : Interp DenseOp ScalarIndex.Queries K}
    {R : ResourceModel DenseOp ScalarIndex.Queries} {formats : Fin 5 → StorageFormat}
    {τ : Tape K} {d : Fin 1 → ℕ} {m : Mem K} {st : Reference.State DenseOp ScalarIndex.Queries K}
    (ran : adaptiveDense.Executes I R formats τ d m (some st)) (ds : List ℕ) :
    st.cost (.inl (.inl (.matrix .trsm)), ds) = 0 :=
  adaptiveDense_count_eq_zero ran rfl ds

/-- Excluded scalar-driver primitives have zero count at every shape. -/
theorem adaptiveScalar_count_eq_zero {K : Type} {I : Interp ScalarOperation ScalarIndex.Queries K}
    {R : ResourceModel ScalarOperation ScalarIndex.Queries} {formats : Fin 5 → StorageFormat}
    {τ : Tape K} {d : Fin 1 → ℕ} {m : Mem K}
    {st : Reference.State ScalarOperation ScalarIndex.Queries K}
    (ran : adaptiveScalar.Executes I R formats τ d m (some st))
    {o : ScalarOperation} (excluded : scalarAllows o = false) (ds : List ℕ) :
    st.cost (.inl (.inl o), ds) = 0 :=
  AdaptiveProgram.count_eq_zero_of_allOps adaptiveScalar_allOps ran excluded ds

end NLAlib.SpectralBisection.RelativeAutomatic
