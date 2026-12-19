/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public meta import NLAlib.Ops.Tools.Lint
public import NLAlib.Ops.AdaptiveExecution
public import NLAlib.Ops.AdditiveResources
public import NLAlib.Ops.Examples.HutchBatches
public import NLAlib.Ops.Examples.HutchResources
public import NLAlib.Ops.Manifest
public import NLAlib.Ops.Profiles.AdaptiveCallSupport
public import NLAlib.Ops.Profiles.BlasBatches
public import NLAlib.Ops.Profiles.NearestMachine
public import NLAlib.Ops.Profiles.Prices
public import NLAlib.Ops.Profiles.RealKernels
public import NLAlib.Ops.Profiles.BatchedOracle
public import NLAlib.Ops.Profiles.BatchedError
public import NLAlib.Ops.Profiles.IndexedOracle
public import NLAlib.Ops.Profiles.DecodedScalarInteger
public import NLAlib.Ops.TypedValueMap
public import NLAlib.Ops.Profiles.DenseInteger
public import NLAlib.Ops.Logic.TypedRoutine
public import NLAlib.Ops.Logic.StoredIndex
public import NLAlib.Ops.Blas.Absolute
public import NLAlib.Ops.Blas.MaxAbs
public import NLAlib.Ops.Blas.MatrixMultiplyExact
public import NLAlib.Ops.Blas.MatrixCopy
public import NLAlib.Ops.Blas.MatrixSubtract
public import NLAlib.Ops.Blas.Guarded
public import NLAlib.Ops.Blas.HermitianSquareResources
public import NLAlib.Ops.Blas.CopyAlias
public import NLAlib.Ops.Blas.MatrixUpdate
public import NLAlib.Ops.Blas.DiagonalCopy
public import NLAlib.Ops.Blas.ScalarProductRoutine
public import NLAlib.Ops.Blas.StridedCopy
public import NLAlib.Ops.IntegerMemory
public import NLAlib.Ops.Logic.ColumnSuffix
public import NLAlib.Ops.Logic.EntryRow
public import NLAlib.Ops.Logic.MatrixView
public import NLAlib.Ops.Logic.MatrixViewUpdate
public import NLAlib.Ops.Logic.EntryDiagonal
public import NLAlib.Ops.Logic.IndexLog
public import NLAlib.Ops.Logic.ViewBlock
public import NLAlib.Ops.Profiles.SampledBinary
public import NLAlib.Ops.Profiles.Sampling
public import NLAlib.Ops.Profiles.ScalarArithmetic
public import NLAlib.Ops.Profiles.ScalarIndex
public import NLAlib.Ops.Profiles.SignedIndex
public import NLAlib.Ops.RoutineFramed
public import NLAlib.Ops.Catalog.GuardedScalar
public import NLAlib.Ops.Blas.BlockCopy
public import NLAlib.Ops.Blas.PairwiseControl
public import NLAlib.Ops.Control.Bounded
public import NLAlib.Ops.Control.While
public import NLAlib.Ops.RAM.BinaryAdd
public import NLAlib.Ops.RAM.CopyReduction
public import NLAlib.Ops.Blas.CheckedBlockCopy
public import NLAlib.Ops.Blas.TrapezoidCopyCorrect
public import NLAlib.Ops.ExecutionAccess
public import NLAlib.Ops.Blas.Broadcast
public import NLAlib.Ops.Blas.Clamp
public import NLAlib.Ops.Blas.Fill
public import NLAlib.Ops.Blas.Hermitian
public import NLAlib.Ops.Blas.HermitianCorrect
public import NLAlib.Ops.Blas.HermitianEntry
public import NLAlib.Ops.Blas.HermitianMirror
public import NLAlib.Ops.Blas.HermitianTest
public import NLAlib.Ops.Blas.HermitianUpper
public import NLAlib.Ops.Blas.Interval
public import NLAlib.Ops.Blas.IntervalMatrix
public import NLAlib.Ops.Blas.Map
public import NLAlib.Ops.Blas.MapCorrect
public import NLAlib.Ops.Blas.Matrix
public import NLAlib.Ops.Blas.MatrixCorrect
public import NLAlib.Ops.Blas.Mixed
public import NLAlib.Ops.Blas.NormSq
public import NLAlib.Ops.Scalar.LogTwo
public import NLAlib.Ops.Scalar.Power
public import NLAlib.Ops.Blas.Pair
public import NLAlib.Ops.Blas.Sampling
public import NLAlib.Ops.Catalog.Dense
public import NLAlib.Ops.Catalog.Index
public import NLAlib.Ops.Catalog.Matrix
public import NLAlib.Ops.Catalog.MatrixWorkspace
public import NLAlib.Ops.Catalog.RCLikeBlas
public import NLAlib.Ops.Catalog.Sampling
public import NLAlib.Ops.Catalog.ScalarMeasurable
public import NLAlib.Ops.Catalog.StoredOperator
public import NLAlib.Ops.Examples.Backward
public import NLAlib.Ops.Examples.Consequences
public import NLAlib.Ops.Examples.FixedPoint
public import NLAlib.Ops.IndexDegrees
public import NLAlib.Ops.ContextWork
public import NLAlib.Ops.PolynomialWork
public import NLAlib.Ops.ScratchFormat
public import NLAlib.Ops.WeightEnvelope
public import NLAlib.Ops.Profiles.Dense
public import NLAlib.Ops.Profiles.DenseWeight
public import NLAlib.Ops.Profiles.DenseWork
public import NLAlib.Ops.Profiles.Standard
public import NLAlib.Ops.Profiles.StandardAccuracy
public import NLAlib.Ops.Attr
public import NLAlib.Ops.Blas.Decoded
public import NLAlib.Ops.Blas.Dot
public import NLAlib.Ops.Blas.Level1
public import NLAlib.Ops.Blas.Sum
public import NLAlib.Ops.BlockRel
public import NLAlib.Ops.Blocks
public import NLAlib.Ops.Catalog.Blas1
public import NLAlib.Ops.Catalog.Compare
public import NLAlib.Ops.Catalog.Isotropic
public import NLAlib.Ops.Catalog.Operator
public import NLAlib.Ops.Catalog.OperatorPair
public import NLAlib.Ops.Catalog.Orth
public import NLAlib.Ops.Catalog.Random
public import NLAlib.Ops.Catalog.Refinement
public import NLAlib.Ops.Catalog.Scalar
public import NLAlib.Ops.Catalog.Tagged
public import NLAlib.Ops.Cert
public import NLAlib.Ops.Contract
public import NLAlib.Ops.Counted
public import NLAlib.Ops.Dependence
public import NLAlib.Ops.Examples.Batched
public import NLAlib.Ops.Examples.Bilinear
public import NLAlib.Ops.Examples.Certification
public import NLAlib.Ops.Examples.Resources
public import NLAlib.Ops.Examples.Oracles
public import NLAlib.Ops.Examples.Bits
public import NLAlib.Ops.Examples.Built
public import NLAlib.Ops.Examples.Cgs
public import NLAlib.Ops.Examples.CgsLinked
public import NLAlib.Ops.Examples.CgsMath
public import NLAlib.Ops.Examples.CgsQR
public import NLAlib.Ops.Examples.CgsWrites
public import NLAlib.Ops.Examples.Control
public import NLAlib.Ops.Examples.Dot
public import NLAlib.Ops.Examples.Gemm
public import NLAlib.Ops.Examples.GramSchmidt
public import NLAlib.Ops.Examples.Hutch
public import NLAlib.Ops.Examples.HutchLinked
public import NLAlib.Ops.Examples.Liberal
public import NLAlib.Ops.Examples.Loops
public import NLAlib.Ops.Examples.MatMul
public import NLAlib.Ops.Examples.Mixed
public import NLAlib.Ops.Examples.Noisy
public import NLAlib.Ops.Examples.NoisyLinked
public import NLAlib.Ops.Examples.NoisyMath
public import NLAlib.Ops.Examples.RandomWitness
public import NLAlib.Ops.Examples.Split
public import NLAlib.Ops.Examples.StochRound
public import NLAlib.Ops.Exec
public import NLAlib.Ops.Frame
public import NLAlib.Ops.Law
public import NLAlib.Ops.Link
public import NLAlib.Ops.Logic
public import NLAlib.Ops.Profile
public import NLAlib.Ops.Profiles.Blas
public import NLAlib.Ops.Profiles.BlasCert
public import NLAlib.Ops.Profiles.Random
public import NLAlib.Ops.Rules
public import NLAlib.Ops.Static
public import NLAlib.Ops.Store
public import NLAlib.Ops.StoreSimp
public import NLAlib.Ops.Stream
public import NLAlib.Ops.Syntax
public import NLAlib.Ops.Tactic
public import NLAlib.Ops.Tape
public import NLAlib.Ops.TapeLaw
public import NLAlib.Ops.Transfer
public import NLAlib.Ops.Window
public import NLAlib.Ops.Blas.ColumnProducts
public import NLAlib.Ops.Blas.DotExecution
public import NLAlib.Ops.Blas.DotMixed
public import NLAlib.Ops.Blas.ScalarProducts
public import NLAlib.Ops.Catalog.Functional
public import NLAlib.Ops.Catalog.RCLikeStar
public import NLAlib.Ops.Profiles.ContextDense
public import NLAlib.Ops.Profiles.ExactLinear
public import NLAlib.Ops.Profiles.ExactLinearScalar
public import NLAlib.Ops.Profiles.ExactScalarLinear
public import NLAlib.Ops.Profiles.RCLikeScalar
public import NLAlib.Ops.Profiles.StoredCOO
public import NLAlib.Ops.Profiles.StoredDense
public import NLAlib.Ops.Profiles.ContextLinear
public import NLAlib.Ops.Profiles.ElementaryTape
public import NLAlib.Ops.Profiles.ExactBlas
public import NLAlib.Ops.Profiles.RealStar
public import NLAlib.Ops.Profiles.ScalarInteger
public import NLAlib.Ops.Profiles.ScalarOnly
public import NLAlib.Ops.Profiles.StoredScalar
public import NLAlib.Ops.Blas.DotFunction
public import NLAlib.Ops.Blas.ScalarProductsRounded
public import NLAlib.Ops.Profiles.StoredDenseRounded
public import NLAlib.Ops.Profiles.RoundedBlas
public import NLAlib.Ops.Profiles.RoundedScalarBlas
public import NLAlib.Ops.Profiles.ContextDenseRounded
public import NLAlib.Ops.Profiles.ContextLinearRounded
public import NLAlib.Ops.Profiles.Confined
public import NLAlib.Ops.Catalog.OrthRoutine
public import NLAlib.Ops.Examples.Integrator
public import NLAlib.Ops.Examples.IntegratorLink
public import NLAlib.Ops.Examples.Notes
public import NLAlib.Ops.Examples.Routine
public import NLAlib.Ops.Examples.RoutineCertification
public import NLAlib.Ops.Examples.RoutineLink
public import NLAlib.Ops.Examples.RoutineProblem
public import NLAlib.Ops.Examples.Strided
public import NLAlib.Ops.Examples.VectorSum
public import NLAlib.Ops.Examples.WorkedInstances.EarlyExit
public import NLAlib.Ops.Examples.WorkedInstances.Integrator
public import NLAlib.Ops.Examples.WorkedInstances.Matvec
public import NLAlib.Ops.Examples.WorkedInstances.Strided
public import NLAlib.Ops.Examples.WorkedInstances.VectorSum
public import NLAlib.Ops.Examples.Reference
public import NLAlib.Ops.Reference.Probability
public import NLAlib.Ops.Profiles.ContextLinearGuarded
public import NLAlib.Ops.Profiles.ContextLinearRoundedGuarded
public import NLAlib.Ops.Profiles.StandardOracles
public import NLAlib.Ops.TypedMemory
public import NLAlib.Ops.Blas.BoundedStridedCopy
public import NLAlib.Ops.BoundedLaunch
public import NLAlib.Ops.BoundedReplay
public import NLAlib.Ops.BoundedStraight
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Profiles.BoundedFunctional
public import NLAlib.Ops.ValueMap

/-!
# Conditional headline guidance over imported Ops modules

The core and logic rules are excluded from headline selection. The scan reports conditional
guidance separately from canonical and refinement schemas that these heuristics do not inspect.

## Main results

`#ops_lint_scan` prints one diagnostic line per recognized headline.
-/

@[expose] public section

#ops_lint_scan

-- Module export views must not silently erase conditional or canonical headline coverage.
open Lean Elab Command in
run_cmd liftTermElabM do
  let targets ← NLAlib.Ops.Tools.Lint.scanTargets
  for n in [``NLAlib.Ops.Examples.runs_gemm_rounded,
      ``NLAlib.Ops.Examples.Certification.certifies_repeatProgram,
      ``NLAlib.Ops.Blas.seq_certifies] do
    unless targets.contains n do throwError "headline scan lost {n} under the module system"
