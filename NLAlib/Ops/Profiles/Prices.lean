/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.AdditiveResources
public import NLAlib.Ops.Catalog.Blas1
public import NLAlib.Ops.Catalog.RCLikeBlas
public import NLAlib.Ops.Catalog.Sampling
public import NLAlib.Ops.Catalog.Scalar

/-!
# Arithmetic and logical data movement prices

Prices are functions of a primitive and its dimension list. Logical traffic
charges each input and output block once per role. Cache misses, register
reuse, transfers between devices and resident storage need separate models.

## Main results

* `NLAlib.Ops.Price.blasWeighted` uses scalar weights inside vector operations.
* `NLAlib.Ops.Price.traffic` prices the declared operands and tape window.
* `NLAlib.Ops.Price.withSamples` adds a per-stream draw price.
-/

@[expose] public section

namespace NLAlib.Ops.Price

variable {Op Tst A K : Type}

/-- Count each real arithmetic operation, including negation and square root.
Literals and copies move data. -/
@[simp] def scalarFlops : ScalarOp → ℕ
  | .copy | .lit _ => 0
  | .add | .sub | .mul | .div | .neg | .sqrt => 1

/-- Count just the four binary operations, for rounding models that distinguish
exact negations and separately implemented roots. -/
def binaryFlops : ScalarOp → ℕ
  | .add | .sub | .mul | .div => 1
  | .neg | .sqrt | .lit _ | .copy => 0

/-- Price vector arithmetic with reductions into zero. The `scal` kernel
divides each entry by its scalar. Fused implementations
can instead supply a direct price for each vector kernel. -/
@[simp] def blasWeighted (weight : ScalarOp → ℕ) : Blas1Op → ℕ → ℕ
  | .sum, n => weight .add * n
  | .dot, n | .axpy, n => (weight .mul + weight .add) * n
  | .nrm2, n => (weight .mul + weight .add) * n + weight .sqrt
  | .scal, n => weight .div * n
  | .copy, _ => 0

/-- Conventional real level-one arithmetic counts. -/
@[simp] def blasFlops (o : Blas1Op) (n : ℕ) := blasWeighted scalarFlops o n

/-- A weighted arithmetic measure on any signature containing scalar and
level-one operations. Other families are excluded. -/
def vectorArithmetic [Has ScalarOp Op] [Has Blas1Op Op] (weight : ScalarOp → ℕ) :
    Price Op Tst ℕ
  | .inl o, [] => ((Has.proj (G := ScalarOp) o).map weight).getD 0
  | .inl o, [n] => ((Has.proj (G := Blas1Op) o).map (fun b => blasWeighted weight b n)).getD 0
  | _, _ => 0

/-- A dense product of shape `a × b` by `b × c` with a zero-initialized reduction. -/
def gemmWeighted (weight : ScalarOp → ℕ) (a b c : ℕ) : ℕ :=
  (weight .mul + weight .add) * a * b * c

/-- Conventional real dense product cost. -/
def gemmFlops (a b c : ℕ) := gemmWeighted scalarFlops a b c

/-- The usual two arithmetic operations per inner product term. -/
theorem gemmFlops_eq (a b c : ℕ) : gemmFlops a b c = 2 * a * b * c := rfl

/-- Price one call by the volumes read and written, in words when `width = 1`
and bytes when `width` is the number of bytes per word. In-place operands
count once in each direction. Internal kernel traffic is outside the interface. -/
def traffic (width : ℕ) (f : BlockFn K) (d : List ℕ) : ℕ × ℕ :=
  (width * ((f.inLens d).sum + f.win d), width * (f.outLens d).sum)

/-- The read and write volumes of one tape draw. -/
theorem traffic_draw (width stream : ℕ) :
    traffic width (BlockFn.draw (K := K) stream) [] = (width, width) := by
  simp [traffic, BlockFn.draw]

/-- The in-place AXPY reads one scalar and two vectors and writes one vector. -/
theorem traffic_axpy (width n : ℕ) :
    traffic width (RCLikeBlas.functions (𝕜 := ℝ) .axpy) [n] =
      (width * (1 + n + n), width * n) := by
  simp [traffic, RCLikeBlas.functions, add_assoc]

/-- Lift an operation price to instruction counts, ignoring tests. -/
def operations [Zero A] (f : Op → List ℕ → A) : Price Op Tst A
  | .inl o, d => f o d
  | .inr _, _ => 0

/-- Apply the same base prices under a tape extension. The caller can count
all draws or select a single stream. -/
def withSamples (base : Price Op Tst A) (draw : ℕ → A) : Price (Op ⊕ SampleOp) Tst A
  | .inl (.inl o), d => base (.inl o) d
  | .inl (.inr (.draw s)), _ => draw s
  | .inr q, d => base (.inr q) d

/-- A single operation contributes its price at the actual call dimensions. -/
theorem lift_one [AddCommMonoid A] (price : Price Op Tst A) (o : Op) (d : List ℕ) :
    Count.lift price (Count.one o d) = price (.inl o) d := by
  simp [Count.one, Count.lift_single]

/-- A test contributes its own price. -/
theorem lift_test [AddCommMonoid A] (price : Price Op Tst A) (q : Tst) (d : List ℕ) :
    Count.lift price (Count.test q d) = price (.inr q) d := by
  simp [Count.test, Count.lift_single]

end NLAlib.Ops.Price
