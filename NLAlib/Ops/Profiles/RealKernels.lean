/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.Dense
public import NLAlib.Ops.Profiles.ExactBlas
public import NLAlib.Matrix.Factorizations.LUGeneral
public import NLAlib.Matrix.Factorizations.Cholesky
public import NLAlib.Matrix.Factorizations.QR
public import NLAlib.Matrix.Spectral.SVD

/-!
# Composable operation families on real cells

A program selects a sum of primitive signatures. Each summand contributes its block
functions and its own dimension-dependent work and scratch prices. Exact spectral
calls use mathematical reference functions; their prices are supplied by the model.
-/

@[expose] public section

namespace NLAlib.Ops.RealKernels

/-- A family of local calls with abstract-cell operands and dimension-dependent prices. -/
structure Family (Op : Type) where
  /-- Functional behavior on actual operand blocks. -/
  fn : Op → BlockFn ℝ
  /-- Input and output storage formats. -/
  signature : Op → OperandSignature
  /-- Work charged for one call. -/
  work : Op → List ℕ → ℕ
  /-- Scratch cells reserved during one call. -/
  workspace : Op → List ℕ → ℕ
  /-- Spatial and shape assumptions for the declared operation. -/
  admissible : Op → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop := fun _ => AnyOperands

/-- Import two disjoint operation families, preserving both contracts and prices. -/
def Family.sum {A B : Type} (a : Family A) (b : Family B) : Family (A ⊕ B) :=
  ⟨Sum.elim a.fn b.fn, Sum.elim a.signature b.signature, Sum.elim a.work b.work,
    Sum.elim a.workspace b.workspace, Sum.elim a.admissible b.admissible⟩

/-- The closed Ops model induced by the selected families and exact real comparisons. -/
noncomputable def Family.model {Op : Type} {r b : ℕ} (f : Family Op) (P : Problem ℝ r b) :
    AccessModel Op CmpTst P :=
  Functional.modelWithAdm P id (fun _ _ => f.fn) f.admissible
    (Functional.cellResources f.signature f.work f.workspace)

/-- Scalar operations of a supplied real machine cost one op each. -/
def scalar (M : Machine ℝ) : Family ScalarOp :=
  ⟨M.fn, fun o => Dense.signature (.scalar o), fun _ _ => 1, fun _ _ => 0, fun _ => AnyOperands⟩

/-- Exact level-one calls with the existing vector admission and pricing scheme. -/
noncomputable def vectors (cost : Standard.Costing) : Family Blas1Op :=
  ⟨RCLikeBlas.functions, fun op => Standard.signature (.blas op), cost.blasWork,
    fun _ _ => 0, RCLikeBlas.admissible⟩

/-- A standalone matrix-vector oracle imports only the supplied action on vectors. -/
def matvecOracle {m n : ℕ} (apply : (Fin n → ℝ) → Fin m → ℝ)
    (work scratch : List ℕ → ℕ) : Family OperatorOp :=
  ⟨fun _ => matvecFn apply, fun _ => ⟨[.cell], [.cell]⟩, fun _ => work,
    fun _ => scratch, fun _ => MatvecOperands m n⟩

/-- The supplied action's Euclidean error allowance gives the oracle guarantee directly. -/
theorem matvecOracle_error {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {η : ℝ}
    {apply : (Fin n → ℝ) → Fin m → ℝ} {w s : List ℕ → ℕ}
    {r b : ℕ} {P : Problem ℝ r b} {d : Fin r → ℕ} {x : P.Input d}
    {I : Interp OperatorOp CmpTst ℝ} (h : ((matvecOracle apply w s).model P).contracts d x I)
    (err : ∀ v, ‖WithLp.toLp 2 (A.mulVec v - apply v)‖ ≤ η * ‖WithLp.toLp 2 v‖) :
    I.Satisfies .total .matvec ((matvecErrorRel id A η).spec (MatvecOperands m n)) := by
  have hf : I.IsFn .total .matvec (matvecFn apply) (MatvecOperands m n) :=
    Functional.isFnWithAdm h .matvec
  exact hf.satisfies_matvec_error_of_admission (fun _ _ _ ha => ha) err

/-- Optional natural logarithm. -/
inductive LogOp where
  /-- Natural logarithm on positive operands. -/
  | log

/-- Optional natural exponential. -/
inductive ExpOp where
  /-- Natural exponential. -/
  | exp

/-- Exact natural logarithm with supplied positive call price. -/
noncomputable def logarithm (w : ℕ+) : Family LogOp :=
  ⟨fun _ => .un (fun x => if 0 < x then some (Real.log x) else none),
   fun _ => ⟨[.cell], [.cell]⟩, fun _ _ => w, fun _ _ => 0, fun _ => AnyOperands⟩

/-- Exact natural exponential with supplied positive call price. -/
noncomputable def exponential (w : ℕ+) : Family ExpOp :=
  ⟨fun _ => .un (fun x => some (Real.exp x)), fun _ => ⟨[.cell], [.cell]⟩,
    fun _ _ => w, fun _ _ => 0, fun _ => AnyOperands⟩

/-- Dense matrix operations, excluding factorizations. -/
inductive ProductOp where
  /-- Rectangular matrix multiplication. -/
  | mul
  /-- Right upper triangular solve. -/
  | trsm

/-- Direct dense factorizations. -/
inductive FactorOp where
  /-- Full rectangular QR. -/
  | qr
  /-- Square LU with partial pivoting. -/
  | lu
  /-- Lower Cholesky on positive-definite inputs. -/
  | cholesky

/-- Exact spectral oracles. -/
inductive SpectralOp where
  /-- Full real symmetric eigensystem. -/
  | eigh
  /-- Thin singular value decomposition. -/
  | svd

local notation "codec" => EntryCodec.scalar ℝ

/-- Basic level-two operations on explicit real matrix operands. -/
inductive LevelTwoOp where
  /-- Scaled dense matrix-vector product with a vector update. -/
  | gemv
  /-- Rank-one matrix update. -/
  | ger

/-- Exact real GEMV and GER on column-major input blocks. -/
noncomputable def levelTwo (work scratch : LevelTwoOp → List ℕ → ℕ) : Family LevelTwoOp where
  fn
    | .gemv => {
      nd := 2
      inLens := fun d => match d with | [m,n] => [1, m*n, n, 1, m] | _ => []
      outLens := fun d => [d.headD 0]
      fn := fun d _ xs => match d, xs with
        | [m,n], [[α], a, x, [β], y] =>
          let z := ((codec).matrix m n a).mulVec (decv id n x)
          some [List.ofFn fun i => α * z i + β * vec y i]
        | _, _ => none }
    | .ger => {
      nd := 2
      inLens := fun d => match d with | [m,n] => [1, m, n, m*n] | _ => []
      outLens := fun d => match d with | [m,n] => [m*n] | _ => []
      fn := fun d _ xs => match d, xs with
        | [m,n], [[α], x, y, a] =>
          let A := (codec).matrix m n a
          some [(codec).packFinMatrix fun i j => A i j + α * vec x i * vec y j]
        | _, _ => none }
  signature
    | .gemv => ⟨[.cell, .cell, .cell, .cell, .cell], [.cell]⟩
    | .ger => ⟨[.cell, .cell, .cell, .cell], [.cell]⟩
  work := work
  workspace := scratch

/-- Exact dense products and checked solves with independently supplied prices. -/
noncomputable def products (work scratch : ProductOp → List ℕ → ℕ) : Family ProductOp := by
  classical
  exact ⟨fun
    | .mul => matrixMulFn codec (fun A B => A * B)
    | .trsm => matrixTrsmFn codec (fun R B => if R.IsUpperTriangular ∧ IsUnit R then
        some (B * R⁻¹, 0) else none),
    fun o => Dense.signature (.matrix (match o with | .mul => .mul | .trsm => .trsm)),
    work, scratch, fun _ => AnyOperands⟩

/-- Choose a full orthogonal basis and upper trapezoidal factor for a rectangular input. -/
noncomputable def fullQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let h := exists_hasOrthonormalCols_mul_isUpperTrapezoidal A
  (h.choose, h.choose_spec.choose)

/-- A call on one square matrix with dimension-dependent outputs. -/
def squareCall (output : ℕ → List ℕ)
    (apply : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Option (List (List ℝ))) : BlockFn ℝ where
  nd := 1
  inLens d := [d.headD 0 * d.headD 0]
  outLens d := output (d.headD 0)
  fn d _ xs := match d, xs with
    | [n], [a] => apply n ((codec).matrix n n a)
    | _, _ => none

/-- Exact full QR, row-pivoted LU and Cholesky on packed real matrices. -/
noncomputable def factorizations (work scratch : FactorOp → List ℕ → ℕ) : Family FactorOp := by
  classical
  exact ⟨fun
    | .qr => matrixQRFn codec fullQR
    | .lu => squareCall (fun n => [n, n*n, n*n]) fun _ A =>
        let p := luPartialPivotPerm A
        let B := A.submatrix p id
        some [List.ofFn fun i => ((p i).val : ℝ), (codec).packFinMatrix (luLower B),
          (codec).packFinMatrix (luUpper B)]
    | .cholesky => squareCall (fun n => [n*n]) fun _ A =>
        if A.PosDef then some [(codec).packFinMatrix (choleskyLower A)] else none,
    fun | .qr => ⟨[.cell], [.cell, .cell]⟩ | .lu => ⟨[.cell], [.cell, .cell, .cell]⟩
        | .cholesky => ⟨[.cell], [.cell]⟩, work, scratch, fun _ => AnyOperands⟩

/-- Return the two thin frames and ordered singular values of a rectangular matrix. -/
noncomputable def thinSVD : BlockFn ℝ where
  nd := 2
  inLens d := match d with | [m,n] => [m*n] | _ => []
  outLens d := match d with | [m,n] => [m * min m n, min m n, n * min m n] | _ => []
  fn d _ xs := match d, xs with
    | [m,n], [a] =>
      let A := (codec).matrix m n a
      some [(codec).packFinMatrix (svdU A), (List.range (min m n)).map (singularValues A),
        (codec).packFinMatrix (svdV A)]
    | _, _ => none

/-- Symmetric eigendecomposition and thin SVD as exact, dimension-priced oracles. -/
noncomputable def spectral (work scratch : SpectralOp → List ℕ → ℕ) : Family SpectralOp := by
  classical
  exact ⟨fun
    | .eigh => squareCall (fun n => [n*n, n]) fun _ A =>
        if h : A.IsHermitian then
          some [(codec).packFinMatrix h.eigenvectorUnitary.val, List.ofFn h.eigenvalues]
        else none
    | .svd => thinSVD,
    fun | .eigh => ⟨[.cell], [.cell, .cell]⟩ | .svd => ⟨[.cell], [.cell, .cell, .cell]⟩,
    work, scratch, fun _ => AnyOperands⟩

/-- Scalar and level-one vector arithmetic with explicit dense GEMV and GER. -/
noncomputable def denseLevelTwo (cost : Standard.Costing)
    (work scratch : LevelTwoOp → List ℕ → ℕ) :=
  ((scalar exactMachine).sum (vectors cost)).sum (levelTwo work scratch)

/-- Dense matrix operations inherit the scalar, vector and matrix-vector families. -/
noncomputable def dense (cost : Standard.Costing) (vw vs : LevelTwoOp → List ℕ → ℕ)
    (w s : ProductOp → List ℕ → ℕ) :=
  (denseLevelTwo cost vw vs).sum (products w s)

/-- Direct factorizations import dense products and keep their shape-dependent prices. -/
noncomputable def denseFactors (cost : Standard.Costing) (vw vs : LevelTwoOp → List ℕ → ℕ)
    (w s : ProductOp → List ℕ → ℕ) (v t : FactorOp → List ℕ → ℕ) :=
  (dense cost vw vs w s).sum (factorizations v t)

/-- Exact spectral oracles extend dense products independently of direct factorizations. -/
noncomputable def denseSpectral (cost : Standard.Costing) (vw vs : LevelTwoOp → List ℕ → ℕ)
    (w s : ProductOp → List ℕ → ℕ) (v t : SpectralOp → List ℕ → ℕ) :=
  (dense cost vw vs w s).sum (spectral v t)

end NLAlib.Ops.RealKernels
