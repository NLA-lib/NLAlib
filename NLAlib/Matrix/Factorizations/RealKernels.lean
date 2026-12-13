/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.Profiles.RealKernels
public import NLAlib.Matrix.Factorizations.LUGeneral
public import NLAlib.Matrix.Factorizations.Cholesky
public import NLAlib.Matrix.Factorizations.QR
public import NLAlib.Matrix.Spectral.SVD

/-!
# Exact real factorization and spectral kernels

These families supply mathematical reference outputs on packed real matrices and
inherit the dense operation model's scalar, vector and product instructions.

## Main results

* `NLAlib.Ops.RealKernels.denseFactors` adds full QR, pivoted LU and Cholesky.
* `NLAlib.Ops.RealKernels.denseSpectral` adds symmetric eigensystems and thin SVD.
-/

@[expose] public section

namespace NLAlib.Ops.RealKernels

local notation "codec" => EntryCodec.scalar ℝ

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

/-- Direct factorizations import dense products and keep their shape-dependent prices. -/
noncomputable def denseFactors (cost : Standard.Costing) (vw vs : LevelTwoOp → List ℕ → ℕ)
    (w s : ProductOp → List ℕ → ℕ) (v t : FactorOp → List ℕ → ℕ) :=
  (dense cost vw vs w s).sum (factorizations v t)

/-- Exact spectral oracles extend dense products and direct factorizations. -/
noncomputable def denseSpectral (cost : Standard.Costing) (vw vs : LevelTwoOp → List ℕ → ℕ)
    (w s : ProductOp → List ℕ → ℕ) (fw fs : FactorOp → List ℕ → ℕ)
    (v t : SpectralOp → List ℕ → ℕ) :=
  (denseFactors cost vw vs w s fw fs).sum (spectral v t)

end NLAlib.Ops.RealKernels
