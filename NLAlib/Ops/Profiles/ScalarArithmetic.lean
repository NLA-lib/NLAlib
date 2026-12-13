/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import NLAlib.Ops.Catalog.Functional

/-!
# Composable scalar arithmetic profiles

A scalar word is already stored in the selected format. Primitive results are rounded
to a nearest word in range. Exact comparisons, copies and sign changes preserve the
stored values. The format selects ties consistently. Domain errors and out-of-range
results have no successful value. These profiles describe finite numerical values.

## Main definitions

* `NLAlib.Ops.ScalarArithmetic.fourOperationModel` admits the four arithmetic operations.
* `NLAlib.Ops.ScalarArithmetic.binaryModel` adds square root and binary format operations.
* `NLAlib.Ops.ScalarArithmetic.elementaryModel` adds rounded logarithms and exponential.
-/

@[expose] public section

namespace NLAlib.Ops.ScalarArithmetic

/-- A finite alphabet of decoded binary words, with exact sign change and a fixed
nearest rounding rule on its finite magnitude range. -/
structure WordFormat (K : Type) where
  /-- Word decoding. -/
  decode : K → ℝ
  /-- The set of words is finite. -/
  finite : Finite K
  /-- Each finite word has a dyadic value. -/
  dyadic : ∀ x, ∃ (m e : ℤ), decode x = m * (2 : ℝ) ^ e
  /-- A stored zero. -/
  zero : K
  /-- The stored zero decodes exactly. -/
  decode_zero : decode zero = 0
  /-- Exact change of sign. -/
  neg : K → K
  /-- Negation changes the decoded sign. -/
  decode_neg : ∀ x, decode (neg x) = -decode x
  /-- Nearest word, with ties resolved by the format. -/
  nearest : ℝ → K
  /-- The selected word minimizes absolute error. -/
  nearest_le : ∀ x y, |decode (nearest x) - x| ≤ |decode y - x|

/-- Checked rounding within the magnitude range of the word format. -/
noncomputable def WordFormat.round {K : Type} (F : WordFormat K) (x : ℝ) : Option K :=
  open Classical in if ∃ w, |x| ≤ |F.decode w| then some (F.nearest x) else none

/-- Converting an already represented input preserves its decoded value. -/
theorem WordFormat.round_decode {K : Type} (F : WordFormat K) (w : K) :
    (F.round (F.decode w)).map F.decode = some (F.decode w) := by
  have hr : ∃ y, |F.decode w| ≤ |F.decode y| := ⟨w, le_rfl⟩
  have h := F.nearest_le (F.decode w) w
  rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h
  simp [WordFormat.round, hr, h]

/-- Basic scalar arithmetic and word manipulation. -/
inductive BasicOp where
  /-- Round a rational literal. -/
  | lit (q : ℚ)
  /-- Rounded addition. -/
  | add
  /-- Rounded subtraction. -/
  | sub
  /-- Rounded multiplication. -/
  | mul
  /-- Rounded division by a nonzero divisor. -/
  | div
  /-- Exact sign change. -/
  | neg
  /-- Copy a word. -/
  | copy
  deriving DecidableEq

/-- Additional binary format operations. Exponents are integral-valued words. -/
inductive BinaryOp where
  /-- Rounded nonnegative square root. -/
  | sqrt
  /-- Greatest integer below or equal to the operand. -/
  | floor
  /-- Least integer above or equal to the operand. -/
  | ceil
  /-- Floor of the base-two logarithm of the absolute value of a nonzero word. -/
  | exponent
  /-- Scale by two raised to an integral operand. -/
  | scaleB
  deriving DecidableEq

/-- Optional rounded elementary functions. -/
inductive ElementaryOp where
  /-- Rounded natural logarithm. -/
  | log
  /-- Rounded base-two logarithm. -/
  | logTwo
  /-- Rounded natural exponential. -/
  | exp
  deriving DecidableEq

/-- A scalar primitive consumes at most two words and produces one word on success. -/
inductive WordFn (K : Type) where
  /-- A checked literal. -/
  | literal (value : Option K)
  /-- A unary word operation. -/
  | un (apply : K → Option K)
  /-- A binary word operation. -/
  | bin (apply : K → K → Option K)

/-- Realize a word function as an operand-only primitive with no tape window. -/
def WordFn.toBlockFn {K : Type} : WordFn K → BlockFn K
  | .literal (some w) => .const w
  | .literal none => { nd := 0, inLens := fun _ => [], outLens := fun _ => [1],
                       fn := fun _ _ _ => none }
  | .un g => .un g
  | .bin g => .bin g

/-- Local word functions and positive prices of a scalar family. -/
structure Family (Op K : Type) where
  /-- The word function fixes the primitive's operand shape. -/
  scalar : Op → WordFn K
  /-- Work per call, in ops. -/
  price : Op → ℕ+

/-- The scalar family's meaning in the Ops interpreter. -/
def Family.fn {Op K : Type} (f : Family Op K) (o : Op) : BlockFn K :=
  (f.scalar o).toBlockFn

/-- Combine disjoint primitive families, preserving both meanings and prices. -/
def Family.sum {A B K : Type} (a : Family A K) (b : Family B K) : Family (A ⊕ B) K :=
  ⟨Sum.elim a.scalar b.scalar, Sum.elim a.price b.price⟩

/-- A closed scalar model with exact comparisons, single-cell operands and no primitive
workspace. Structural instructions and comparisons cost one op each. -/
noncomputable def Family.model {Op K : Type} [Inhabited K] {r b : ℕ}
    (f : Family Op K) (P : Problem K r b) (dec : K → ℝ) : AccessModel Op CmpTst P :=
  Functional.model P dec (fun _ _ => f.fn) (Functional.cellResources
    (fun o => ⟨((f.fn o).inLens []).map (fun _ => .cell), [.cell]⟩)
    (fun o _ => f.price o) (fun _ _ => 0))

/-- The four rounded operations, rounded literals, exact negation and copy. -/
noncomputable def basic {K : Type} (F : WordFormat K) : Family BasicOp K where
  price _ := 1
  scalar
    | .lit q => .literal (F.round q)
    | .add => .bin fun x y => F.round (F.decode x + F.decode y)
    | .sub => .bin fun x y => F.round (F.decode x - F.decode y)
    | .mul => .bin fun x y => F.round (F.decode x * F.decode y)
    | .div => .bin fun x y => if F.decode y = 0 then none else F.round (F.decode x / F.decode y)
    | .neg => .un fun x => some (F.neg x)
    | .copy => .un some

/-- Write an integer exactly if the format represents it. -/
noncomputable def WordFormat.integer {K : Type} (F : WordFormat K) (i : ℤ) : Option K :=
  (F.round i).bind fun w => if F.decode w = i then some w else none

/-- Square root, exact integral rounding and exponent extraction, and rounded binary scaling.
Exponent extraction requires a nonzero input and scaling requires an integral exponent. -/
noncomputable def binary {K : Type} (F : WordFormat K) : Family BinaryOp K where
  price _ := 1
  scalar
    | .sqrt => .un fun x => if F.decode x < 0 then none else F.round (Real.sqrt (F.decode x))
    | .floor => .un fun x => F.integer ⌊F.decode x⌋
    | .ceil => .un fun x => F.integer ⌈F.decode x⌉
    | .exponent => .un fun x => if F.decode x = 0 then none else F.integer (Int.log 2 |F.decode x|)
    | .scaleB => .bin fun x e => if F.decode e = (⌊F.decode e⌋ : ℤ) then
        F.round (F.decode x * (2 : ℝ) ^ ⌊F.decode e⌋) else none

/-- The elementary functions round once to the same format. Both logs require a positive
argument. Each function has its own supplied positive work price. -/
noncomputable def elementary {K : Type} (F : WordFormat K) (w : ElementaryOp → ℕ+) :
    Family ElementaryOp K where
  price := w
  scalar
    | .log => .un fun x => if 0 < F.decode x then F.round (Real.log (F.decode x)) else none
    | .logTwo => .un fun x => if 0 < F.decode x then F.round (Real.logb 2 (F.decode x)) else none
    | .exp => .un fun x => F.round (Real.exp (F.decode x))

variable {K : Type} [Inhabited K] {r b : ℕ}

/-- Four-operation arithmetic on stored scalar words. -/
noncomputable def fourOperationModel (P : Problem K r b) (F : WordFormat K) :=
  (basic F).model P F.decode

/-- Binary floating-point arithmetic with the four-operation base. -/
noncomputable def binaryModel (P : Problem K r b) (F : WordFormat K) :=
  ((basic F).sum (binary F)).model P F.decode

/-- The binary profile extended with a priced elementary-function family. -/
noncomputable def elementaryModel (P : Problem K r b) (F : WordFormat K) (w : ElementaryOp → ℕ+) :=
  (((basic F).sum (binary F)).sum (elementary F w)).model P F.decode

end NLAlib.Ops.ScalarArithmetic
