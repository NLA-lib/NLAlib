/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Regression.Kaczmarz

/-!
# Randomized extended Kaczmarz

For an inconsistent system, ordinary randomized Kaczmarz can retain a nonzero error about
the least-squares solution. Randomized extended Kaczmarz couples the row step to a
**column projection**. Starting at $\mathbf{z}_0 = \mathbf{b}$, the correction
$\mathbf{z}_q$ converges in mean square to the component of $\mathbf{b}$ orthogonal to the
column space of $\mathbf{A}$. The row step uses $\mathbf{b} - \mathbf{z}_q$, which therefore
converges in mean square to the projection of $\mathbf{b}$ onto the column space.

`NLAlib.extendedKaczmarzIterate A ι b x₀ z₀` is the coupled pair
$(\mathbf{x}_q, \mathbf{z}_q)$ for a sequence of index pairs: with
$\mathbf{a}_i$ the rows and $\mathbf{a}^{(j)}$ the columns of $\mathbf{A}$,
$$\mathbf{z}_{q+1} = \mathbf{z}_q -
\frac{\langle\mathbf{a}^{(\iota_q.2)}, \mathbf{z}_q\rangle}
{\|\mathbf{a}^{(\iota_q.2)}\|^2}\,\mathbf{a}^{(\iota_q.2)},\qquad
\mathbf{x}_{q+1} = \mathbf{x}_q +
\frac{b_{\iota_q.1} - (\mathbf{z}_q)_{\iota_q.1} - (\mathbf{A}\mathbf{x}_q)_{\iota_q.1}}
{\|\mathbf{a}_{\iota_q.1}\|^2}\,\overline{\mathbf{a}_{\iota_q.1}}\,.$$
The column iterate is Kaczmarz on the adjoint (`NLAlib.extendedKaczmarzIterate_snd`).
The convergence proof averages its update directly over the joint row-column law.
The changing right-hand side prevents the same iterate identity for the row step.

For $\mathbf{A} \ne \mathbf{0}$, rows and columns are drawn independently, row $i$ with probability
$\|\mathbf{a}_i\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$ and column $j$ with probability
$\|\mathbf{a}^{(j)}\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$, which is the single hypothesis
`HasLaw ι (iidSequence (samplingMeasure (rowColumnNormSqDistribution A))) μ` for the pair sequence
`ι`. [ZouziasFreris2013]; [StrohmerVershynin2009]; [Needell2010].

## Main definitions

* `NLAlib.extendedKaczmarzIterate`: the coupled row-projection / column-projection iterate.
* `NLAlib.rowColumnNormSqDistribution`: the law of the sampled (row, column) pair.

## Main results

* `NLAlib.extendedKaczmarzIterate_snd`: the column part is randomized Kaczmarz on the adjoint.
* `NLAlib.norm_sub_extendedKaczmarzIterate_succ_fst_sq` and
  `NLAlib.norm_sub_extendedKaczmarzIterate_succ_snd_sq`: the two deterministic one-step identities.
* `NLAlib.sum_rowColumn_norm_sub_fst_extendedKaczmarzStep_sq_le` and
  `NLAlib.sum_rowColumn_norm_sub_snd_extendedKaczmarzStep_sq`: average the two estimates
  over independent row and column draws with squared-norm weights.
* `NLAlib.sum_rowColumnNormSqDistribution`: the sampling weights of the pair sum to one.

The companion module `NLAlib.Regression.ExtendedKaczmarzConvergence` integrates both
one-step estimates and derives the finite-iteration error bound for the minimum-norm solution.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-! ### The coupled iterate and its deterministic one-step identities -/

/-- One step of the extended Kaczmarz method from the state $(\mathbf{x}, \mathbf{z})$ at the index
pair $(\iota_1, \iota_2)$: the Kaczmarz row projection of $\mathbf{x}$ onto the hyperplane
$\{\mathbf{y} : (\mathbf{A}\mathbf{y})_{\iota_1} = b_{\iota_1} - z_{\iota_1}\}$, then the
orthogonal projection of $\mathbf{z}$ onto the orthogonal complement of the span of column
$\iota_2$. A zero row or a zero column leaves the corresponding component alone (division by zero
is zero). The map the iterate composes; `NLAlib.sketchAndProject` is its counterpart without the
correction. [ZouziasFreris2013, Algorithm 3, steps 6 and 7]. -/
noncomputable def extendedKaczmarzStep (A : Matrix m n 𝕜) (b : m → 𝕜) (p : m × n)
    (s : (n → 𝕜) × (m → 𝕜)) : (n → 𝕜) × (m → 𝕜) :=
  (s.1 + ((b p.1 - s.2 p.1 - (A *ᵥ s.1) p.1) /
      ((‖WithLp.toLp 2 (A p.1)‖ ^ 2 : ℝ) : 𝕜)) • star (A p.1),
    s.2 + ((0 - (Aᴴ *ᵥ s.2) p.2) /
      ((‖WithLp.toLp 2 (Aᴴ p.2)‖ ^ 2 : ℝ) : 𝕜)) • star (Aᴴ p.2))

/-- The **randomized extended Kaczmarz iterate**: the coupled pair
$(\mathbf{x}_q, \mathbf{z}_q)$ of [ZouziasFreris2013, Algorithm 3], from the start
$(\mathbf{x}_0, \mathbf{z}_0)$ and a sequence $\iota$ of index pairs. With $\mathbf{a}_i$ the rows
and $\mathbf{a}^{(j)}$ the columns of $\mathbf{A}$,
$$\mathbf{z}_{q+1} = \mathbf{z}_q -
\frac{\langle\mathbf{a}^{(\iota_q.2)}, \mathbf{z}_q\rangle}
{\|\mathbf{a}^{(\iota_q.2)}\|^2}\,\mathbf{a}^{(\iota_q.2)},\qquad
\mathbf{x}_{q+1} = \mathbf{x}_q +
\frac{b_{\iota_q.1} - (\mathbf{z}_q)_{\iota_q.1} - (\mathbf{A}\mathbf{x}_q)_{\iota_q.1}}
{\|\mathbf{a}_{\iota_q.1}\|^2}\,\overline{\mathbf{a}_{\iota_q.1}}\,,$$
the row-action formula `NLAlib.extendedKaczmarzIterate_fst_succ` with the corrected right-hand side
$\mathbf{b} - \mathbf{z}_q$ and the column-action formula
`NLAlib.extendedKaczmarzIterate_snd_succ`. The method of the paper takes
$\mathbf{x}_0 = \mathbf{0}$ and $\mathbf{z}_0 = \mathbf{b}$. [ZouziasFreris2013, Algorithm 3]. -/
noncomputable def extendedKaczmarzIterate (A : Matrix m n 𝕜) (ι : ℕ → m × n) (b : m → 𝕜)
    (x₀ : n → 𝕜) (z₀ : m → 𝕜) : ℕ → (n → 𝕜) × (m → 𝕜)
  | 0 => (x₀, z₀)
  | q + 1 => extendedKaczmarzStep A b (ι q) (extendedKaczmarzIterate A ι b x₀ z₀ q)

/-- One step of the iterate: with $\iota_q$ the $q$-th index pair,
$\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q+1) =
\mathsf{extendedKaczmarzStep}(\mathbf{A}, \mathbf{b}, \iota_q,
\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q))$,
the two components being the row-action and column-action formulas. -/
theorem extendedKaczmarzIterate_succ (A : Matrix m n 𝕜) (ι : ℕ → m × n) (b : m → 𝕜)
    (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) :
    extendedKaczmarzIterate A ι b x₀ z₀ (q + 1) =
      extendedKaczmarzStep A b (ι q) (extendedKaczmarzIterate A ι b x₀ z₀ q) :=
  rfl

/-- The zeroth extended Kaczmarz iterate is the start:
$(\mathbf{x}_0, \mathbf{z}_0)$. -/
@[simp]
theorem extendedKaczmarzIterate_zero (A : Matrix m n 𝕜) (ι : ℕ → m × n) (b : m → 𝕜)
    (x₀ : n → 𝕜) (z₀ : m → 𝕜) : extendedKaczmarzIterate A ι b x₀ z₀ 0 = (x₀, z₀) :=
  rfl

/-- **The row-action formula** of the extended Kaczmarz iterate, with the corrected right-hand side
$\mathbf{b} - \mathbf{z}_q$: for
$\mathbf{x}_q = (\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota,
\mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q))_1$ and $\mathbf{z}_q$ its second component,
$$\mathbf{x}_{q+1} = \mathbf{x}_q +
\frac{b_{\iota_q.1} - (\mathbf{z}_q)_{\iota_q.1} - (\mathbf{A}\mathbf{x}_q)_{\iota_q.1}}
{\|\mathbf{a}_{\iota_q.1}\|^2}\,\overline{\mathbf{a}_{\iota_q.1}}\,,$$
and $\mathbf{x}_{q+1} = \mathbf{x}_q$ when row $\iota_q.1$ is zero.
[ZouziasFreris2013, Algorithm 3, step 7]. -/
theorem extendedKaczmarzIterate_fst_succ (A : Matrix m n 𝕜) (ι : ℕ → m × n) (b : m → 𝕜)
    (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) :
    (extendedKaczmarzIterate A ι b x₀ z₀ (q + 1)).1 =
      (extendedKaczmarzIterate A ι b x₀ z₀ q).1 +
        ((b (ι q).1 - (extendedKaczmarzIterate A ι b x₀ z₀ q).2 (ι q).1 -
            (A *ᵥ (extendedKaczmarzIterate A ι b x₀ z₀ q).1) (ι q).1) /
          ((‖WithLp.toLp 2 (A (ι q).1)‖ ^ 2 : ℝ) : 𝕜)) • star (A (ι q).1) :=
  rfl

/-- **The column-action formula** of the extended Kaczmarz iterate: for
$\mathbf{z}_q = (\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0,
\mathbf{z}_0, q))_2$,
$$\mathbf{z}_{q+1} = \mathbf{z}_q -
\frac{\langle\mathbf{a}^{(\iota_q.2)}, \mathbf{z}_q\rangle}
{\|\mathbf{a}^{(\iota_q.2)}\|^2}\,\mathbf{a}^{(\iota_q.2)}\,,$$
and $\mathbf{z}_{q+1} = \mathbf{z}_q$ when column $\iota_q.2$ is zero.
[ZouziasFreris2013, Algorithm 3, step 6]. -/
theorem extendedKaczmarzIterate_snd_succ (A : Matrix m n 𝕜) (ι : ℕ → m × n) (b : m → 𝕜)
    (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) :
    (extendedKaczmarzIterate A ι b x₀ z₀ (q + 1)).2 =
      (extendedKaczmarzIterate A ι b x₀ z₀ q).2 +
        ((0 - (Aᴴ *ᵥ (extendedKaczmarzIterate A ι b x₀ z₀ q).2) (ι q).2) /
          ((‖WithLp.toLp 2 (Aᴴ (ι q).2)‖ ^ 2 : ℝ) : 𝕜)) • star (Aᴴ (ι q).2) :=
  rfl

/-- **The column part of the extended Kaczmarz iterate is randomized Kaczmarz on the adjoint**,
applied to the system $\mathbf{A}^{\mathsf{H}}\mathbf{z} = \mathbf{0}$ from the start
$\mathbf{z}_0$: for every row sequence $\iota$ of index pairs,
$$(\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q))_2
= \mathsf{kaczmarzIterate}(\mathbf{A}^{\mathsf{H}}, \iota_{(\cdot,2)}, \mathbf{0},
\mathbf{z}_0, q)\,.$$
This is where the column analysis of this file reuses `NLAlib/Regression/Kaczmarz.lean`: the row
action of $\mathbf{A}^{\mathsf{H}}$ subtracts the multiple of column $\iota_q.2$ of
$\mathbf{A}$ that
the column projection subtracts. [ZouziasFreris2013, §3.1], Algorithm 1 as Kaczmarz on
$\mathbf{A}^{\mathsf{H}}$. -/
theorem extendedKaczmarzIterate_snd [DecidableEq n] (A : Matrix m n 𝕜) (ι : ℕ → m × n)
    (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) :
    (extendedKaczmarzIterate A ι b x₀ z₀ q).2 =
      kaczmarzIterate Aᴴ (fun q => (ι q).2) 0 z₀ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [extendedKaczmarzIterate_snd_succ, kaczmarzIterate_succ, ih]
    simp

/-- The row part of the extended Kaczmarz iterate stays in the row space of $\mathbf{A}$ through the
start: for every pair sequence $\iota$,
$(\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q))_1
- \mathbf{x}_0$ lies in the range of $\mathbf{A}^{\mathsf{H}}$. Each row step adds a multiple of a
row of $\mathbf{A}$, which is a column of $\mathbf{A}^{\mathsf{H}}$. -/
theorem extendedKaczmarzIterate_fst_sub_mem_range (A : Matrix m n 𝕜) (ι : ℕ → m × n)
    (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) :
    (extendedKaczmarzIterate A ι b x₀ z₀ q).1 - x₀ ∈ LinearMap.range Aᴴ.mulVecLin := by
  classical
  have hrow : ∀ i : m, star (A i) ∈ LinearMap.range Aᴴ.mulVecLin := fun i => by
    refine ⟨(Pi.single i 1 : m → 𝕜), ?_⟩
    change Aᴴ *ᵥ (Pi.single i 1) = star (A i)
    rw [Matrix.mulVec_single_one]
    ext k
    simp [Matrix.col, Matrix.conjTranspose_apply]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [extendedKaczmarzIterate_fst_succ]
    have h : (extendedKaczmarzIterate A ι b x₀ z₀ q).1 +
          ((b (ι q).1 - (extendedKaczmarzIterate A ι b x₀ z₀ q).2 (ι q).1 -
              (A *ᵥ (extendedKaczmarzIterate A ι b x₀ z₀ q).1) (ι q).1) /
            ((‖WithLp.toLp 2 (A (ι q).1)‖ ^ 2 : ℝ) : 𝕜)) • star (A (ι q).1) - x₀ =
        ((extendedKaczmarzIterate A ι b x₀ z₀ q).1 - x₀) +
          ((b (ι q).1 - (extendedKaczmarzIterate A ι b x₀ z₀ q).2 (ι q).1 -
              (A *ᵥ (extendedKaczmarzIterate A ι b x₀ z₀ q).1) (ι q).1) /
            ((‖WithLp.toLp 2 (A (ι q).1)‖ ^ 2 : ℝ) : 𝕜)) • star (A (ι q).1) := by abel
    rw [h]
    exact Submodule.add_mem _ ih (Submodule.smul_mem _ _ (hrow (ι q).1))

/-- The column part of the extended Kaczmarz iterate stays in the column space of $\mathbf{A}$
through the start: for every pair sequence $\iota$,
$(\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q))_2
- \mathbf{z}_0$ lies in the range of $\mathbf{A}$, by `NLAlib.extendedKaczmarzIterate_snd` and
`NLAlib.kaczmarzIterate_sub_mem_range` at $\mathbf{A}^{\mathsf{H}}$. -/
theorem extendedKaczmarzIterate_snd_sub_mem_range (A : Matrix m n 𝕜) (ι : ℕ → m × n)
    (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) :
    (extendedKaczmarzIterate A ι b x₀ z₀ q).2 - z₀ ∈ LinearMap.range A.mulVecLin := by
  classical
  have h := kaczmarzIterate_sub_mem_range Aᴴ (fun q => (ι q).2) (0 : n → 𝕜) z₀ q
  simp only [Matrix.conjTranspose_conjTranspose] at h
  rw [extendedKaczmarzIterate_snd]
  exact h

/-! ### The two deterministic one-step identities -/

/-- One Kaczmarz step from an arbitrary point is `kaczmarzIterate` in one step. -/
private lemma add_div_smul_star_eq_kaczmarzIterate_one [DecidableEq m] (A : Matrix m n 𝕜)
    (i : m) (bb : m → 𝕜) (x : n → 𝕜) :
    x + ((bb i - (A *ᵥ x) i) / ((‖WithLp.toLp 2 (A i)‖ ^ 2 : ℝ) : 𝕜)) • star (A i) =
      kaczmarzIterate A (fun _ => i) bb x 1 := by
  rw [kaczmarzIterate_succ, kaczmarzIterate_zero]

omit [Fintype m] in
/-- **Pythagoras for one extended Kaczmarz row step from an arbitrary point**: for the row
projection with the corrected right-hand side $\mathbf{b} - \mathbf{z}$, with $\mathbf{a}_i$ the
rows of $\mathbf{A}$ and any reference point $\mathbf{x}_\star$,
$$\left\|\mathbf{x}_\star - \mathbf{x} - \frac{b_i - z_i - (\mathbf{A}\mathbf{x})_i}
{\|\mathbf{a}_i\|^2}\,\overline{\mathbf{a}_i}\right\|^2 = \|\mathbf{x}_\star - \mathbf{x}\|^2 -
\frac{|(\mathbf{A}(\mathbf{x}_\star - \mathbf{x}))_i|^2}{\|\mathbf{a}_i\|^2} +
\frac{|(b_i - z_i - (\mathbf{A}\mathbf{x}_\star)_i)|^2}{\|\mathbf{a}_i\|^2}\,;$$
for a zero row both fractions are $0$ and the step is the identity. The row-action identity of
`NLAlib.norm_sub_kaczmarzIterate_succ_sq` at the constant index sequence $\iota \equiv i$ and the
right-hand side $\mathbf{b} - \mathbf{z}$, from the current point.
[ZouziasFreris2013, (5)] with the noise $b_i - z_i - (\mathbf{A}\mathbf{x}_\star)_i$. -/
private lemma norm_sub_fst_step_sq [Finite m] (A : Matrix m n 𝕜) (i : m) (bb : m → 𝕜)
    (x xs : n → 𝕜) :
    ‖WithLp.toLp 2 (xs - (x + ((bb i - (A *ᵥ x) i) /
      ((‖WithLp.toLp 2 (A i)‖ ^ 2 : ℝ) : 𝕜)) • star (A i)))‖ ^ 2 =
      ‖WithLp.toLp 2 (xs - x)‖ ^ 2 -
        ‖(A *ᵥ (xs - x)) i‖ ^ 2 / ‖WithLp.toLp 2 (A i)‖ ^ 2 +
        ‖(bb - A *ᵥ xs) i‖ ^ 2 / ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite m
  rw [add_div_smul_star_eq_kaczmarzIterate_one]
  exact norm_sub_kaczmarzIterate_succ_sq (A := A) (b := bb) (x₀ := x) (fun _ => i) xs 0

omit [Fintype n] in
/-- **Pythagoras for one column projection from an arbitrary point**: for a reference point
$\mathbf{z}_\star$ in the null space of $\mathbf{A}^{\mathsf{H}}$, with $\mathbf{a}^{(j)}$ the
columns of $\mathbf{A}$,
$$\left\|\mathbf{z}_\star - \mathbf{z} +
\frac{\langle\mathbf{a}^{(j)}, \mathbf{z}\rangle}{\|\mathbf{a}^{(j)}\|^2}
\mathbf{a}^{(j)}\right\|^2 = \|\mathbf{z}_\star - \mathbf{z}\|^2 -
\frac{|(\mathbf{A}^{\mathsf{H}}(\mathbf{z}_\star - \mathbf{z}))_j|^2}{\|\mathbf{a}^{(j)}\|^2}\,,$$
and a zero column leaves $\mathbf{z}$ alone. The Kaczmarz step of
`NLAlib.norm_sub_kaczmarzIterate_succ_sq` at $\mathbf{A}^{\mathsf{H}}$ with right-hand side
$\mathbf{0}$, whose noise term vanishes because $\mathbf{A}^{\mathsf{H}}\mathbf{z}_\star =
\mathbf{0}$. [ZouziasFreris2013, proof of Theorem 2]. -/
private lemma norm_sub_snd_step_sq [Finite n] (A : Matrix m n 𝕜) (j : n) {zs : m → 𝕜}
    (hzs : Aᴴ *ᵥ zs = 0) (z : m → 𝕜) :
    ‖WithLp.toLp 2 (zs - (z + ((0 - (Aᴴ *ᵥ z) j) /
      ((‖WithLp.toLp 2 (Aᴴ j)‖ ^ 2 : ℝ) : 𝕜)) • star (Aᴴ j)))‖ ^ 2 =
      ‖WithLp.toLp 2 (zs - z)‖ ^ 2 -
        ‖(Aᴴ *ᵥ (zs - z)) j‖ ^ 2 / ‖WithLp.toLp 2 (Aᴴ j)‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite n
  have h : z + ((0 - (Aᴴ *ᵥ z) j) / ((‖WithLp.toLp 2 (Aᴴ j)‖ ^ 2 : ℝ) : 𝕜)) • star (Aᴴ j) =
      kaczmarzIterate Aᴴ (fun _ => j) 0 z 1 := by
    rw [kaczmarzIterate_succ, kaczmarzIterate_zero]; simp
  rw [h, norm_sub_kaczmarzIterate_succ_sq (A := Aᴴ) (b := (0 : n → 𝕜)) (x₀ := z)
    (fun _ => j) zs 0, hzs]
  simp

/-- **The one-step identity of the row projection**, for any reference point $\mathbf{x}_\star$ and
every row: with $\mathbf{x}_q$ and $\mathbf{z}_q$ the components of
$\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q)$,
$$\|\mathbf{x}_\star - \mathbf{x}_{q+1}\|^2 = \|\mathbf{x}_\star - \mathbf{x}_q\|^2 -
\frac{|(\mathbf{A}(\mathbf{x}_\star - \mathbf{x}_q))_{\iota_q.1}|^2}
{\|\mathbf{a}_{\iota_q.1}\|^2} +
\frac{|(b_{\iota_q.1} - (\mathbf{z}_q)_{\iota_q.1} - (\mathbf{A}\mathbf{x}_\star)_{\iota_q.1})|^2}
{\|\mathbf{a}_{\iota_q.1}\|^2}\,,$$
and a zero row leaves $\mathbf{x}_q$ alone. [ZouziasFreris2013, (5)] with
$\mathbf{w} = \mathbf{b}_{\mathsf{R}(\mathbf{A})^{\perp}} - \mathbf{z}_q$. -/
theorem norm_sub_extendedKaczmarzIterate_succ_fst_sq (A : Matrix m n 𝕜) (ι : ℕ → m × n)
    (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (xs : n → 𝕜) (q : ℕ) :
    ‖WithLp.toLp 2 (xs - (extendedKaczmarzIterate A ι b x₀ z₀ (q + 1)).1)‖ ^ 2 =
      ‖WithLp.toLp 2 (xs - (extendedKaczmarzIterate A ι b x₀ z₀ q).1)‖ ^ 2 -
        ‖(A *ᵥ (xs - (extendedKaczmarzIterate A ι b x₀ z₀ q).1)) (ι q).1‖ ^ 2 /
          ‖WithLp.toLp 2 (A (ι q).1)‖ ^ 2 +
        ‖(b - (extendedKaczmarzIterate A ι b x₀ z₀ q).2 - A *ᵥ xs) (ι q).1‖ ^ 2 /
          ‖WithLp.toLp 2 (A (ι q).1)‖ ^ 2 := by
  rw [extendedKaczmarzIterate_fst_succ]
  exact norm_sub_fst_step_sq A (ι q).1 (b - (extendedKaczmarzIterate A ι b x₀ z₀ q).2)
    (extendedKaczmarzIterate A ι b x₀ z₀ q).1 xs

/-- **The one-step identity of the column projection**, for a reference point $\mathbf{z}_\star$ in
the null space of $\mathbf{A}^{\mathsf{H}}$: with $\mathbf{z}_q$ the second component of
$\mathsf{extendedKaczmarzIterate}(\mathbf{A}, \iota, \mathbf{b}, \mathbf{x}_0, \mathbf{z}_0, q)$,
$$\|\mathbf{z}_\star - \mathbf{z}_{q+1}\|^2 = \|\mathbf{z}_\star - \mathbf{z}_q\|^2 -
\frac{|(\mathbf{A}^{\mathsf{H}}(\mathbf{z}_\star - \mathbf{z}_q))_{\iota_q.2}|^2}
{\|\mathbf{a}^{(\iota_q.2)}\|^2}\,,$$
and a zero column leaves $\mathbf{z}_q$ alone. [ZouziasFreris2013, proof of Theorem 2]. -/
theorem norm_sub_extendedKaczmarzIterate_succ_snd_sq (A : Matrix m n 𝕜) (ι : ℕ → m × n)
    (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) {zs : m → 𝕜} (hzs : Aᴴ *ᵥ zs = 0) (q : ℕ) :
    ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A ι b x₀ z₀ (q + 1)).2)‖ ^ 2 =
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzIterate A ι b x₀ z₀ q).2)‖ ^ 2 -
        ‖(Aᴴ *ᵥ (zs - (extendedKaczmarzIterate A ι b x₀ z₀ q).2)) (ι q).2‖ ^ 2 /
          ‖WithLp.toLp 2 (Aᴴ (ι q).2)‖ ^ 2 := by
  rw [extendedKaczmarzIterate_snd_succ]
  exact norm_sub_snd_step_sq A (ι q).2 hzs _

omit [Fintype m] in
/-- One row projection zeroes its own residual. -/
private lemma mulVec_add_div_smul_star_apply [Finite m] (A : Matrix m n 𝕜) (i : m) (bb : m → 𝕜)
    (x : n → 𝕜) (hrow : A i ≠ 0) :
    (A *ᵥ (x + ((bb i - (A *ᵥ x) i) /
      ((‖WithLp.toLp 2 (A i)‖ ^ 2 : ℝ) : 𝕜)) • star (A i))) i = bb i := by
  classical
  let _ := Fintype.ofFinite m
  rw [add_div_smul_star_eq_kaczmarzIterate_one]
  exact mulVec_kaczmarzIterate_succ_apply (A := A) (b := bb) (x₀ := x) (ι := fun _ => i) (q := 0)
    hrow

/-- **Each row step solves its corrected equation**: if row $\iota_q.1$ of $\mathbf{A}$ is nonzero,
the next row component satisfies
$(\mathbf{A}\mathbf{x}_{q+1})_{\iota_q.1} = b_{\iota_q.1} - (\mathbf{z}_q)_{\iota_q.1}$, the
equation of the corrected system at that row. [ZouziasFreris2013, (2.2)] for the row action. -/
theorem mulVec_extendedKaczmarzIterate_fst_succ_apply (A : Matrix m n 𝕜) (ι : ℕ → m × n)
    (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ) (hrow : A (ι q).1 ≠ 0) :
    (A *ᵥ (extendedKaczmarzIterate A ι b x₀ z₀ (q + 1)).1) (ι q).1 =
      b (ι q).1 - (extendedKaczmarzIterate A ι b x₀ z₀ q).2 (ι q).1 := by
  have h := mulVec_add_div_smul_star_apply A (ι q).1
    (b - (extendedKaczmarzIterate A ι b x₀ z₀ q).2)
    (extendedKaczmarzIterate A ι b x₀ z₀ q).1 hrow
  simp only [Pi.sub_apply] at h
  rw [extendedKaczmarzIterate_fst_succ]
  exact h

/-! ### The sampling law of the index pairs -/

/-- The **squared-norm row-column sampling distribution** of the extended Kaczmarz method: the law
of the index pair $(\iota.1, \iota.2)$, with the row drawn with probability
$p_i = \|\mathbf{a}_i\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$ and the column with probability
$q_j = \|\mathbf{a}^{(j)}\|^2/\|\mathbf{A}\|_{\mathsf{F}}^2$ independently, so that
$$p_{ij} = \frac{\|\mathbf{a}_i\|^2\|\mathbf{a}^{(j)}\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^4}\,.$$
The column weights are the row weights of $\mathbf{A}^{\mathsf{H}}$, so
`NLAlib.rowNormSqDistribution Aᴴ` supplies them and this definition only takes their product. The
weights sum to one for $\mathbf{A} \ne \mathbf{0}$ (`NLAlib.sum_rowColumnNormSqDistribution`);
their junk value at $\mathbf{A} = \mathbf{0}$ is all zero, as for the row weights.
[ZouziasFreris2013, Algorithm 3, steps 4 and 5]. -/
noncomputable def rowColumnNormSqDistribution (A : Matrix m n 𝕜) : m × n → ℝ≥0 :=
  fun p => rowNormSqDistribution A p.1 * rowNormSqDistribution Aᴴ p.2

/-- The row-column weights as real numbers:
$p_{ij} = \|\mathbf{a}_i\|^2\|\mathbf{a}^{(j)}\|^2/\|\mathbf{A}\|_{\mathsf{F}}^4$, with
$\mathbf{a}_i$ the rows and $\mathbf{a}^{(j)}$ the columns of $\mathbf{A}$. -/
theorem coe_rowColumnNormSqDistribution (A : Matrix m n 𝕜) (p : m × n) :
    (rowColumnNormSqDistribution A p : ℝ) =
      (rowNormSqDistribution A p.1 : ℝ) * (rowNormSqDistribution Aᴴ p.2 : ℝ) := by
  simp [rowColumnNormSqDistribution]

/-- The row-column weights of a nonzero matrix sum to one:
$\sum_{i,j} p_{ij} = 1$ for $\mathbf{A} \ne \mathbf{0}$, the product of the two marginal sums
`NLAlib.sum_rowNormSqDistribution`. -/
theorem sum_rowColumnNormSqDistribution {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∑ p, rowColumnNormSqDistribution A p = 1 := by
  have hA' : Aᴴ ≠ 0 := by simpa [Matrix.conjTranspose_eq_zero] using hA
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [rowColumnNormSqDistribution]
  calc ∑ i, ∑ j, rowNormSqDistribution A i * rowNormSqDistribution Aᴴ j
      = ∑ i, rowNormSqDistribution A i * ∑ j, rowNormSqDistribution Aᴴ j :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    _ = ∑ i, rowNormSqDistribution A i * 1 := by rw [sum_rowNormSqDistribution hA']
    _ = (∑ i, rowNormSqDistribution A i) * 1 := (Finset.sum_mul ..).symm
    _ = 1 := by rw [sum_rowNormSqDistribution hA, mul_one]

/-- The squared-row-norm weights turn a sum of quotients by squared row norms into the same sum
divided by the squared Frobenius norm, for a numerator vanishing on the zero rows. -/
private lemma sum_rowNormSqDistribution_mul_div (A : Matrix m n 𝕜) {t : m → ℝ}
    (ht : ∀ i, A i = 0 → t i = 0) :
    ∑ i, (rowNormSqDistribution A i : ℝ) * (t i / ‖WithLp.toLp 2 (A i)‖ ^ 2) =
      (∑ i, t i) / frobNorm A ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ => coe_rowNormSqDistribution_mul_div A i (ht i)]
  exact (Finset.sum_div Finset.univ t (frobNorm A ^ 2)).symm

/-- The same sum is bounded by the divided sum for a nonnegative numerator, with a gap on the zero
rows. -/
private lemma sum_rowNormSqDistribution_mul_div_le (A : Matrix m n 𝕜) {t : m → ℝ}
    (ht : ∀ i, 0 ≤ t i) :
    ∑ i, (rowNormSqDistribution A i : ℝ) * (t i / ‖WithLp.toLp 2 (A i)‖ ^ 2) ≤
      (∑ i, t i) / frobNorm A ^ 2 := by
  exact (Finset.sum_le_sum fun i _ => coe_rowNormSqDistribution_mul_div_le A i (ht i)).trans_eq
    (Finset.sum_div Finset.univ t (frobNorm A ^ 2)).symm

/-- The row-column law summed against a function of the row alone is the row law summed against it:
the column weights sum to one. -/
private lemma sum_rowColumn_weight_mul_row {A : Matrix m n 𝕜} (hA : A ≠ 0) (t : m → ℝ) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) * t p.1 =
      ∑ i, (rowNormSqDistribution A i : ℝ) * t i := by
  have hA' : Aᴴ ≠ 0 := by simpa [Matrix.conjTranspose_eq_zero] using hA
  have hsum : ∑ j, (rowNormSqDistribution Aᴴ j : ℝ) = 1 := by
    rw [← NNReal.coe_sum, sum_rowNormSqDistribution hA', NNReal.coe_one]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j, (rowColumnNormSqDistribution A (i, j) : ℝ) * t i
      = ∑ j, (rowNormSqDistribution Aᴴ j : ℝ) * ((rowNormSqDistribution A i : ℝ) * t i) :=
        Finset.sum_congr rfl fun j _ => by
          rw [coe_rowColumnNormSqDistribution]; ring
    _ = (∑ j, (rowNormSqDistribution Aᴴ j : ℝ)) * ((rowNormSqDistribution A i : ℝ) * t i) :=
        (Finset.sum_mul ..).symm
    _ = (rowNormSqDistribution A i : ℝ) * t i := by rw [hsum, one_mul]

/-- The row-column law summed against a function of the column alone is the column law summed
against it: the row weights sum to one. -/
private lemma sum_rowColumn_weight_mul_col {A : Matrix m n 𝕜} (hA : A ≠ 0) (t : n → ℝ) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) * t p.2 =
      ∑ j, (rowNormSqDistribution Aᴴ j : ℝ) * t j := by
  have hsum : ∑ i, (rowNormSqDistribution A i : ℝ) = 1 := by
    rw [← NNReal.coe_sum, sum_rowNormSqDistribution hA, NNReal.coe_one]
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i, (rowColumnNormSqDistribution A (i, j) : ℝ) * t j
      = ∑ i, (rowNormSqDistribution A i : ℝ) * ((rowNormSqDistribution Aᴴ j : ℝ) * t j) :=
        Finset.sum_congr rfl fun i _ => by
          rw [coe_rowColumnNormSqDistribution]; ring
    _ = (∑ i, (rowNormSqDistribution A i : ℝ)) * ((rowNormSqDistribution Aᴴ j : ℝ) * t j) :=
        (Finset.sum_mul ..).symm
    _ = (rowNormSqDistribution Aᴴ j : ℝ) * t j := by rw [hsum, one_mul]

/-! ### Conditioning on the past of the index-pair sequence -/

/-- One extended Kaczmarz step is continuous in the state. -/
theorem continuous_extendedKaczmarzStep (A : Matrix m n 𝕜) (b : m → 𝕜) (p : m × n) :
    Continuous (extendedKaczmarzStep A b p) := by
  unfold extendedKaczmarzStep
  fun_prop

/-- The $q$-th extended Kaczmarz iterate depends only on the first $q$ index pairs. -/
theorem dependsOn_extendedKaczmarzIterate (A : Matrix m n 𝕜) (b : m → 𝕜) (x₀ : n → 𝕜)
    (z₀ : m → 𝕜) (q : ℕ) :
    DependsOn (fun ι : ℕ → m × n => extendedKaczmarzIterate A ι b x₀ z₀ q) (Set.Iio q) := by
  induction q with
  | zero => intro ι κ _; rfl
  | succ q ih =>
    intro ι κ h
    have h' : extendedKaczmarzIterate A ι b x₀ z₀ q =
        extendedKaczmarzIterate A κ b x₀ z₀ q :=
      ih fun i hi => h i (lt_trans hi q.lt_succ_self)
    change extendedKaczmarzStep A b (ι q) (extendedKaczmarzIterate A ι b x₀ z₀ q) =
      extendedKaczmarzStep A b (κ q) (extendedKaczmarzIterate A κ b x₀ z₀ q)
    rw [h', h q q.lt_succ_self]

/-- A function of the $q$-th extended Kaczmarz iterate is bounded: the iterate takes finitely many
values, one for each tuple of the first $q$ index pairs. -/
theorem exists_forall_norm_le_extendedKaczmarzIterate {E : Type*} [NormedAddCommGroup E]
    (A : Matrix m n 𝕜) (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ)
    (f : (n → 𝕜) × (m → 𝕜) → E) :
    ∃ R, ∀ ι : ℕ → m × n, ‖f (extendedKaczmarzIterate A ι b x₀ z₀ q)‖ ≤ R := by
  rcases isEmpty_or_nonempty (m × n) with hp | hp
  · exact ⟨0, fun ι => (hp.false (ι 0)).elim⟩
  obtain ⟨p₀⟩ := hp
  obtain ⟨e, he⟩ : ∃ e : (Fin q → m × n) → ℕ → m × n,
      ∀ s (j : ℕ) (h : j < q), e s j = s ⟨j, h⟩ :=
    ⟨fun s j => if h : j < q then s ⟨j, h⟩ else p₀, fun s j h => dif_pos h⟩
  refine ⟨∑ s : Fin q → m × n, ‖f (extendedKaczmarzIterate A (e s) b x₀ z₀ q)‖, fun ι => ?_⟩
  have h : extendedKaczmarzIterate A ι b x₀ z₀ q =
      extendedKaczmarzIterate A (e fun j => ι j) b x₀ z₀ q :=
    dependsOn_extendedKaczmarzIterate A b x₀ z₀ q fun j hj => by
      rw [he _ j (Set.mem_Iio.mp hj)]
  calc ‖f (extendedKaczmarzIterate A ι b x₀ z₀ q)‖
      = ‖f (extendedKaczmarzIterate A (e fun j => ι j) b x₀ z₀ q)‖ := by rw [h]
    _ ≤ _ := Finset.single_le_sum
        (f := fun s => ‖f (extendedKaczmarzIterate A (e s) b x₀ z₀ q)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

section Random

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace m]
  [MeasurableSingletonClass m] [MeasurableSpace n] [MeasurableSingletonClass n]
  {A : Matrix m n 𝕜} {b : m → 𝕜} {ι : Ω → ℕ → m × n} {x₀ : n → 𝕜} {z₀ : m → 𝕜}

/-- The $q$-th extended Kaczmarz iterate is a measurable function of the pair sequence. -/
theorem measurable_extendedKaczmarzIterate (A : Matrix m n 𝕜) (b : m → 𝕜) (x₀ : n → 𝕜)
    (z₀ : m → 𝕜) (q : ℕ) :
    Measurable fun ι : ℕ → m × n => extendedKaczmarzIterate A ι b x₀ z₀ q := by
  have hstep : Measurable fun r : ((n → 𝕜) × (m → 𝕜)) × (m × n) =>
      extendedKaczmarzStep A b r.2 r.1 :=
    measurable_from_prod_countable_left fun p => (continuous_extendedKaczmarzStep A b p).measurable
  induction q with
  | zero => exact measurable_const
  | succ q ih =>
    have h : Measurable fun a : ℕ → m × n =>
        extendedKaczmarzStep A b (a q) (extendedKaczmarzIterate A a b x₀ z₀ q) :=
      hstep.comp (ih.prodMk (measurable_pi_apply q))
    simpa only [extendedKaczmarzIterate_succ] using h

/-- A continuous function of the extended Kaczmarz iterate is integrable. -/
theorem integrable_comp_extendedKaczmarzIterate {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure μ] (hι : AEMeasurable ι μ) (A : Matrix m n 𝕜) (b : m → 𝕜) (x₀ : n → 𝕜)
    (z₀ : m → 𝕜) (q : ℕ) {f : (n → 𝕜) × (m → 𝕜) → E} (hf : Continuous f) :
    Integrable (fun ω => f (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q)) μ := by
  obtain ⟨R, hR⟩ := exists_forall_norm_le_extendedKaczmarzIterate A b x₀ z₀ q f
  exact Integrable.of_bound (hf.comp_aestronglyMeasurable
    ((measurable_extendedKaczmarzIterate A b x₀ z₀ q).comp_aemeasurable hι).aestronglyMeasurable) R
    (ae_of_all _ fun ω => hR (ι ω))

/-- Conditioning on the past for the extended Kaczmarz iterate: a measurable function of the
iterate and of the $q$-th index pair, integrated, is the integral over the past of its average over
the pair law. -/
theorem integral_extendedKaczmarzIterate_of_hasLaw_iidSequence
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {w : m × n → ℝ≥0} (hw : ∑ p, w p = 1)
    (hι : HasLaw ι (iidSequence (samplingMeasure w)) μ)
    (A : Matrix m n 𝕜) (b : m → 𝕜) (x₀ : n → 𝕜) (z₀ : m → 𝕜) (q : ℕ)
    {f : ((n → 𝕜) × (m → 𝕜)) × (m × n) → E}
    (hf : ∀ p, Continuous fun s => f (s, p)) :
    ∫ ω, f (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q, ι ω q) ∂μ =
      ∫ ω, ∫ p, f (extendedKaczmarzIterate A (ι ω) b x₀ z₀ q, p) ∂samplingMeasure w ∂μ := by
  have := isProbabilityMeasure_samplingMeasure w hw
  have : IsProbabilityMeasure μ := hι.isProbabilityMeasure
  have hF := measurable_extendedKaczmarzIterate A b x₀ z₀ q
  have hFS : AEMeasurable (fun ω => extendedKaczmarzIterate A (ι ω) b x₀ z₀ q) μ :=
    hF.comp_aemeasurable hι.aemeasurable
  have hg : Continuous fun s : (n → 𝕜) × (m → 𝕜) => ∑ p : m × n, ‖f (s, p)‖ :=
    continuous_finsetSum _ fun p _ => (hf p).norm
  have hgi : Integrable (fun s => ∑ p : m × n, ‖f (s, p)‖)
      (μ.map fun ω => extendedKaczmarzIterate A (ι ω) b x₀ z₀ q) :=
    (integrable_map_measure hg.aestronglyMeasurable hFS).mpr
      (integrable_comp_extendedKaczmarzIterate hι.aemeasurable A b x₀ z₀ q hg)
  have hfm : Measurable f := measurable_from_prod_countable_left fun p => (hf p).measurable
  exact hι.integral_comp_eq_integral_integral_of_dependsOn hF
    (dependsOn_extendedKaczmarzIterate A b x₀ z₀ q)
    ((hgi.comp_fst _).mono' hfm.aestronglyMeasurable (ae_of_all _ fun y =>
      Finset.single_le_sum (f := fun p => ‖f (y.1, p)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ y.2)))

end Random

/-! ### The averaged one-step inequalities -/

/-- The row component of one step is continuous in the state. -/
theorem continuous_fst_extendedKaczmarzStep (A : Matrix m n 𝕜) (b : m → 𝕜) (p : m × n) :
    Continuous fun s : (n → 𝕜) × (m → 𝕜) => (extendedKaczmarzStep A b p s).1 :=
  continuous_fst.comp (continuous_extendedKaczmarzStep A b p)

/-- The column component of one step is continuous in the state. -/
theorem continuous_snd_extendedKaczmarzStep (A : Matrix m n 𝕜) (b : m → 𝕜) (p : m × n) :
    Continuous fun s : (n → 𝕜) × (m → 𝕜) => (extendedKaczmarzStep A b p s).2 :=
  continuous_snd.comp (continuous_extendedKaczmarzStep A b p)

/-- The row-column law summed against a quotient by the squared row norms of
$\mathbf{A}\mathbf{v}$ is
the quotient by the squared Frobenius norm: the identity that turns the averaged row-projection
error into the contraction term. [StrohmerVershynin2009, proof of Theorem 2]. -/
private lemma sum_rowColumn_weight_mul_div_mulVec {A : Matrix m n 𝕜} (hA : A ≠ 0)
    (v : n → 𝕜) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        (‖(A *ᵥ v) p.1‖ ^ 2 / ‖WithLp.toLp 2 (A p.1)‖ ^ 2) =
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 / frobNorm A ^ 2 := by
  rw [sum_rowColumn_weight_mul_row hA
      (fun i => ‖(A *ᵥ v) i‖ ^ 2 / ‖WithLp.toLp 2 (A i)‖ ^ 2),
    sum_rowNormSqDistribution_mul_div A fun i h => by
      rw [mulVec_apply_eq_zero_of_row_eq_zero h, norm_zero, zero_pow two_ne_zero],
    EuclideanSpace.norm_sq_eq]

/-- The same sum for a vector that need not vanish on the zero rows is an inequality: the gap is
the numerator on the zero rows, which the sampling law never selects. -/
private lemma sum_rowColumn_weight_mul_div_le {A : Matrix m n 𝕜} (hA : A ≠ 0) (v : m → 𝕜) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        (‖v p.1‖ ^ 2 / ‖WithLp.toLp 2 (A p.1)‖ ^ 2) ≤
      ‖WithLp.toLp 2 v‖ ^ 2 / frobNorm A ^ 2 := by
  calc ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        (‖v p.1‖ ^ 2 / ‖WithLp.toLp 2 (A p.1)‖ ^ 2)
      = ∑ i, (rowNormSqDistribution A i : ℝ) *
          (‖v i‖ ^ 2 / ‖WithLp.toLp 2 (A i)‖ ^ 2) :=
        sum_rowColumn_weight_mul_row hA (fun i => ‖v i‖ ^ 2 / ‖WithLp.toLp 2 (A i)‖ ^ 2)
    _ ≤ (∑ i, ‖v i‖ ^ 2) / frobNorm A ^ 2 :=
        sum_rowNormSqDistribution_mul_div_le A fun i => sq_nonneg (‖v i‖)
    _ = ‖WithLp.toLp 2 v‖ ^ 2 / frobNorm A ^ 2 := by rw [EuclideanSpace.norm_sq_eq]

/-- The row-column law summed against a quotient by the squared column norms of
$\mathbf{A}^{\mathsf{H}}\mathbf{v}$ is the quotient by the squared Frobenius norm, for the column
projection. [ZouziasFreris2013, proof of Theorem 2]. -/
private lemma sum_rowColumn_weight_mul_div_mulVec_conjTranspose {A : Matrix m n 𝕜} (hA : A ≠ 0)
    (v : m → 𝕜) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        (‖(Aᴴ *ᵥ v) p.2‖ ^ 2 / ‖WithLp.toLp 2 (Aᴴ p.2)‖ ^ 2) =
      ‖WithLp.toLp 2 (Aᴴ *ᵥ v)‖ ^ 2 / frobNorm A ^ 2 := by
  rw [sum_rowColumn_weight_mul_col hA
      (fun j => ‖(Aᴴ *ᵥ v) j‖ ^ 2 / ‖WithLp.toLp 2 (Aᴴ j)‖ ^ 2),
    sum_rowNormSqDistribution_mul_div Aᴴ fun j h => by
      rw [mulVec_apply_eq_zero_of_row_eq_zero h, norm_zero, zero_pow two_ne_zero],
    EuclideanSpace.norm_sq_eq, frobNorm_conjTranspose]

/-- **The averaged one-step inequality of the row projection**: from the state
$(\mathbf{x}, \mathbf{z})$, averaged over the sampled pair with the row weights by the row and the
column weights by the column, the squared error of the row step about
$\mathbf{x}_\star = \mathbf{A}^{+}\mathbf{b}$ is at most
$$\|\mathbf{x}_\star - \mathbf{x}\|^2 - \frac{\|\mathbf{A}(\mathbf{x}_\star - \mathbf{x})\|^2}
{\|\mathbf{A}\|_{\mathsf{F}}^2} + \frac{\|\mathbf{z}_\star - \mathbf{z}\|^2}
{\|\mathbf{A}\|_{\mathsf{F}}^2}\,,$$
where $\mathbf{A}\mathbf{x}_\star = \mathbf{b} - \mathbf{z}_\star$, because the driving term of the
one-step identity is the column error at the sampled row. The second term is an inequality when
a row
of $\mathbf{A}$ is zero: the loss is the column error on the zero rows.
[ZouziasFreris2013, proof of Theorem 8]; [StrohmerVershynin2009, proof of Theorem 2]. -/
theorem sum_rowColumn_norm_sub_fst_extendedKaczmarzStep_sq_le
    {A : Matrix m n 𝕜} (hA : A ≠ 0) {b : m → 𝕜}
    {xl : n → 𝕜} {zs : m → 𝕜} (hb : b - A *ᵥ xl = zs) (x : n → 𝕜) (z : m → 𝕜) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p (x, z)).1)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (xl - x)‖ ^ 2 -
        ‖WithLp.toLp 2 (A *ᵥ (xl - x))‖ ^ 2 / frobNorm A ^ 2 +
        ‖WithLp.toLp 2 (zs - z)‖ ^ 2 / frobNorm A ^ 2 := by
  have hsum : ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) = 1 := by
    rw [← NNReal.coe_sum, sum_rowColumnNormSqDistribution hA, NNReal.coe_one]
  have hnoise : (b - z) - A *ᵥ xl = zs - z := by
    have h1 : (b - z) - A *ᵥ xl = (b - A *ᵥ xl) - z := by abel
    rw [h1, hb]
  have hterm : ∀ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
      ‖WithLp.toLp 2 (xl - (extendedKaczmarzStep A b p (x, z)).1)‖ ^ 2 =
      (rowColumnNormSqDistribution A p : ℝ) * ‖WithLp.toLp 2 (xl - x)‖ ^ 2 -
        (rowColumnNormSqDistribution A p : ℝ) *
          (‖(A *ᵥ (xl - x)) p.1‖ ^ 2 / ‖WithLp.toLp 2 (A p.1)‖ ^ 2) +
        (rowColumnNormSqDistribution A p : ℝ) *
          (‖(zs - z) p.1‖ ^ 2 / ‖WithLp.toLp 2 (A p.1)‖ ^ 2) := fun p => by
    have hstep : (extendedKaczmarzStep A b p (x, z)).1 = x +
        (((b - z) p.1 - (A *ᵥ x) p.1) /
          ((‖WithLp.toLp 2 (A p.1)‖ ^ 2 : ℝ) : 𝕜)) • star (A p.1) := rfl
    rw [hstep, norm_sub_fst_step_sq A p.1 (b - z) x xl, hnoise]
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    show ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) * ‖WithLp.toLp 2 (xl - x)‖ ^ 2 =
        ‖WithLp.toLp 2 (xl - x)‖ ^ 2 from by
      rw [← Finset.sum_mul, hsum, one_mul],
    sum_rowColumn_weight_mul_div_mulVec hA (xl - x)]
  have hle := sum_rowColumn_weight_mul_div_le (A := A) hA (zs - z)
  linarith

/-- **The averaged one-step identity of the column projection**: averaged over the sampled pair, the
squared column error about a point $\mathbf{z}_\star$ in the null space of $\mathbf{A}^{\mathsf{H}}$
satisfies
$$\|\mathbf{z}_\star - \mathbf{z}_{q+1}\|^2 = \|\mathbf{z}_\star - \mathbf{z}_q\|^2 -
\frac{\|\mathbf{A}^{\mathsf{H}}(\mathbf{z}_\star - \mathbf{z}_q)\|^2}
{\|\mathbf{A}\|_{\mathsf{F}}^2}$$
in the average; a zero column costs nothing, because a zero column contributes $0$ to
$\|\mathbf{A}^{\mathsf{H}}(\mathbf{z}_\star - \mathbf{z}_q)\|^2$ as well.
[ZouziasFreris2013, proof of Theorem 2]. -/
theorem sum_rowColumn_norm_sub_snd_extendedKaczmarzStep_sq
    {A : Matrix m n 𝕜} {b : m → 𝕜} (hA : A ≠ 0)
    {zs : m → 𝕜}
    (hzs : Aᴴ *ᵥ zs = 0) (x : n → 𝕜) (z : m → 𝕜) :
    ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
        ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p (x, z)).2)‖ ^ 2 =
      ‖WithLp.toLp 2 (zs - z)‖ ^ 2 -
        ‖WithLp.toLp 2 (Aᴴ *ᵥ (zs - z))‖ ^ 2 / frobNorm A ^ 2 := by
  have hsum : ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) = 1 := by
    rw [← NNReal.coe_sum, sum_rowColumnNormSqDistribution hA, NNReal.coe_one]
  have hterm : ∀ p : m × n, (rowColumnNormSqDistribution A p : ℝ) *
      ‖WithLp.toLp 2 (zs - (extendedKaczmarzStep A b p (x, z)).2)‖ ^ 2 =
      (rowColumnNormSqDistribution A p : ℝ) * ‖WithLp.toLp 2 (zs - z)‖ ^ 2 -
        (rowColumnNormSqDistribution A p : ℝ) *
          (‖(Aᴴ *ᵥ (zs - z)) p.2‖ ^ 2 / ‖WithLp.toLp 2 (Aᴴ p.2)‖ ^ 2) := fun p => by
    have hstep : (extendedKaczmarzStep A b p (x, z)).2 = z +
        ((0 - (Aᴴ *ᵥ z) p.2) / ((‖WithLp.toLp 2 (Aᴴ p.2)‖ ^ 2 : ℝ) : 𝕜)) • star (Aᴴ p.2) :=
      rfl
    rw [hstep, norm_sub_snd_step_sq A p.2 hzs]
    ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib,
    show ∑ p : m × n, (rowColumnNormSqDistribution A p : ℝ) * ‖WithLp.toLp 2 (zs - z)‖ ^ 2 =
        ‖WithLp.toLp 2 (zs - z)‖ ^ 2 from by
      rw [← Finset.sum_mul, hsum, one_mul],
    sum_rowColumn_weight_mul_div_mulVec_conjTranspose hA (zs - z)]

/-- **The row-space lower bound** behind one row projection: for a vector in the row space of
$\mathbf{A}$,
$$\frac{\|\mathbf{v}\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2} \le
\frac{\|\mathbf{A}\mathbf{v}\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,,$$
with no rank assumption, since $\mathbf{v}$ ranges over the row space only.
[ZouziasFreris2013, Lemma 6]; [StrohmerVershynin2009, proof of Theorem 2]. -/
theorem one_div_frobPseudoConditionNumber_sq_mul_norm_sq_le_div_frobNorm_sq
    {A : Matrix m n 𝕜} (hA : A ≠ 0) {v : n → 𝕜} (hv : v ∈ LinearMap.range Aᴴ.mulVecLin) :
    (1 / frobPseudoConditionNumber A ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 ≤
      ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 / frobNorm A ^ 2 := by
  have hc : (0 : ℝ) < frobNorm A ^ 2 := by
    have h : frobNorm A ≠ 0 := fun h => hA (frobNorm_eq_zero_iff.mp h)
    positivity
  have hp : (0 : ℝ) < specNorm (pinv A) ^ 2 := by
    have h : specNorm (pinv A) ≠ 0 := fun h => hA (pinv_eq_zero.mp (specNorm_eq_zero_iff.mp h))
    positivity
  have h2 : ‖WithLp.toLp 2 v‖ ^ 2 ≤ specNorm (pinv A) ^ 2 * ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_specNorm_pinv_mul_norm_mulVec_of_mem_range A hv) 2
    rwa [mul_pow] at h
  rw [frobPseudoConditionNumber_def, mul_pow, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) hc]
  nlinarith [h2]

/-- **The column-space lower bound** behind one column projection: for a vector in the column space
of $\mathbf{A}$, the same bound with $\mathbf{A}^{\mathsf{H}}$ in place of $\mathbf{A}$,
$$\frac{\|\mathbf{v}\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2\|\mathbf{A}^{+}\|_2^2} \le
\frac{\|\mathbf{A}^{\mathsf{H}}\mathbf{v}\|^2}{\|\mathbf{A}\|_{\mathsf{F}}^2}\,,$$
by the row-space bound at $\mathbf{A}^{\mathsf{H}}$. [ZouziasFreris2013, Lemma 6] at
$\mathbf{A}^{\mathsf{H}}$. -/
theorem one_div_frobPseudoConditionNumber_sq_mul_norm_sq_le_div_frobNorm_sq_conjTranspose
    {A : Matrix m n 𝕜} (hA : A ≠ 0) {v : m → 𝕜} (hv : v ∈ LinearMap.range A.mulVecLin) :
    (1 / frobPseudoConditionNumber A ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 ≤
      ‖WithLp.toLp 2 (Aᴴ *ᵥ v)‖ ^ 2 / frobNorm A ^ 2 := by
  have hA' : Aᴴ ≠ 0 := by simpa [Matrix.conjTranspose_eq_zero] using hA
  have h := one_div_frobPseudoConditionNumber_sq_mul_norm_sq_le_div_frobNorm_sq (A := Aᴴ) hA'
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hv)
  simpa only [frobPseudoConditionNumber_conjTranspose, frobNorm_conjTranspose,
    Matrix.conjTranspose_conjTranspose] using h

end NLAlib
