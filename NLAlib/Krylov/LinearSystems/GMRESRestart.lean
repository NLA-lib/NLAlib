/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.LinearSystems.GMRES

/-!
# Restarted GMRES

Restarted GMRES keeps the storage of the Krylov basis bounded by fixing a **cycle length**
$m \ge 1$: it runs $m$ GMRES steps from the current iterate, stops, discards the basis, and
restarts from the vector it reached ([SaadSchultz1986, §3.2]; [Saad2003, §6.5.6]). The
$k$-fold iterate is the $k$-fold composition of the cycle map
$\mathbf{x} \mapsto \mathsf{gmresIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}, m)$,
$\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k)$, and a run that stops
inside its last cycle is
$\mathsf{gmresPartialCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k, t) =
\mathsf{gmresIterate}(\mathbf{A}, \mathbf{b},
\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k), t)$.

Both are definitions on top of the mathematical iterate, so every GMRES statement transfers to
a cycle: a residual-polynomial bound of degree at most $m$ bounds the cycle map by
$\|p(\mathbf{A})\|_2$, and $k$ cycles contract the residual by that factor to the $k$-th power.
The exponent $k m + t$ counts the steps of the restarted run. Its iterate can differ from
that of an unrestarted run of the same length. A partial cycle has $t \le m$, though the
definition allows any $t$. At $m = 0$ the cycle map is the identity
(`gmresCycleIterate_zero_cycle_length`), which is why the strict decrease of a cycle assumes
$0 < m$.

Nothing here proves anything about a floating-point implementation. The iterate is exact; a
rounded run reaches an iterate that differs from it, and that difference is the subject of
`NLAlib.Krylov.LinearSystems.GMRESResidualGap`.

## Main definitions

* `NLAlib.gmresCycleIterate`: $k$ cycles of length $m$.
* `NLAlib.gmresPartialCycleIterate`: $k$ cycles of length $m$ and $t$ further steps.

## Main results

* `NLAlib.norm_sub_mulVec_gmresCycleIterate_le_pow`: a per-cycle factor $\tau$ contracts the
  residual to $\tau^k$.
* `NLAlib.norm_sub_mulVec_gmresCycleIterate_le_specNorm_aeval_pow`: a residual polynomial of
  degree at most $m$ contracts the residual by $\|p(\mathbf{A})\|_2$ per cycle.
* `NLAlib.norm_sub_mulVec_gmresCycleIterate_le_sqrt_one_sub_sq_pow`: the field-of-values bound
  at the exponent $km$.
* `NLAlib.norm_sub_mulVec_gmresPartialCycleIterate_le_sqrt_one_sub_sq_pow`: the same bound at
  the exponent $km + t$, for a run that stops inside its last cycle.
* `NLAlib.norm_sub_mulVec_gmresCycleIterate_succ_lt`: for $0 < m$ and a per-step factor in
  $[0, 1)$ every nonzero residual decreases over a cycle.
* `NLAlib.norm_gmresCycleIterate_sub_le`: the solution error inherits the contraction, with the
  factor $\|A^{-1}\|_2$.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder
open Polynomial

namespace NLAlib

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Definitions -/

/-- The **restarted GMRES iterate**: $k$ cycles of length $m$ from $\mathbf{x}_0$, each cycle
running $m$ GMRES steps from the vector the previous cycle reached,
$\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, 0) = \mathbf{x}_0$ and
$\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k + 1) =
\mathsf{gmresIterate}(\mathbf{A}, \mathbf{b},
\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k), m)$. On any cycle the
Krylov basis has at most $m$ columns, which is the bounded storage restarts buy, and the
initial residual of the cycle is the residual of the previous cycle's last iterate. The cycle
length is a parameter, not a hypothesis: at $m = 0$ the iterate is $\mathbf{x}_0$ at every $k$.
[SaadSchultz1986, §3.2]; [Saad2003, §6.5.6]. -/
noncomputable def gmresCycleIterate (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m : ℕ) : ℕ → n → 𝕜
  | 0 => x₀
  | k + 1 => gmresIterate A b (gmresCycleIterate A b x₀ m k) m

/-- **A restarted GMRES run that stops inside its last cycle**: $k$ full cycles of length $m$
followed by $t$ GMRES steps from the iterate they reach,
$\mathsf{gmresPartialCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k, t) =
\mathsf{gmresIterate}(\mathbf{A}, \mathbf{b},
\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k), t)$. A run that stops
after at most $m$ further steps, $t \le m$, is the partial cycle; $t = m$ is the next full
cycle (`gmresPartialCycleIterate_cycle_length`), and $k = 0$ is ordinary GMRES
(`gmresPartialCycleIterate_zero_cycles`). -/
noncomputable def gmresPartialCycleIterate (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m k t : ℕ) :
    n → 𝕜 :=
  gmresIterate A b (gmresCycleIterate A b x₀ m k) t

/-! ### The recursion unfolds -/

/-- Before restarting, $\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,0)
=\mathbf{x}_0$. -/
@[simp]
theorem gmresCycleIterate_zero (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m : ℕ) :
    gmresCycleIterate A b x₀ m 0 = x₀ :=
  rfl

/-- Write $\mathbf{x}_k=\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k)$.
Then $\mathbf{x}_{k+1}=\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_k,m)$. -/
theorem gmresCycleIterate_succ (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m k : ℕ) :
    gmresCycleIterate A b x₀ m (k + 1) = gmresIterate A b (gmresCycleIterate A b x₀ m k) m :=
  rfl

/-- With no full cycle, $\mathsf{gmresPartialCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,0,t)
=\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,t)$. -/
@[simp]
theorem gmresPartialCycleIterate_zero_cycles (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m t : ℕ) :
    gmresPartialCycleIterate A b x₀ m 0 t = gmresIterate A b x₀ t := by
  rw [gmresPartialCycleIterate, gmresCycleIterate_zero]

/-- At a cycle boundary,
$\mathsf{gmresPartialCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k,m)
=\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k+1)$. -/
theorem gmresPartialCycleIterate_cycle_length (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m k : ℕ) :
    gmresPartialCycleIterate A b x₀ m k m = gmresCycleIterate A b x₀ m (k + 1) :=
  rfl

/-- Zero steps per cycle give
$\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,0,k)=\mathbf{x}_0$ for all $k$. -/
@[simp]
theorem gmresCycleIterate_zero_cycle_length (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (k : ℕ) :
    gmresCycleIterate A b x₀ 0 k = x₀ := by
  induction k with
  | zero => rw [gmresCycleIterate_zero]
  | succ k ih => rw [gmresCycleIterate_succ, ih, gmresIterate_zero]

/-! ### Residual contraction over cycles -/

/-- The residual norm at $\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k)$
is nonincreasing in $k$ because the start of each cycle is feasible. -/
theorem norm_sub_mulVec_gmresCycleIterate_succ_le (A : Matrix n n 𝕜) (b x₀ : n → 𝕜) (m k : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m (k + 1))‖ ≤
      ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ := by
  rw [gmresCycleIterate_succ]
  refine isMinOn_iff.mp (isMinOn_gmresIterate A b (gmresCycleIterate A b x₀ m k) m) _ ?_
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_self]
  exact Submodule.zero_mem _

/-- If $\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x},m)$ has residual norm at most
$\tau$ times that at every start $\mathbf{x}$, then the residual norm at
$\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k)$ is at most $\tau^k$
times the initial norm. A residual-polynomial or field-of-values bound gives such a factor
(`norm_sub_mulVec_gmresCycleIterate_le_specNorm_aeval_pow`,
`norm_sub_mulVec_gmresCycleIterate_le_sqrt_one_sub_sq_pow`). -/
theorem norm_sub_mulVec_gmresCycleIterate_le_pow {A : Matrix n n 𝕜} {b x₀ : n → 𝕜} {m : ℕ}
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcycle : ∀ x : n → 𝕜,
      ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x m)‖ ≤ τ * ‖WithLp.toLp 2 (b - A *ᵥ x)‖)
    (k : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ ≤
      τ ^ k * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  induction k with
  | zero => rw [gmresCycleIterate_zero, pow_zero, one_mul]
  | succ k ih =>
      rw [gmresCycleIterate_succ]
      refine (hcycle (gmresCycleIterate A b x₀ m k)).trans ?_
      rw [pow_succ]
      calc τ * ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖
          ≤ τ * (τ ^ k * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖) :=
            mul_le_mul_of_nonneg_left ih hτ
        _ = τ ^ k * τ * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by ring

/-- For $\deg p \le m$ and $p(0)=1$, the residual norm at
$\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m)$ is at most
$\|p(\mathbf{A})\|_2$ times the initial norm, because GMRES beats every such
polynomial (`norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec`) and the spectral norm bounds
the matrix-vector product. -/
theorem norm_sub_mulVec_gmresIterate_le_specNorm_aeval_mul {A : Matrix n n 𝕜}
    {b : n → 𝕜} {m : ℕ} {p : 𝕜[X]} (hp : p.degree ≤ m) (hp₀ : p.eval 0 = 1)
    (x : n → 𝕜) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x m)‖ ≤
      specNorm (aeval A p) * ‖WithLp.toLp 2 (b - A *ᵥ x)‖ :=
  (norm_sub_mulVec_gmresIterate_le_norm_aeval_mulVec A b x hp hp₀).trans
    (norm_toLp_mulVec_le _ _)

/-- **Restarted GMRES contracts at the rate of its residual polynomial**: for every $p$ with
$\deg p \le m$ and $p(0) = 1$, $k$ cycles of length $m$ satisfy
$$\|\mathbf{b} - \mathbf{A}\,\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b},
\mathbf{x}_0, m, k)\| \le \|p(\mathbf{A})\|_2^k \,
\|\mathbf{b} - \mathbf{A}\mathbf{x}_0\| \,.$$
Every instance of the residual-polynomial bound of `NLAlib.gmresIterate` therefore gives a
restarted bound by substituting its $\|p(\mathbf{A})\|_2$ estimate
(`norm_sub_mulVec_gmresCycleIterate_le_pseudoConditionNumber_mul_pow`).
[SaadSchultz1986, §3.2]; [Saad2003, §6.5.6]. -/
theorem norm_sub_mulVec_gmresCycleIterate_le_specNorm_aeval_pow {A : Matrix n n 𝕜} {b x₀ : n → 𝕜}
    {m : ℕ} {p : 𝕜[X]} (hp : p.degree ≤ m) (hp₀ : p.eval 0 = 1) (k : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ ≤
      specNorm (aeval A p) ^ k * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ :=
  norm_sub_mulVec_gmresCycleIterate_le_pow (specNorm_nonneg _)
    (norm_sub_mulVec_gmresIterate_le_specNorm_aeval_mul hp hp₀) k

/-- **The restarted bound for diagonalisable $\mathbf{A}$**: if $\mathbf{A}\mathbf{V} =
\mathbf{V}\operatorname{diag}(\mathbf{d})$ with $\mathbf{V}$ invertible and $p$ has degree at
most $m$, $p(0) = 1$ and $\lvert p(d_i)\rvert \le \eta$, then $k$ cycles of length $m$ satisfy
$$\|\mathbf{b} - \mathbf{A}\,\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m,
k)\| \le \bigl(\kappa(\mathbf{V})\,\eta\bigr)^k \,\|\mathbf{r}_0\| \,.$$
It is `norm_sub_mulVec_gmresIterate_le_pseudoConditionNumber_mul` applied cycle by cycle.
[Saad2003, §6.5.6]; [TrefethenBau1997, Theorem 35.2]; locators to verify. -/
theorem norm_sub_mulVec_gmresCycleIterate_le_pseudoConditionNumber_mul_pow {A V : Matrix n n 𝕜}
    {d : n → 𝕜} (hV : IsUnit V) (hAV : A * V = V * Matrix.diagonal d) (b x₀ : n → 𝕜)
    {m : ℕ} {p : 𝕜[X]} (hp : p.degree ≤ m) (hp₀ : p.eval 0 = 1) {η : ℝ}
    (hη : ∀ i, ‖p.eval (d i)‖ ≤ η) (hη0 : 0 ≤ η) (k : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ ≤
      (pseudoConditionNumber V * η) ^ k * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ :=
  norm_sub_mulVec_gmresCycleIterate_le_pow
    (mul_nonneg (pseudoConditionNumber_nonneg V) hη0)
    (fun x => norm_sub_mulVec_gmresIterate_le_pseudoConditionNumber_mul hV hAV b x hp hp₀ hη) k

/-- **The restarted field-of-values bound**: if the Hermitian part of $\mathbf{A}$ has spectrum
in $[a, \infty)$, $0 < a$, and $\|\mathbf{A}\|_2 \le a'$, then $k$ cycles of length $m$ satisfy
$$\|\mathbf{b} - \mathbf{A}\,\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m,
k)\| \le \Bigl(1 - \frac{a^2}{a'^2}\Bigr)^{km/2}\,\|\mathbf{r}_0\| \,.$$
The per-cycle factor is the field-of-values bound of `NLAlib.gmresIterate` at $q = m$
(`norm_sub_mulVec_gmresIterate_le_sqrt_one_sub_sq_pow`), raised to the $k$-th power, and
$m k$ steps of contraction is what a restart repeats at bounded storage.
[EisenstatElmanSchultz1983, Theorem 3.3]; [Saad2003, §6.5.6]; locators to verify. -/
theorem norm_sub_mulVec_gmresCycleIterate_le_sqrt_one_sub_sq_pow {A : Matrix n n 𝕜} {a a' : ℝ}
    (ha : 0 < a) (hs : spectrum ℝ (hermitianPart A) ⊆ Set.Ici a) (hA : specNorm A ≤ a')
    (b x₀ : n → 𝕜) (m k : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ ≤
      Real.sqrt (1 - (a / a') ^ 2) ^ (m * k) * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  have hcycle := norm_sub_mulVec_gmresCycleIterate_le_pow (x₀ := x₀) (m := m)
    (pow_nonneg (Real.sqrt_nonneg _) m)
    (fun x => norm_sub_mulVec_gmresIterate_le_sqrt_one_sub_sq_pow ha hs hA b x m) k
  rwa [← pow_mul] at hcycle

/-- Suppose $\mathsf{gmresIterate}(\mathbf{A},\mathbf{b},\mathbf{x},m)$ multiplies the residual
norm by at most $\rho^m$ for all starts, with $0 \le \rho < 1$ and $m>0$. Then the residual
norm at $\mathsf{gmresCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k)$ decreases
strictly with the next cycle whenever it is nonzero. -/
theorem norm_sub_mulVec_gmresCycleIterate_succ_lt {A : Matrix n n 𝕜} {b x₀ : n → 𝕜} {m : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m)
    (hcycle : ∀ x : n → 𝕜,
      ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x m)‖ ≤ ρ ^ m * ‖WithLp.toLp 2 (b - A *ᵥ x)‖)
    {k : ℕ} (hk : b - A *ᵥ gmresCycleIterate A b x₀ m k ≠ 0) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m (k + 1))‖ <
      ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ := by
  have hρm : ρ ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (Nat.pos_iff_ne_zero.mp hm)
  have hne : WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k) ≠ 0 := fun h0 =>
    hk (WithLp.toLp_injective 2 (by simpa using h0))
  have hpos : 0 < ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖ := norm_pos_iff.mpr hne
  rw [gmresCycleIterate_succ]
  have h := hcycle (gmresCycleIterate A b x₀ m k)
  nlinarith [hpos]

/-! ### A partial last cycle -/

/-- The residual norm at
$\mathsf{gmresPartialCycleIterate}(\mathbf{A},\mathbf{b},\mathbf{x}_0,m,k,t)$ is nonincreasing
in $t$, including when the final cycle stops before $m$ steps. -/
theorem norm_sub_mulVec_gmresPartialCycleIterate_succ_le (A : Matrix n n 𝕜) (b x₀ : n → 𝕜)
    (m k t : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresPartialCycleIterate A b x₀ m k (t + 1))‖ ≤
      ‖WithLp.toLp 2 (b - A *ᵥ gmresPartialCycleIterate A b x₀ m k t)‖ :=
  norm_sub_mulVec_gmresIterate_succ_le A b (gmresCycleIterate A b x₀ m k) t

/-- **The restarted field-of-values bound at a partial cycle**: if the Hermitian part of
$\mathbf{A}$ has spectrum in $[a, \infty)$, $0 < a$, and $\|\mathbf{A}\|_2 \le a'$, then $k$
cycles of length $m$ followed by $t$ further steps satisfy
$$\|\mathbf{b} - \mathbf{A}\,\mathsf{gmresPartialCycleIterate}(\mathbf{A}, \mathbf{b},
\mathbf{x}_0, m, k, t)\| \le \Bigl(1 - \frac{a^2}{a'^2}\Bigr)^{(km + t)/2}\,\|\mathbf{r}_0\|
\,.$$
The exponent is the total number of GMRES steps: the cycles contribute $km$ and the partial
cycle $t \le m$. [Saad2003, §6.5.6]. -/
theorem norm_sub_mulVec_gmresPartialCycleIterate_le_sqrt_one_sub_sq_pow {A : Matrix n n 𝕜}
    {a a' : ℝ} (ha : 0 < a) (hs : spectrum ℝ (hermitianPart A) ⊆ Set.Ici a)
    (hA : specNorm A ≤ a') (b x₀ : n → 𝕜) (m k t : ℕ) :
    ‖WithLp.toLp 2 (b - A *ᵥ gmresPartialCycleIterate A b x₀ m k t)‖ ≤
      Real.sqrt (1 - (a / a') ^ 2) ^ (m * k + t) * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by
  have hlast := norm_sub_mulVec_gmresIterate_le_sqrt_one_sub_sq_pow ha hs hA b
    (gmresCycleIterate A b x₀ m k) t
  have hcyc := norm_sub_mulVec_gmresCycleIterate_le_sqrt_one_sub_sq_pow ha hs hA b x₀ m k
  rw [gmresPartialCycleIterate, pow_add]
  refine hlast.trans ?_
  calc Real.sqrt (1 - (a / a') ^ 2) ^ t *
        ‖WithLp.toLp 2 (b - A *ᵥ gmresCycleIterate A b x₀ m k)‖
      ≤ Real.sqrt (1 - (a / a') ^ 2) ^ t *
          (Real.sqrt (1 - (a / a') ^ 2) ^ (m * k) * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖) :=
        mul_le_mul_of_nonneg_left hcyc (pow_nonneg (Real.sqrt_nonneg _) t)
    _ = Real.sqrt (1 - (a / a') ^ 2) ^ (m * k) *
          Real.sqrt (1 - (a / a') ^ 2) ^ t * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖ := by ring

/-! ### The solution error -/

/-- **The restarted solution error inherits the cycle contraction**: for invertible
$\mathbf{A}$ with $\mathbf{A}\mathbf{x}_\star = \mathbf{b}$, a per-cycle factor $\tau$ gives
$$\|\mathsf{gmresCycleIterate}(\mathbf{A}, \mathbf{b}, \mathbf{x}_0, m, k) - \mathbf{x}_\star\|
\le \|\mathbf{A}^{-1}\|_2 \, \tau^k \,\|\mathbf{r}_0\| \,.$$
The error is $\mathbf{A}^{-1}$ times the residual, so a residual certificate transfers to the
returned vector at the price of the inverse norm. [Greenbaum1997, §3]; locators to verify. -/
theorem norm_gmresCycleIterate_sub_le {A : Matrix n n 𝕜} (hA : IsUnit A) {b xs : n → 𝕜}
    (hxs : A *ᵥ xs = b) {x₀ : n → 𝕜} {m : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hcycle : ∀ x : n → 𝕜,
      ‖WithLp.toLp 2 (b - A *ᵥ gmresIterate A b x m)‖ ≤ τ * ‖WithLp.toLp 2 (b - A *ᵥ x)‖)
    (k : ℕ) :
    ‖WithLp.toLp 2 (gmresCycleIterate A b x₀ m k - xs)‖ ≤
      specNorm A⁻¹ * (τ ^ k * ‖WithLp.toLp 2 (b - A *ᵥ x₀)‖) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinv : A⁻¹ *ᵥ b = xs := by
    rw [← hxs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have heq : xs - gmresCycleIterate A b x₀ m k =
      A⁻¹ *ᵥ (b - A *ᵥ gmresCycleIterate A b x₀ m k) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec,
      hinv]
  have hnorm : ‖WithLp.toLp 2 (gmresCycleIterate A b x₀ m k - xs)‖ =
      ‖WithLp.toLp 2 (xs - gmresCycleIterate A b x₀ m k)‖ := by
    simp only [WithLp.toLp_sub, norm_sub_rev]
  rw [hnorm, heq]
  exact (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_sub_mulVec_gmresCycleIterate_le_pow hτ hcycle k) (specNorm_nonneg _))

end NLAlib
