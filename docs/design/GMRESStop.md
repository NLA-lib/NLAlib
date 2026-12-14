# Computing the GMRES residual bound with rounded scalars

[GMRESStop.lean](../../NLAlib/Krylov/LinearSystems/GMRESStop.lean) supplies the scalar
enclosure required by the measured residual theorem in
[ResidualTest.lean](../../NLAlib/Matrix/FinitePrecision/ResidualTest.lean).
The certificate applies to any candidate iterate $x$. It does not depend on how the
Krylov method produced it.

## Inputs

The four data words decode to a measured residual norm $\nu_r$, a measured iterate
norm $\nu_x$, an absolute subtraction allowance $\eta$ and a nonnegative matrix-vector
allowance $\delta$. The allowances must already bound the defects

$$
\|b-y-r\|_2 \le \eta, \qquad \|Ax-y\|_2 \le \delta \|x\|_2.
$$

Choose rational bounds $0\le u,\rho<1$. The scalar machine satisfies `Ops.StdModel`
at $u$. Each norm reading must satisfy `Ops.IsNrm2Err` with nonnegative budgets
$e_d,e_s$ such that $e_s\sqrt{1+e_d}+\sqrt{e_d}\le\rho$. Different budgets for the
two readings can share an upper bound $\rho$. The two norm contracts then give

$$
\|b-Ax\|_2 \le \frac{\nu_r}{1-\rho}+\eta+\delta\frac{\nu_x}{1-\rho}.
$$

## Evaluation order

Form $c = 1/((1-u)^4(1-\rho))$ in exact rational arithmetic. The conversion of this
single literal to a word can round in either direction. Each other line below uses
one rounded scalar operation.

```text
scale = lit(c)
left  = add(νr, η)
right = mul(δ, νx)
sum   = add(left, right)
upper = mul(scale, sum)
```

For a nonnegative exact result $a$ the decoded word is at least $(1-u)a$.
Write $s=1-u>0$. The first two arithmetic operations give
$\mathrm{left}+\mathrm{right}\ge s(\nu_r+\eta+\delta\nu_x)$ in decoded values.
The sum supplies another factor $s$, the converted literal contributes at least
$sc$, and the last multiplication contributes a fourth factor $s$. Consequently

$$
\mathrm{upper}\ \ge\ s^4 c (\nu_r+\eta+\delta\nu_x)
= \frac{\nu_r+\eta+\delta\nu_x}{1-\rho}.
$$

This is conservative by $\eta\rho/(1-\rho)$ before any upward rounding.
Computing $c$ by rounded intermediate steps would require additional error analysis.

## Comparison and scope

`Ops.StdModel.le_dec_gmresStopUpper` proves the enclosure.
`norm_sub_mulVec_le_of_gmresStopUpper_le` derives both readings' nonnegativity
from their norm contracts, supplies the enclosure, and concludes
$\|b-Ax\|_2\le\tau$ whenever the decoded upper word is at most the decoded tolerance
$\tau$. This conclusion permits equality. With exact arithmetic and $u=\rho=0$,
the expression reduces to $\nu_r+\eta+\delta\nu_x$.

The result assumes a valid decoded comparison and scalar arithmetic without overflow
or underflow. It does not certify a GMRES program, the generation of allowance words,
a particular floating-point format or the reliability of a comparison instruction.

## Reuse outside GMRES

[ResidualTest](../../NLAlib/Matrix/FinitePrecision/ResidualTest.lean) owns the
bounds for decoded products, residual audits and returned norm words because
they apply to every candidate iterate. The scalar estimates are upstream
candidates in [SqrtPerturbation](../../NLAlib/ForMathlib/Analysis/Real/SqrtPerturbation.lean).
They use the real square root directly. A search found positive-margin estimates
in the existing square-root file, while the starting residual can vanish here.
The names of the draft lemmas are recorded in the
[rename map](../renames/2026-12-gmres.json). The GMRES-specific reconstruction
and stopping arguments remain in the Krylov layer.
