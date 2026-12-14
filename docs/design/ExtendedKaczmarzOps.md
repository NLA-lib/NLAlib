# An ordered extended Kaczmarz step in Ops

[ExtendedKaczmarzOps.lean](../../NLAlib/Regression/ExtendedKaczmarzOps.lean)
implements one [extended Kaczmarz update](ExtendedKaczmarz.md) after the indices
have been selected. Its two routines use the existing exact scalar and level-one
BLAS contracts over an `RCLike` word type.

## Interface

For $A$ of shape $m\times n$, $i\in\mathrm{Fin}(m)$ and $j\in\mathrm{Fin}(n)$,
supply dimensions $[m,n,i]$ and these operands, in order.

| Operand | Mode | Length | Contents |
| --- | --- | --- | --- |
| `a` | read | $n$ | conjugate of row $i$ of $A$ |
| `c` | read | $m$ | column $j$ of $A$ |
| `b` | read | $1$ | $b_i$ |
| `x` | update | $n$ | candidate solution |
| `z` | update | $m$ | correction |
| `d`, `o`, `t`, `s` | write, unreported | one each | caller-provided scratch |

The ordinary routine separation rules apply. The precondition $i<m$ makes the
indexed read of `z` valid. The caller has already packed column $j$, so the tree
does not need its index. There are no draws. Only the updated state vectors are
reported.

## Why save one scalar before the correction?

The tree first sets $d=b_i-z_i$ and $o=0$. It then calls `projectRoutine` twice.
Each call computes two Hermitian dot products, subtracts the first from its target,
divides by the second, and applies an in-place vector update. The calls perform

$$
z\gets z+\frac{o-c^{\mathsf H}z}{c^{\mathsf H}c}c,
\qquad x\gets x+\frac{d-a^{\mathsf H}x}{a^{\mathsf H}a}a.
$$

Although $z$ is overwritten first, $d$ holds the incoming correction required by
`extendedKaczmarzStep`. For instance, if $A=[1]$, $b=z=[1]$ and $x=[0]$, the
first step returns $z'=[0]$ and $x'=[0]$. Reading the updated correction would
give $x'=[1]$. Conjugating the supplied row ensures $a^{\mathsf H}x=(Ax)_i$ even
for complex words.

## Proof and scope

`projectRoutine_meets` proves the per-direction update under `Ops.IsScalar`
for `Ops.RCLikeBlas.machine` and `Ops.RCLikeBlas.IsExact`.
`stepRoutine_meets` composes those judgments and verifies both reported blocks
using the saved datum. The existing `Ops.RCLikeBlas.interp_contracts` witnesses
the operation laws.

`post_stepSpec_iff` identifies the reported lists for the packed inputs with
the components of `extendedKaczmarzStep`. For a zero row, the first component is
unchanged for any $d$. A zero column leaves the second component unchanged.
The exact scalar machine uses field division, including $a/0=0$. A machine that
traps division by zero would need a guarded implementation.

The result is a routine judgment for one supplied pair. Sampling, packing directions
from a stored matrix, a loop over pairs, floating-point errors, and a resource
certificate for a complete solver are outside this judgment.
