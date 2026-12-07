# A backward-stable complex Schur algorithm by spectral subdivision

**Theorem (supplied radius).** Fix $\mathbf A\in\mathbb C^{n\times n}$, $n\ge1$, a radius
$R>0$ with $\|\mathbf A\|_2\le R$, and rational accuracy and failure targets
$0<\delta,p<1/2$. Set $\alpha=2^{\lceil\log_2 R\rceil}$ and $\varepsilon=\delta/2$.
Run conservative spectral subdivision on $\mathbf A/\alpha$ at tolerance $\varepsilon$
and multiply its triangular factor by $\alpha$. Under the arithmetic, kernel and sampling
assumptions below, with probability at least $1-p$ the driver returns a basis $\mathbf Q$
and an upper triangular $\mathbf T$ satisfying
$$
\|\mathbf A-\mathbf Q\mathbf T\mathbf Q^*\|_2\le\delta R,
\qquad \|\mathbf Q^*\mathbf Q-\mathbf I\|_2\le\delta .
$$
The binary shifts are exact in the unbounded-exponent model. Since $R\le\alpha<2R$,
the normalized residual bound $\varepsilon$ gives the stated bound in original units,
including the rounding of the normalized input.
[Supplied-radius theorem and driver](../../NLAlib/Eigensolvers/SpectralSubdivision/Relative.lean)

**Corollary (automatic scaling).** For any $\mathbf A$ of the same order and the same
targets $\delta,p$, the automatic driver returns factors satisfying the same Gram bound and
$$
\|\mathbf A-\mathbf Q\mathbf T\mathbf Q^*\|_2\le\delta\|\mathbf A\|_2
$$
with probability at least $1-p$. It computes a rounded Frobenius norm $x$ of the stored
input. At zero it returns $(\mathbf I,\mathbf 0)$. Otherwise the computed radius is
$\alpha=2^{\lfloor\log_2 x\rfloor+2}$ and the normalized solver tolerance is
$\varepsilon=\delta/[64(\lfloor\sqrt n\rfloor+1)]$. This choice covers the initial
loading error and the error of the factors.
[Automatic-scaling corollary](../../NLAlib/Eigensolvers/SpectralSubdivision/Relative.lean) ·
[Scale and input-rounding bounds](../../NLAlib/Eigensolvers/FrobeniusScaling.lean)

**Schedule and cost.** For either choice of $\varepsilon$, put
$b=\lceil\log_2(64n/(\varepsilon p))\rceil$ and $s=2^b$. The unit-radius solver uses a
perturbation of amplitude $s^{-4}$ and a grid of spacing $8s^{-102}$ with two independent
uniform offsets. It takes at most $204b$ alternating cuts with $110b$ inverse-Newton steps
per cut. With automatic scaling, $b\le2\lceil\log_2(64n/(\delta p))\rceil$.
Both drivers take $O(n^3\log^2(n/(\delta p)))$ work at cubic kernel prices.
Only automatic scaling runs the Frobenius pass, which takes at most $120n^2$ instructions.
The entrywise binary shifts and output decoding are outside the inner Ops certificate.
[Scheduled work bound](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduleWork.lean) ·
[Norm-stage count](../../NLAlib/Eigensolvers/Schur/NormEstimate.lean)

## Arithmetic and algorithm

Use relative-error scalar arithmetic at unit roundoff $u$, with exact copying, negation,
comparisons, indices and representable binary literals, including $1/2$ and the rank candidates
$0,\ldots,n$. Allow initial componentwise rounding of $\mathbf A$. Fresh samples are
independent standard real Gaussians or unit uniforms, rounded measurably into a countable
binary format when stored. The proof uses the
zero-underflow-floor model. Let $M_n\ge1$ bound the polynomial dimension factors in dense
multiplication, full backward-stable QR and the checked right triangular solve for dimensions
up to $n$. A sufficient choice is
$$
u\le s^{-2500}/M_n,\qquad \Omega\ge s^{360},
$$
where $\Omega$ is the numerical range in the kernel contracts. Data movement, sampling,
comparisons and allocation obey the Ops contracts on the declared buffers. These constants are
conservative. The QR contract supplies a nearby exactly unitary basis and a small factorization
residual. The solve contract guarantees a successful return with a small residual when the
triangular matrix satisfies its conditioning and range tests.
[Scalar model](../../NLAlib/Ops/Catalog/Scalar.lean) ·
[Matrix kernels](../../NLAlib/Matrix/FinitePrecision/Machine.lean) ·
[Triangular solve](../../NLAlib/Matrix/FinitePrecision/TriangularSolve.lean)

For each active block $\mathbf D$, shift the real part by the cut center. For a horizontal cut
first multiply by $-i$. Compute the negative-half-plane projector by iterating
$\mathbf Y\leftarrow(\mathbf Y+\mathbf Y^{-1})/2$ and forming $(\mathbf I-\mathbf Y)/2$.
Each inverse uses a full QR, a right triangular solve against the identity and multiplication
by the adjoint of the QR basis. Recover the rank from the rounded real trace. For an interior
rank $r$, multiply the stored projector by an $m\times r$ Gaussian sketch and take its full QR
basis. An empty half uses the identity basis. At the end of the level, apply the assembled
block-diagonal basis to both sides of the full matrix and to the accumulated basis. Set the
strictly lower blocks of the refined partition to zero. Stop once all blocks are singletons.
[Cut implementation](../../NLAlib/Eigensolvers/SpectralSubdivision/Split.lean)

## Proof of the normalized solver at tolerance $\varepsilon$

In this proof $\mathbf A$ denotes the matrix passed to the unit-radius solver.

**The perturbed root.** Write $\gamma=s^{-4}$. Couple the stored Gaussian samples to an ideal
standard complex Gaussian matrix $\mathbf G$, with each pair of real draws divided by
$\sqrt2$. Apply the library's two Ginibre tail bounds to
$\mathbf A+(\gamma/\sqrt n)\mathbf G$ with gap threshold $s^{-100}$ and inverse condition
threshold $s^{-30}$. Each logarithmic factor in the bounds is at most $2s^4$. The gap tail
is at most $2048e\,n^{11/3}(s^{-96})^{2/3}(2s^4)^2$, and the condition tail is at most
$128e\,n^3 s^{-60}(2s^4)^2$. Each is below $s^{-40}$ since $s\ge512$ and $n\le s$.
The Gaussian norm bound gives $\|\mathbf G\|_2\le s$ except with probability $p/8$ by taking
$t=s/4$. Indeed $2\exp(-s^2/32)\le 2/s\le p/8$. [Ginibre tails](../../NLAlib/RandomMatrix/Shattering/GinibreClass.lean) ·
[Gaussian norm bound](../../NLAlib/RandomMatrix/Gaussian/Complex.lean)

Rounding the draws changes $\mathbf G$ in spectral norm by at most
$2u\sqrt n\,\|\mathbf G\|_2$. The arithmetic in the perturbation contributes at most
$20nu$ times the sum of the stored input norm and scaled, rounded Gaussian norm.
Initial componentwise input rounding contributes at most $2nu$ in spectral norm. Together these errors are below
$s^{-100}/(16n s^{30})$. The perturbation theorem for a separated eigenbasis therefore gives
the **stored** root $\mathbf A_0$ an eigenvalue gap at least $g=s^{-101}$ and an eigenbasis
of condition at most $K=s^{31}$. Also $\|\mathbf A_0-\mathbf A\|_2\le\varepsilon/4$.
No condition or gap hypothesis is imposed on $\mathbf A$.
[Native root and grid at the selected thresholds](../../NLAlib/Eigensolvers/SpectralSubdivision/RootTail.lean) ·
[Stored Gaussian perturbation](../../NLAlib/Eigensolvers/SpectralSubdivision/Regularization.lean) ·
[Eigenbasis perturbation](../../NLAlib/Matrix/Perturbation/EigenvalueBackward.lean)

**One grid for the tree.** Put $h=8s^{-102}$ and $a=s^{-105}$. Conditional on the stored
root, the probability that any of its eigenvalues is within $2a$ of any ideal vertical or
horizontal grid line is at most $8na/h=ns^{-3}$. Each axis starts with radius four and undergoes at most
$102b$ halvings. Every ideal cut center is an integer multiple of $h$ plus the scaled
uniform offset. Even if multiplication by $1/2$ rounds, the stored radius differs
from the ideal radius by at most $8u$. The scaled initial offset incurs at most $3hu$
error. Each subsequent center update adds at most $16u$ to the discrepancy, including
the inherited radius error. To bound its operands, observe that every ideal child
interval is inside the radius-four root interval. Its center has magnitude at most
five. The previous center and radius errors together are below two, hence the
unrounded addition or subtraction has magnitude below eight. Over the full schedule
the center discrepancy is at most $3hu+16(204b)u<a/4$.
The original square contains the entire root spectrum. Centers used for cuts are on grid
lines. Centers assigned after the last cut on an axis lie halfway between adjacent lines.
[Dyadic cell updates and accumulated center error](../../NLAlib/Eigensolvers/SpectralSubdivision/GridGeometry.lean) ·
[Simultaneous grid estimate](../../NLAlib/Eigensolvers/SpectralSubdivision/Grid.lean)

**A separated cut.** Use $w=s^{-150}$ for the allowed subspace error and
$\theta=s^{-160}$ for the projector error. Suppose the current full iterate has norm at
most two, and an active block has an eigenbasis of condition at most $2K$ and spectrum at
distance at least $a$ from its stored cut. Its shifted eigenvalues have modulus at most ten.
Forming the shift adds at most $10u$ in spectral norm, since rounding occurs on the real
diagonal only. For $c=110b$ the exact Newton truncation error is at most $\theta/4$ because
$$
(10+1)^2\log(1+8K/\theta)\le 2a\,2^c.
$$
In the stored iteration take $H=2K/a$, $J=2\cdot4^cH$, and $S=s^{358}$. Then
$J\le4s^{356}$. With $q=M_nu$, $qS^2\le1/8$ and $16S\le\Omega$.
The local update error is at most $e=36nuS+25qS^3\le s^{-1425}$; hence
$J+2e\le S$ and $2Je\le1/2$. All triangular solves succeed. The additional projector error is
at most
$$
\tfrac12\left[c2^c\max(1,2J^2)e+
        2^c\max(1,2H^2)10u\right]+4nu(1+S)<3\theta/4 .
$$
This argument includes the final rounded subtraction and multiplication.
[Newton convergence](../../NLAlib/Eigensolvers/SpectralSubdivision/Newton.lean) ·
[Numerical Newton bounds](../../NLAlib/Eigensolvers/SpectralSubdivision/NewtonKernels.lean) ·
[Stored projector on the native tree](../../NLAlib/Eigensolvers/SpectralSubdivision/Projector.lean)

The exact oblique projector has norm at most $2K$. Trace approximation and summation
contribute at most $n\theta+2n^2u(2K+\theta)<1/8$ to the error in its rank. Subtracting
a candidate integer incurs less than $1/8$. The stored one-third threshold thus accepts
exactly the number of eigenvalues in the negative half-plane.
[Packed rank comparison](../../NLAlib/Eigensolvers/SpectralSubdivision/Rank.lean)

For an interior rank use failure allowance $p_s=s^{-6}$ per visit. The range theorem uses
$x=\sqrt{p_s/(2er)}\ge s^{-4}$ and a raw Gaussian sketch norm bound
$H_G=2(\sqrt m+\sqrt r+\sqrt{2\log(4/p_s)})\le s$.
To check its roundoff budget, put $A_P=2K+1$, $v=2nuH_G$,
$z=A_P(H_G+v)$, $f=qz$ and $j=q(z+f)$. The product and full QR give an orthogonal
projector distance at most
$$
\big[\theta H_G+A_Pv+f+j+q(z+f+j)\big]/x < w .
$$
Both kernel inputs fit in range since $z+f<\Omega$. On the same event there is an exact
unitary within $q$ of the stored QR basis whose leading columns meet this angle bound.
In that exact basis the lower-left coupling of the parent has norm at most
$2w\|\mathbf D\|_2\le4w$. In the rank-zero and full-rank cases these conclusions hold with
the identity basis and zero coupling. The native cut theorem identifies the returned basis,
rank, status, and tape position in both cases.
[Complete native cut at conservative precision](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduledCut.lean) ·
[Newton and sketch budgets](../../NLAlib/Eigensolvers/SpectralSubdivision/CutPrecision.lean) ·
[Fresh sketch and common QR witness](../../NLAlib/Eigensolvers/SpectralSubdivision/Range.lean)

**Induction over the levels.** Initially the accumulated basis is the identity, the full
matrix is $\mathbf A_0$, and its eigenvalues lie in the root square. Maintain the following
two facts for every active block. Its eigenvalues have distinct labels in the root spectrum,
and those labels lie in its assigned ideal cell. A singleton keeps the cell in which it first became a singleton. Subsequent scans skip its cut. At the start of level $j$, write
$\Delta_j$ for the full backward error relative to $\mathbf A_0$ and an exact unitary
similarity. We show $\Delta_j\le34jnw$. Since $j\le204b\le s^2$, this is below both
$g/(16nK)$ and $a/(16K)$. The block-spectrum theorem supplies a diagonalizer of condition
at most $2K$, with eigenvalues within $K\Delta_j$ of their root labels. These disjoint
root neighborhoods make the labels unique. The global grid event and the center error
therefore give the cut margin $a$ needed above. The iterate norm is at most
$\|\mathbf A_0\|_2+\Delta_j<2$. [Block conditioning and labels](../../NLAlib/Eigensolvers/SpectralSubdivision/BlockSpectrum.lean)

Assemble the exact unitary witnesses for all visited blocks. Their block direct sum differs
from the stored basis by at most $q$. Before truncation the two rounded matrix products
are within $(12q+3q)\|\mathbf S\|_2\le30w$ of the exact full similarity. In the ideal
transformed matrix the discarded entries between distinct parents are already zero. Within
each parent the only discarded entries form the lower-left coupling bounded by $4w$.
These couplings have disjoint row and column blocks. Their combined norm is at most $4w$.
Retaining a subset of entries is contractive in Frobenius norm, so the backward error
added by the whole level is at most $30\sqrt n\,w+4w\le34nw$. The third product adds a
relative accumulator error of at most $3q$. This proves the backward-error induction and
keeps the stored matrix exactly triangular in the new block partition.
[Probability bound for the executed level](../../NLAlib/Eigensolvers/SpectralSubdivision/LevelTail.lean) ·
[Error of the stored level and each child compression](../../NLAlib/Eigensolvers/SpectralSubdivision/NumericalLevel.lean) ·
[Packed block assembly and truncation bound](../../NLAlib/Eigensolvers/SpectralSubdivision/Assembly.lean) ·
[Product and child-compression errors](../../NLAlib/Eigensolvers/SpectralSubdivision/Accuracy.lean) ·
[Stored truncation and completion flag](../../NLAlib/Eigensolvers/SpectralSubdivision/Truncation.lean)

It remains to identify **which side** each new block belongs to. Its diagonal entries and
all its internal couplings survive the current truncation, so the new block is within $30w$
of its exact compression. Use the right eigenvectors of the leading child and the left
eigenvectors of the trailing child. In either case the residual in the parent is at most
$30w+4w$. The restricted-resolvent estimate with radius $a$ applies because
$$
(2K/a)34w+(1+2K)w<1 .
$$
Each child eigenvalue is within $a$ of a parent eigenvalue on the selected side for that
child. This holds after translation or rotation of the cut, which preserve distances.
Match the new and old eigenvalues independently to the root. The two resulting root labels
are within $K\Delta_{j+1}+a+K\Delta_j<g$ of each other, so they coincide. The root label
inherits its parent's cell and lies on the correct side of the ideal cut because its
distance from the ideal line exceeds $2a$. This proves the ownership induction, including
an empty half. A block that is already scalar stays scalar.
[Scheduled parent margin and split rank](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduledParent.lean) ·
[Native storage of the children](../../NLAlib/Eigensolvers/SpectralSubdivision/Children.lean) ·
[Physical child frames and scheduled label transfer](../../NLAlib/Eigensolvers/SpectralSubdivision/ChildFrames.lean) ·
[Localization of both child spectra](../../NLAlib/Eigensolvers/SpectralSubdivision/Newton.lean)

**Termination and probability.** After $204b$ alternating cuts, every branch still being
subdivided has cell widths $h,h$ and diameter $\sqrt2 h<g$. Its distinct root labels force
its order to be at most one. Thus the completion test succeeds and entries below the
diagonal are exactly zero. The accumulated basis error relative to an exact unitary is
at most $(1+3q)^{204b}-1\le6(204b)q\le\varepsilon/8$. The final backward error is at most
$34(204b)nw\le\varepsilon/4$. Together with the initial perturbation these bounds give both
claimed spectral-norm inequalities by the tracked-similarity estimate.
[Worst-case accumulated budgets](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduleAccuracy.lean) ·
[Terminal cells](../../NLAlib/Eigensolvers/SpectralSubdivision/BlockSpectrum.lean) ·
[Stored Schur residual and orthogonality](../../NLAlib/Eigensolvers/SpectralSubdivision/Accuracy.lean)

The root and grid exceptions have probability at most $p/8+2s^{-40}+ns^{-3}$.
There are at most $204bn$ block visits. Given the past at any reached visit, the unused
Gaussian tape entries are independent of its stored state. To see this at a variable tape
position, partition the visit by the stored state and the number of words already consumed.
Each such event is determined before the fresh draw. The conditional probability of
a first sketch failure there is at most $p_s$. Summing gives a further $204bn s^{-6}$,
and the total is below $p$. Within a level, the root labels of each nonscalar parent fix its split rank and hence its sketch length. The native largest-first scan spends at most $n s^{-6}$ conditional on its incoming state. The deterministic caps bound every traversal. At a level the
block orders sum to $n$, so their cubic kernel charges sum to $O(n^3)$ per Newton step.
The three full products and the library's block selection and copying obey the same
level budget. Summing over the two caps gives $O(n^3b^2)$.
[Largest-first scan and size cap](../../NLAlib/Eigensolvers/SpectralSubdivision/Traversal.lean) ·
[Conditioning on the memory returned by an Ops prefix](../../NLAlib/Eigensolvers/SpectralSubdivision/ReachedLevel.lean) ·
[Initialization, dispatch and early termination](../../NLAlib/Eigensolvers/SpectralSubdivision/Initialization.lean) ·
[Program work bound](../../NLAlib/Eigensolvers/SpectralSubdivision/ScheduleWork.lean)
