# Work and span at the small-eigenvalue iteration cap

For a size vector `d`, the matrix order is $d_0+1$, the parameter count is $d_1$ and the
iteration cap is $T=d_2$. The parameter $n_{\max}$ enters the cap separately.
`SmallEigSizes` requires $d_0+1\le n_{\max}$ for admitted inputs. The cost argument only
needs $d_2$ to equal the prescribed cap.

## Which operations count

Under the unit costs `smallEigResources`, `smallEigProgram_work_le` in `Certification.lean`
bounds both work and span whenever `exec` returns `some st`. The proof applies `Ops.exec_static`
and the static instruction bound for the whole program, including its frame,

$$\mathsf{smallEigWork}(d)=517367\,(d_0+1)^4(T+1)^2.$$

The coefficient 80557 in `smallEig_work_le` in `Theorems.lean` bounds the instrumented body
alone. The closed program includes frame bookkeeping and bounds the entry dimensions again.
In particular, the monomial estimate for the expression $d_0+1$ entering the body is
$2(d_0+1)$, whereas the standalone body proof can use $d_0+1$ directly. Preparing the input
parameter words lies outside the count. Neither estimate implies that a run succeeds.
The whole-program bound is uniform in $d_1$ because its exponent in the monomial is zero.

## Substituting the cap

Fix two tail records with $b_1,b_2>0$. For $n_{\max}\ge1$, $0<\delta\le\Sigma$ and
$0<\varphi\le1$, put $Y=4n_{\max}\Sigma/(\delta\varphi)$ and $L=\log_2 Y$.
Then $Y\ge4$. The theorem `smallEigCap_le_logb` in `Precision.lean` supplies a uniform
$c\ge0$ such that $T\le c(L+1)$. The related `smallEigCap_le_log` in `Theorems.lean` quantifies
over an exponent and uses $n_{\max}+1$ inside the logarithm.

For any $L\ge0$ satisfying the cap estimate, $T+1\le c(L+1)+1\le(c+1)(L+1)$.
Squaring this inequality gives `smallEigWork_le_logb`. The coefficient
`smallEigWorkLogb` is the function $c\mapsto517367(c+1)^2$.

The run-level theorem `smallEigProgram_work_le_of_cap_logb` takes the logarithmic estimate
as a hypothesis. Instantiating it with the uniform constant gives
`exists_smallEigProgram_work_le_logb`. Both work and span of every successful counted run
at this cap are bounded by $517367(c+1)^2(d_0+1)^4(L+1)^2$.
