# Residual control for low-rank Lyapunov factors

A solver storing $X=ZZ^*$ needs to know how compression changes the residual
$AX+XA^*+Q$. The existing Lyapunov residual API takes the approximation as its
second argument. The new wrapper forms it from a rectangular factor. The
spectral norm and thin SVD results already supply the required product estimates
and orthogonality. No algorithm or stability hypothesis on $A$ is needed.

For $Z=Z_r+E$, the general defect includes both mixed terms and $EE^*$.
The general stopping test assumes $\|Z_r\|_2\le\|Z\|_2$ and $\|E\|_2\le\tau$.
A relative version uses a tolerance proportional to the original factor norm.

For a split thin SVD, the two blocks of right singular vectors have orthogonal
ranges. This gives $Z_r E^*=0$ and removes both mixed terms. The residual increases
by at most $2\|A\|_2\tau^2$ if every discarded singular value is at most $\tau$.
The result permits empty blocks and does not require sorting. The caller supplies
the decomposition. Constructing a rounded SVD and bounding its backward error
remain separate tasks.
