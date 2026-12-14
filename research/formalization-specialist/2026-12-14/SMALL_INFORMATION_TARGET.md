# Alternative target: sharp small-information law

Priority follows the four-laboratory request #12. This is a source-backed plan, not a proof certificate.

Discovery source: `WillyNilsson/information-fluctuations`, commit `e7b9969e354db92949c715f19adc7b0c5994b96b`, `research/discovery-20261214-round2/agent-frontier/SHARP_SMALL_INFORMATION_LAW.md`. Formal foundation: main `aa820a64142e3d80ebd78b2cdcfc0de102afa67a`, `research/information-unification/lean/InformationUnification/Quantum.lean` and `SharpScalar.lean`.

## Exact global endpoint

Quantify over arbitrary finite-dimensional faithful normalized complex matrices `rho,sigma`. Use actual continuous-functional-calculus logarithms and natural logarithms. Define

\[
L=\log\rho-\log\sigma,\quad D=\operatorname{Tr}\rho L>0,\quad
N=\operatorname{Tr}\rho L^2,\quad V=N-D^2,
\]
\[
M=\lambda_{\max}(L),\qquad J=\operatorname{Tr}\rho[L,[-\log\rho,L]],
\qquad h(x)=\int_0^1(1-s)e^{-sx}\,ds,\quad\kappa(x)=h(x)^{-1}.
\]

Derive `N>0`, `M>0`, `J>=0` and

\[
N\le D\kappa\left(M+\frac{J}{2N}\right),\qquad
N^2\le(M+2)DN+JD/2.
\]

The final theorem must not accept the desired third-moment identity, positivity of `J`, or the final operator comparison as unexplained scientific hypotheses.

## Proof obligations

1. Extend the existing scalar remainder kernel with convexity on the full real line and finite Jensen. For an exponentially normalized scalar law, the weights proportional to `p_i X_i^2` form a probability law. Derive `N <= D kappa(E[X^3]/N)`. Negative third moments must be allowed.
2. Extend the actual spectral-likelihood law's first/second-moment results to `E[X^3] = Tr(rho L^3)+J/2`. Preserve the factor one half and the minus sign in `-log rho`.
3. Derive positivity from the eigenbasis formula for `J`, and derive `Tr(rho L^3) <= M Tr(rho L^2)` from actual Hermitian functional calculus. Negative eigenvalues do not invalidate this inequality.
4. Apply monotonicity of `kappa`, then its bound by `x+2` only at a proved nonnegative argument. Compose with the actual matrix definitions and audit the complete target.

This is a full global theorem in its own right. It does not complete the sharp supremum below.

## Sharp asymptotic endpoint

For every contrast allowance `Delta>0` and resource budget `j>=0`, prove that the supremum of `V/sqrt(D)` over all finite dimensions, `0<D<=epsilon`, `osc(L)<=Delta` and `J<=j` tends to `sqrt(j/2)` as `epsilon` decreases to zero. State the supremum using an explicit nonempty admissible set and handle `j=0`.

The upper bound follows uniformly from the global theorem. The lower bound needs the actual faithful qubit family and its commutator/variance limits. The stronger exact-width version `osc(L)=Delta` needs the three-dimensional spectator construction, its normalized logarithms and preserved budget. A qubit numerical search or a scalar sequence does not replace those state constructions.

No BMV representation, Falk–Bruch inequality or optimizer dimension-reduction theorem is needed for this route. The known third-moment identity must retain its prior attribution. Novelty and publication readiness remain the supervisor's assessment.
