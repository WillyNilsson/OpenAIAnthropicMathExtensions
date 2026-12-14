# A reliable-rate converse for sparse coherent terminal maps

14 December 2026. Research directed by Willy Nilsson; mathematical work by
ChatGPT. This continues the seven-site checkpoint. The unrestricted
capacity has not been determined.

## 1. Statement and operational meaning

The partial-monomial result in [OPERATIONAL_BRIDGE.md](OPERATIONAL_BRIDGE.md)
extends to terminal maps that coherently combine several input coordinates.
The restriction is the support degree of each **complete refined terminal
Kraus matrix**, including all corrections and discarded-register readouts.
It concerns the whole branch, not one gate or one round.

Use the source's exact normalization

\[
\psi_d=\sqrt{u_d}(G_{A,d}\otimes G_{B,d}\otimes G_{C,d})\phi_d,
\qquad \|G_{T,d}\|_{\rm HS}^2=M=D^2,
\qquad \sum_d u_d=\sum_d p_d=1,
\quad p_d=\|\psi_d\|^2.                                    \tag{1}
\]

The unit helper vectors satisfy
\(\operatorname{rank}\rho_W^{\phi_d}\le D\) and
\(\operatorname{rank}\rho_L^{\phi_d}\le\chi\).
The auxiliary probabilities u and actual probabilities p are different
distributions. Equation (1) is the replacement-input identity established
in the source manuscript and recalled in the operational companion.
Put K=2^ell<=M, xi=M/K and r=chi/D^2.

Let s(G) be the larger of the maximum number of nonzero entries in one row
and the maximum number in one column of G. Define

\[
s_{T,d}=s(G_{T,d}),\qquad S_d=s_{A,d}s_{B,d}s_{C,d},\qquad
Q=\sum_d u_d S_d^2.                                        \tag{2}
\]

Zero auxiliary-weight branches can be omitted. On other branches the
normalized matrices are nonzero and their degrees are positive.

**Theorem 1.** The unconditional squared fidelity with fixed GHZ_K obeys

\[
\boxed{F\le\min\left\{1,
 \frac{16}{3^{3/4}}\,\xi\,r^{1/12}Q^{1/4}\right\}.}          \tag{3}
\]

For D=4^n and chi=2^(3n), this becomes

\[
F\le\min\left\{1,
 \frac{16}{3^{3/4}}Q_n^{1/4}2^{(47/12)n-\ell}\right\}.       \tag{4}
\]

Thus Q_n=2^{o(n)} implies exponentially vanishing fidelity at every fixed
rate greater than 47/12. A uniform subexponential bound on S_d is sufficient.
If every terminal degree is at most s_n, then Q_n<=s_n^6 and

\[
F\le\min\left\{1,
 \frac{16}{3^{3/4}}s_n^{3/2}2^{(47/12)n-\ell}\right\}.        \tag{5}
\]

This permits coherent terminal mixing with a specified growth restriction.
It does not cover arbitrary terminal matrices. A bound on typical actual
p-weighted branches alone is insufficient: (3) uses an auxiliary-weighted
second moment. No claim is made that the ceiling is achievable. At degree
one, the companion's direct Holder proof gives the better constant one.

## 2. Two elementary matrix facts

### Support decomposition

A matrix with support degree at most s is a sum of at most s matrices,
each with at most one nonzero entry per row and per column. Regard its
support as a bipartite graph. Pad the vertex classes to equal size and add
dummy edges, permitting parallel edges, until every degree is s. Hall's
condition holds: s|X| edges leaving X enter at most s edges per neighbor.
A perfect matching exists. Remove it and repeat. Assign zero coefficients
to dummy edges. The s colors partition the original support into partial
monomial matrices.

### Completion of partial monomial contractions

If H is a K-by-M partial monomial matrix with all entries of modulus at
most one, H* is a convex combination of monomial K-to-M isometries when
K<=M. Complete its distinct occupied input coordinates with distinct unused
coordinates for the zero columns. Each scalar in the unit disk is an
average of unit complex phases; take these choices independently. The
average is H*. This assertion is specific to partial monomial contractions.

The sharp helper-overlap theorem in
[ENTROPY_ADVERSARY.md](ENTROPY_ADVERSARY.md) therefore implies

\[
|\langle {\rm GHZ}_K,
 (H_A\otimes H_B\otimes H_C)\phi_d\rangle|
 \le h:=\sqrt{\xi}\,r^{1/6}                                \tag{6}
\]

for three such contractions. Convex linearity proves (6) from the monomial
isometric case. No component branch probability is used.

## 3. Row truncation, then support decomposition

Fix alpha>0. At each terminal and branch discard output rows of G_{T,d}
whose Euclidean norm exceeds alpha sqrt(xi). Let P_{T,d} be the diagonal
projector onto retained rows. Hilbert--Schmidt normalization gives

\[
\#\{\hbox{discarded rows}\}
 < M/(\alpha^2\xi)=K/\alpha^2.                             \tag{7}
\]

Set P_d=P_{A,d} tensor P_{B,d} tensor P_{C,d}. Uniform target marginals and
the union bound give

\[
\|(I-P_d){\rm GHZ}_K\|^2\le3/\alpha^2.
\]

The discarded amplitude vector, indexed by actual branches, has norm

\[
\left(\sum_d
 |\langle (I-P_d){\rm GHZ}_K,\psi_d\rangle|^2\right)^{1/2}
 \le\frac{\sqrt3}{\alpha}\left(\sum_d p_d\right)^{1/2}
 =\frac{\sqrt3}{\alpha}.                                  \tag{8}
\]

Every retained entry has modulus at most alpha sqrt(xi), and removing rows
does not increase support degree. Decompose each retained matrix into at
most s_{T,d} partial monomial matrices. After division by alpha sqrt(xi),
each is a contraction. Expand the three tensor factors and apply (6).
The retained amplitude in branch d is at most

\[
\sqrt{u_d}(\alpha\sqrt\xi)^3 S_d h
 =\sqrt{u_d}\alpha^3\xi^2 r^{1/6}S_d.
\]

Take its Euclidean norm over branches and add (8):

\[
\sqrt F\le\frac{\sqrt3}{\alpha}
        +\alpha^3\xi^2 r^{1/6}Q^{1/2}.                    \tag{9}
\]

No decomposed term's norm is bounded by the actual branch norm; interference
would invalidate that step. Output rows, rather than singular-vector
subspaces, are truncated, so the support restriction survives.

For A,B>0,

\[
\inf_{\alpha>0}(A/\alpha+B\alpha^3)
 =4\,3^{-3/4}A^{3/4}B^{1/4}.
\]

Use A=sqrt(3), B=xi^2 r^(1/6) Q^(1/2), then square to obtain (3).
Nonnegative series or integrals give the same result for countable or
continuously refined outcome families with finite Q. Limits of protocols
with the same uniform bound obey it by continuity of fidelity.

## 4. Independent completeness argument

For fixed input bases and uniform degree caps there is another proof of
the same asymptotic ceiling, with a weaker degree prefactor. Decompose each
complete terminal Kraus matrix into support matchings before truncation.
For its pieces K_c,

\[
\sum_c K_c^*K_c=\operatorname{diag}(K^*K).
\]

Apply local dephasing at A, B and C to the original global product-Kraus
completeness identity. The expanded product pieces, with unchanged helper
bras, form a trace-preserving separable instrument. The direct monomial
proof needs this completeness and the helper ranks; it does not need an
LOCC implementation of the expanded instrument. Its total target fidelity
is at most xi r^(1/12). Cauchy--Schwarz over at most S pieces in each
original branch then gives

\[
F_{\rm original}\le S\,\xi r^{1/12}.                       \tag{10}
\]

This confirms the subexponential-degree ceiling without asserting that
coherent decomposition preserves branch probabilities. Equation (3) has
better uniform S^(1/2) dependence, up to its constant. This separate
dephasing argument requires fixed input bases.

## 5. Basis choices and the remaining unrestricted question

The main proof allows a separately specified product basis for the two
input ports at each terminal on each branch. The corresponding individual-
port unitaries applied to phi_d preserve its W and L ranks and its norm.
They preserve the terminal Hilbert--Schmidt norms as well. The output
basis remains the fixed GHZ target basis. An arbitrary entangling input
basis change across the two ports is not covered by this remark.

If ell=4n-o(n) and fidelity is bounded away from zero, (4) requires

\[
Q_n\ge2^{n/3-o(n)}.
\]

Under a uniform bound s_n at every terminal, (5) requires

\[
\log_2 s_n\ge n/18-o(n).                                  \tag{11}
\]

This is a necessary basis-support condition. It is not a gate-complexity,
communication-cost, energy or entanglement-cost bound. Ordinary quantum
operations can have exponential matrix support. The condition excludes a
class of candidate protocols while leaving unrestricted rate four open.

Two other research agents independently checked the row truncation,
contraction completion, weighting, constants and asymptotic implications.
These are mathematical AI reviews, not external human peer review or Lean
kernel certification.
