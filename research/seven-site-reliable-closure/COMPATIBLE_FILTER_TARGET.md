# A rejected rational-filter target for a permanent rate gap

14 December 2026. Research direction: Willy Nilsson. Mathematical work: ChatGPT.

**Status: hypothesis (H) is false.** The conditional reduction below was
derived during this investigation, then its hypothesis was disproved for
every fixed p>2 and every finite polynomial exponent s. See
`RATIONAL_FILTER_NO_GO.md` and the accompanying exact rotation certificate.
The implication remains mathematically valid as a conditional statement,
but it cannot establish a capacity bound. The unrestricted reliable interval
is still [23/6,4]. This file preserves the rejected argument and its precise
failure point.

All logarithms in this note are base two. The physical reductions used here
are the written crossed-cut and terminal-truncation lemmas in
`../../notes/advantage.tex`; no new Lean verification is asserted.

## 1. The actual compatible object

Take D=2^(2n), M=D², and an integer 1<=K<=M. Let Gamma be a normalized
K-dimensional three-party GHZ state embedded isometrically into the three
terminal pairs of D-dimensional ports. Write its crossed flattening as

\[
X_\Gamma=\mathcal M(\Gamma)=K^{-1/2}\sum_{i=1}^{K}
A_i\otimes B_i\otimes C_i,
\]

where each displayed matrix family is Hilbert--Schmidt orthonormal. The
precise transposes depend on the ordering of the six ports; use the
ordering of the source proof throughout. Put P_i=B_iB_i^*, Q_i=C_i^*C_i.
They have trace one and their sums are at most D times the identity.
For W=(B_q,C_p), define

\[
T=(K/D)\rho_W^\Gamma,\qquad
\Phi(Z)=D^{-1}\sum_i
(I\otimes P_i\otimes I)Z(I\otimes I\otimes Q_i).
\]

Thus 0<=T<=I, and flattening intertwines T with Phi. The source proof
establishes

\[
\|\Phi X_\Gamma\|_\infty\le K^{-1/2},\qquad
\|\Phi X_\Gamma\|_2\le1.
\tag{1}
\]

The two norm bounds have different origins: the first is its orthonormal
matrix-family factorization, and the second follows from 0<=T<=I.

## 2. The proposed compatible-vector estimate, now refuted

Fix p in (2,infinity], put a=1/2-1/p, and suppose there are constants C>0
and s>0, independent of n,K and the three isometries, for which

\[
\boxed{\quad
\| (\Phi+\varepsilon I)^{-1}\Phi X_\Gamma\|_p
\le C\varepsilon^{-s}K^{-a}
\quad(0<\varepsilon\le1).\quad}
\tag{H}
\]

Here inverse and identity refer to linear maps on the crossed matrices,
and the norm is the ordinary unnormalized Schatten norm. For finite
dimensions Phi is positive and self-adjoint in Hilbert--Schmidt space,
so the inverse exists for positive epsilon.

**Hypothesis (H) is disproved by this investigation.** The generic inverse
counterexample in `RESOLVENT_OBSTRUCTION.md` alone did not refute it,
because that construction concerns arbitrary inputs. The later proof in
`RATIONAL_FILTER_NO_GO.md` uses actual compatible GHZ vectors. Mellin
integration would turn (H) into uniform complex-power estimates;
tensorization and an exactly specified family of small quantum rotations
contradict those estimates. The failure already occurs at K=D^2.

## 3. Conditional strong converse

**Proposition.** If (H) holds, then the unrestricted reliable capacity obeys

\[
G_{\rm LOCC}\le
4-\frac{a}{4s+a+3/2}<4.
\tag{2}
\]

At every strictly higher fixed rate below four, its unconditional squared
GHZ fidelity decays exponentially. This conclusion is conditional on (H)
and on the source manuscript's physical reductions.

**Proof.** A normalized helper-branch tensor phi has W-Schmidt rank at most
D and crossed L:R Schmidt rank at most chi=2^(3n). Let xi=M/K and
g(t)=epsilon/(t+epsilon), f(t)=1-g(t). If P projects onto phi's W support,

\[
\begin{aligned}
|\langle\phi,g(T)\Gamma\rangle|^2
&\le\operatorname{Tr}(P g(T)^2\rho_W^\Gamma)\\
&\le (D^2/K)\max_{0\le t\le1}
\frac{t\varepsilon^2}{(t+\varepsilon)^2}
\le\xi\varepsilon/4.
\end{aligned}
\tag{3}
\]

For q=p/(p-1), the rank and Hilbert--Schmidt normalization of the crossed
flattening give ||M(phi)||_q<=chi^a. Hölder and (H) therefore yield

\[
|\langle\phi,f(T)\Gamma\rangle|
\le C\varepsilon^{-s}(\chi/K)^a.
\tag{4}
\]

Consequently the uniform helper overlap bound is

\[
h\le\tfrac12\sqrt{\xi\varepsilon}
+C\varepsilon^{-s}(\chi/K)^a.
\tag{5}
\]

It also bounds product contractions of the target legs: a rectangular
contraction is a convex combination of isometries, and (H) is assumed
uniformly for every such isometric embedding. The convex combination
argument uses the uniform overlap bound (5), not linearity of the
state-dependent T or Phi.

The source's terminal singular-value truncation, retaining both actual
and auxiliary branch normalizations, gives for every alpha>0

\[
\sqrt F\le\frac{\sqrt3}{\alpha}
+\alpha^3\xi^{3/2}h.
\tag{6}
\]

Put d=4n-log_2 K, so xi=2^d and chi/K=2^(d-n). The bracket after
alpha³ is bounded by

\[
B_n(\varepsilon)=\tfrac12 2^{2d}\sqrt\varepsilon
+C 2^{(3/2+a)d-an}\varepsilon^{-s}.
\tag{7}
\]

Choose

\[
\varepsilon_n=
\left(2C\,2^{(a-1/2)d-an}\right)^{1/(s+1/2)}.
\]

For 0<=d<=4n this lies in (0,1] for all sufficiently large n whenever
the claimed high-rate condition holds. The two terms in (7) are equal,
and their sum is a constant times

\[
2^{\{(4s+a+3/2)d-an\}/(2s+1)}.
\tag{8}
\]

Minimizing (6) at alpha^4=1/(sqrt(3)B_n) gives

\[
F\le\frac{16}{3^{3/4}}\sqrt{B_n}.
\tag{9}
\]

Thus if d/n<a/(4s+a+3/2) by a fixed positive margin, F tends to zero
exponentially. This is equivalent to (2). QED.

Historically, the hoped-for case p=infinity and s=1 would have given the
strict ceiling 47/12 through this implication. **The hypothesis is now
known to be false, so 47/12 is not a capacity bound.** The example records
why the attempted estimate would have mattered; it is not an update to
the established interval.

## 4. A necessary exponent check

The target GHZ_(D²) can be encoded as the product of a D-dimensional GHZ
state on L and one on R. For that embedding X_Gamma has rank one and
unit Schatten p norm, while T=I_W/D. At epsilon=1/D,

\[
\|f(T)\Gamma\|_p=1/2.
\]

Applying (H) to this family would imply 1/2<=C D^(s-2a), so necessarily
s>=2a. This was an initial necessary check. The later small-rotation proof
rules out every finite s, including s>=2a, for the uniform estimate (H).

## 5. What the finite tests do and do not say

`tools/schmidt_filter_probe.py` evaluates genuine six-port GHZ embeddings
using three orthonormal matrix bases. Random examples in D=2,3,4 satisfy
the source's first-power inequality (1). Perturbed Latin-square bases
refute a stronger arbitrary spectral-phase multiplier estimate in
floating-point examples: D||M(T h(T)Gamma)||_infinity reaches about 1.954
for unit-modulus h. This is a finite numerical diagnostic, not an exact
universal counterexample certificate.

Those phase multipliers are not the regularizing function t/(t+epsilon)
in (H). The small-dimensional rational-filter checks showed no violation,
but most were too small to be restrictive. The later analytic argument,
using a family and tensor powers rather than this fixed-dimensional sweep,
refuted (H). The numerical nonviolations therefore cannot support it.

## 6. What this failure leaves open

The counterexample rules out the stated uniform compatible rational-filter
estimate and its polynomial regularization-loss variants. It does not
construct a reliable four-bit network protocol or refute the possibility
of a permanent rate gap. Different filters, bounds using the additional
helper constraints, or direct coherent-entropy arguments remain separate
questions. `CQ_ENTROPY_BRIDGE.md` proves a sharp entropy inequality for a
controlled product-basis class even though that class already contains
the rational-filter obstruction.
