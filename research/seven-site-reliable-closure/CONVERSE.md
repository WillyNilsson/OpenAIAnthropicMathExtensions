# Probability-sensitive converse search for the seven-site GHZ network

13 December 2026. Working research note; no publication claim.

## Outcome and scope

This investigation has **not proved a permanent reliable-rate gap**. The
certified unrestricted interval remains

\[
23/6\le G_{\rm LOCC}\le4.
\]

It does establish a precise obstruction to a broad converse strategy.
An optimization over all 63 cut entropies, all 4,012 grouped marginal
regularized relative entropies with negative coefficients, and all 4,012
grouped marginal ordinary relative entropies with positive coefficients
has optimum exactly four when monotonicity is certified by the
instrument-loss inequalities below. The 9,431-variable linear program has
matching rational primal and dual certificates, checked independently
using only Python's standard-library rational arithmetic.

The method is probability-sensitive and can justify vanishing-error
LOCC converses. Its failure is therefore different from the previously
established SLOCC/rank barrier. It does not exclude nonlinear monotones,
stronger coupled inequalities for several relative-entropy losses, or
inequalities exploiting the particular input throughout the protocol.

The source task is the product of Bell pairs on

\[
Ar,As,Bs,Bq,Cp,Cr,pq \quad\text{with multiplicity }2,
\qquad ps,qr,rs\quad\text{with multiplicity }1.
\]

Only \(T=\{A,B,C\}\) receives GHZ output; \(r,s,p,q\) remain separate
trusted laboratories. All logarithms in this note are base two.

## 1. Why the standard monotones still give four

Let \(\mathcal P\) be a partition of the seven physical sites into \(q\)
blocks, let \(m(\mathcal P)\) count its crossing Bell pairs, and let
\(g(\mathcal P)\) count blocks containing at least one recipient. Only
partitions with \(g\ge2\) calibrate an entanglement converse for this
target.

### 1.1 Marginal entanglement balance and measured correlation

The recent marginal-entanglement-balance construction [1] evaluates on
the pure Bell graph to \(m/(q-1)\). On a GHZ bit held by the \(g\) active
blocks, with pure product states at the other blocks, its fixed-partition
value is \((g-1)/(q-1)\). To check the second statement directly, the
sum of block entropies is \(g\); removing an active block leaves a
separable marginal, while removing an inactive block leaves one GHZ bit.
Substituting these into the definition gives

\[
\frac gq-\frac{q-g}{q(q-1)}=\frac{g-1}{q-1}.
\]

The correctly normalized rate bound is therefore

\[
R\le\frac{m(\mathcal P)}{g(\mathcal P)-1}.
\tag{1}
\]

The partition measured-correlation monotone of [2] has the same normalized
evaluation: its numerator is \(m\) on the input and \(g-1\) on the target.
Pure helper-only blocks cannot improve (1): merge each such block into
an active block. The number of active blocks stays fixed and the crossing
weight cannot increase. The optimized bound is the terminal partition
bound, four.

It is not valid to use the all-seven-recipient normalization for this
three-recipient output. In particular, minimizing over a partition
isolating a pure helper can make a genuinely-seven-party monotone vanish
on the target.

### 1.2 Multipartite squashed entanglement

For the convention \(E_{\rm sq}=\frac12\inf I(P_1:\cdots:P_q\mid E)\),
the input is pure, so every extension is a product with the input and
the value is \(m\). The target value is \(g/2\) per GHZ bit. Thus

\[
R\le \frac{2m}{g}.
\tag{2}
\]

The same pure-state evaluation applies to the dual-total-correlation
version. The minimum over all partitions is again four. In particular,
using three active groups of minimum crossing weight eight gives \(16/3\),
which is weaker than a two-group cut. The foundational multipartite
squashed-entanglement construction is [3].

### 1.3 Relative entropy and terminal-separating mixtures

The relative entropy to fully separable states across a partition is
exactly \(m\) for the Bell graph and one per target GHZ bit, giving
\(R\le m\). Its minimum is four.

Even allowing a convex mixture of states separable across different
terminal-separating bipartitions does not help on this input. Across a
cut of size \(c\), the graph has a flat Schmidt spectrum of rank \(2^c\).
Its squared overlap with any product vector for that cut is at most
\(2^{-c}\). Every allowed cut has \(c\ge4\), so the overlap with every
state in the convex hull of these separable sets is at most \(2^{-4}\).
For a pure input, Jensen's inequality for the logarithm then gives a
relative-entropy lower bound of four. Dephasing the Schmidt basis of a
minimum cut supplies a feasible reference at relative entropy four.
The same argument gives exactly \(4n\) on \(n\) copies.

These are limitations of the evaluated quantities. They do not prove
that a reliable rate of four can be attained.

### Exact finite enumeration

All 877 partitions of seven sites were enumerated. Exactly 825 separate
the recipients into at least two active blocks. Their minimum bounds are:

| Family | Correctly normalized input value | Minimum |
|---|---:|---:|
| Fixed-partition MEB or measured correlation | \(m/(g-1)\) | \(4\) |
| Multipartite squashed entanglement | \(2m/g\) | \(4\) |
| Fixed-partition relative entropy | \(m\) | \(4\) |

Any nonnegative combination of these calibrated fixed-partition
inequalities also has normalized value at least four.

## 2. A larger family using overlapping helper groups

Write \(V=\{A,B,C,r,s,p,q\}\). A partial partition
\(\pi=(B_1,\ldots,B_j)\), \(j\ge2\), consists of disjoint nonempty
subsets whose union \(U_\pi\) need not be all of \(V\). On a global
pure state define

\[
E_\pi(\psi)=E_R(B_1:\cdots:B_j)_{\psi_{U_\pi}},
\qquad
E_\pi^\infty(\psi)=E_R^\infty(B_1:\cdots:B_j)_{\psi_{U_\pi}}.
\]

The reference class is fully separable across these retained blocks.
The traced sites are \(V\setminus U_\pi\). Different partial partitions
may overlap arbitrarily.

Consider

\[
M(\psi)=
\sum_{S\in\mathcal C}a_S S(\psi_S)
-\sum_\pi b_\pi E_\pi^\infty(\psi)
+\sum_\pi c_\pi E_\pi(\psi),
\qquad b_\pi,c_\pi\ge0,
\tag{3}
\]

where \(\mathcal C\) contains one representative of each nontrivial cut
up to complement. The coefficients \(a_S\) may have either sign.
The ordinary and regularized relative entropies are deliberately
different in the last two sums. The elementary helper-increase bound
used for the positive terms is exact for ordinary relative entropy;
no unproved strong-superadditivity property is assumed for its
regularization.

### 2.1 Entropy-loss bookkeeping for one local instrument

Refine an instrument at a physical site \(v\) to one Kraus operator per
outcome \(x\), so that the post-instrument global states \(\psi_x\) are
pure. Let \(p_x\) be their actual normalized probabilities. Define

\[
\delta_S=S(\psi_S)-\sum_xp_xS((\psi_x)_S).
\]

Purity gives \(\delta_S=\delta_{V\setminus S}\). For \(S\not\ni v\),
the average reduced state is unchanged, and

\[
\delta_S=I(X:S)\ge0,\qquad
\delta_S\le\delta_{S'}\quad(S\subseteq S'\subseteq V\setminus\{v\}).
\tag{4}
\]

Set \(\delta_\varnothing=0\). These identities use the public outcome
as a classical register. They do not replace branch probabilities by
unnormalized or postselected weights.

### 2.2 Negative regularized-relative-entropy terms

Let

\[
L_\pi^\infty
=E_\pi^\infty(\psi)-\sum_xp_xE_\pi^\infty(\psi_x).
\]

If \(v\notin U_\pi\), convexity gives \(L_\pi^\infty\le0\).
If \(v\in B_\pi(v)\), then

\[
L_\pi^\infty
\le
\delta_{B_\pi(v)}-\delta_{V\setminus U_\pi}.
\tag{5}
\]

Here \(B_\pi(v)\) is the retained block containing \(v\). This is the
grouped-marginal extension of the instrument estimate used in [1,
Supplementary Lemma 16]. For completeness, dilate the instrument
coherently with two copies of its outcome. Apply the established
regularized-REE/CMI inequality

\[
E_R^\infty(X_1:\cdots:X_k:YZ)
-E_R^\infty(X_1:\cdots:X_k:Y)
\le I(X_1\cdots X_k:Z\mid Y)
\]

to discarding one copy of the outcome from the measured block.
Convexity bounds the remaining classical-flag state by the branch
average. Evaluating that conditional mutual information using global
purity gives precisely
\(\delta_{B_\pi(v)}-\delta_{V\setminus U_\pi}\).
The CMI inequality is [1, Supplementary Lemma 12, equation S29].

### 2.3 Positive ordinary-relative-entropy terms

Let \(L_\pi=E_\pi(\psi)-\sum_xp_xE_\pi(\psi_x)\). If \(v\in U_\pi\),
ordinary REE strong monotonicity gives \(L_\pi\ge0\). If \(v\notin U_\pi\),
then

\[
L_\pi\ge-\delta_{U_\pi}.
\tag{6}
\]

This second inequality is elementary. For a nearly minimizing separable
reference \(\sigma\) for \(\rho=\sum_xp_x\rho_x\), Donald's identity gives

\[
\sum_xp_x E_R(\rho_x)
\le\sum_xp_xD(\rho_x\Vert\sigma)
=D(\rho\Vert\sigma)
+S(\rho)-\sum_xp_xS(\rho_x).
\]

Taking the reference error to zero proves (6).

### 2.4 A sufficient monotonicity certificate

Combining (4)--(6), the loss of (3) at site \(v\) is at least

\[
\begin{split}
\mathcal L_v(\delta)
={}&\sum_S a_S\delta_S\\
&-\sum_{\pi:v\in U_\pi}b_\pi
  (\delta_{B_\pi(v)}-\delta_{V\setminus U_\pi})\\
&-\sum_{\pi:v\notin U_\pi}c_\pi\delta_{U_\pi}.
\end{split}
\tag{7}
\]

Replace every set containing \(v\) by its complement. Require (7)
to be a nonnegative linear combination of the elementary differences
\(\delta_{S\cup\{u\}}-\delta_S\), with
\(S\subseteq V\setminus\{v,u\}\), including \(S=\varnothing\).
Then \(M\) is a selective pure-state LOCC monotone. Successive local
measurements to product states imply \(M\ge0\), even though the entropy
coefficients may be signed.

There are \(6\cdot2^5=192\) elementary inclusion edges for each \(v\),
or 1,344 nonnegative flow variables. Matching the coefficient of each
of the 63 nonempty subsets of \(V\setminus\{v\}\) gives 441 linear
equalities. A target normalization adds one more.

## 3. Why any feasible improvement would be a reliable-rate converse

The normalization is \(M(\mathrm{GHZ}_{ABC,2}\otimes
|0\rangle\langle0|_{\rm helpers})=1\). On the Bell input and all its
tensor powers, every term in (3) is additive, as shown below. Thus an
input value \(c\) would give \(M(\Psi^{\otimes n})=nc\).

A terminal output of squared GHZ fidelity \(1-\varepsilon\) can be
refined to a pure-state ensemble on the intended target registers:
locally measure all discarded registers and helper registers, recording
their outcomes. This does not change the average state on the target
registers. If branch \(d\) has trace distance \(t_d\) from the pure GHZ
target, then

\[
\sum_dp_dt_d
\le \sqrt{\sum_dp_d(1-F_d)}
\le\sqrt\varepsilon.
\]

Entropy, ordinary REE, and regularized REE have dimension-controlled
asymptotic continuity. Since there are finitely many fixed coefficients,
their linear combination has a bound

\[
|M(\psi_d)-M(\Gamma_K)|
\le C\,t_d\log K+C'\,g(t_d),
\]

for constants depending only on the chosen potential and the fixed
number of sites, with \(g(t)\to0\). All dimensions here are those of the
three output registers of size \(K\); unlimited intermediate local
ancillas do not enter this estimate. Averaging, using selective
monotonicity and continuity, yields

\[
nc\ge (1-O(\sqrt\varepsilon))\log K-o(1).
\tag{8}
\]

Hence every feasible potential with input value below four would imply
a permanent unrestricted reliable-rate gap. The calculation did not
find such a potential.

This reasoning retains all actual outcome probabilities. A positive
probability branch alone would only contribute its probability-weighted
value to the monotonicity inequality.

## 4. Exact evaluation of the potentials on this resource

Let \(w(S)\) be the number of input Bell pairs crossing a cut \(S\).
Let \(m_\pi\) count input Bell pairs joining two different retained
blocks of \(\pi\); edges to traced sites and edges internal to one
retained block do not contribute. Then

\[
S(\Psi_S)=w(S),\qquad
E_\pi(\Psi)=E_\pi^\infty(\Psi)=m_\pi.
\tag{9}
\]

For the REE assertion, tracing external sites leaves only local mixed
factors besides the retained pure Bell graph. A fully separable
computational-basis dephasing reference gives an upper bound \(m_\pi\).
The graph contraction inequality bounds its squared overlap with every
product vector across the retained blocks by \(2^{-m_\pi}\).
Jensen's inequality for the logarithm gives the reverse REE inequality.
The proof applies unchanged to every tensor power, giving the regularized
equality. This is also the pure-edge graph evaluation underlying [2].

Define

\[
t_S=
\mathbf1\{S\cap T\ne\varnothing,\ (V\setminus S)\cap T\ne\varnothing\},
\]

and let \(e_\pi=1\) exactly when \(U_\pi\) contains all three terminals
and they occupy at least two retained blocks; otherwise \(e_\pi=0\).
On one target GHZ bit the entropy term is \(t_S\) and both REE terms
are \(e_\pi\). If a terminal is traced out, the retained GHZ marginal
is fully separable. If all terminals lie in one block, the output is
local for that partition.

The linear-program objective and normalization are consequently

\[
\min\ \sum_Sa_Sw(S)-\sum_\pi b_\pi m_\pi+\sum_\pi c_\pi m_\pi,
\qquad
\sum_Sa_St_S-\sum_\pi b_\pi e_\pi+\sum_\pi c_\pi e_\pi=1.
\tag{10}
\]

There are 4,012 partial partitions with at least two retained blocks.
One way to count them is to add an eighth formal point representing the
traced block. All partitions of eight points contribute, except those
with fewer than two blocks remaining after removing that point's block:
\(B_8-1-S(8,2)=4140-1-127=4012\).

## 5. Exact primal and dual certificates: optimum four

Three successive searches gave:

| Search space | Variables | Equalities | Exact optimum |
|---|---:|---:|---:|
| All fine-partition REE marginals, negative coefficients | 1,527 | 442 | \(4\) |
| All grouped REE marginals, negative coefficients | 5,419 | 442 | \(4\) |
| All grouped marginals, both signs as specified in (3) | 9,431 | 442 | \(4\) |

The largest-space primal certificate can be chosen as the simple
bipartite ordinary relative entropy

\[
M(\psi)=E_R(B:ACrspq)_\psi.
\]

It is normalized to one on the target and is four on the input.
The nontrivial part is the dual certificate proving that no better
potential exists within the entire specified cone.

### 5.1 Direct form of the dual certificate

For each instrument site \(v\), assign nonnegative isotone numbers
\(y_v(S)\) to subsets of \(V\setminus\{v\}\), with
\(y_v(\varnothing)=0\). The saved certificate uses \(\mu=4\).
For every cut representative it verifies

\[
w(S)=\mu t_S+
\sum_v y_v\bigl(S\text{ if }v\notin S;\ V\setminus S\text{ otherwise}\bigr).
\tag{11}
\]

For every partial partition it also verifies

\[
m_\pi\le
\mu e_\pi+\sum_{v\in U_\pi}
\left[y_v(V\setminus B_\pi(v))-y_v(V\setminus U_\pi)\right],
\tag{12}
\]

\[
\mu e_\pi\le m_\pi+\sum_{v\notin U_\pi}y_v(U_\pi).
\tag{13}
\]

Multiplying these identities and inequalities by the appropriate
potential coefficients, and using the nonnegative inclusion-flow
certificate, proves that every normalized feasible potential has input
value at least \(\mu=4\).

The independent checker verifies all 63 equalities, all 1,344 inclusion
inequalities, all 4,012 inequalities (12), all 4,012 inequalities (13),
and the primal certificate at each of the seven possible instrument
sites. Every comparison uses exact fractions. It does not invoke a
linear-program solver.

### 5.2 What the certificate does and does not establish

The certificate proves optimality of the **specified sufficient
monotonicity cone**. It does not prove that every linear combination of
these state functions that happens to be an LOCC monotone belongs to
that cone. It also does not prove optimality of the individual
relative-entropy-loss bounds when several are applied to the same
instrument.

Those distinctions matter. A new inequality coupling multiple
\(L_\pi^\infty\) could enlarge the feasible class of monotones even
without changing the potential's algebraic form.

## 6. The entropy-loss inequalities alone cannot be strengthened linearly

There is a useful exact reason not to search for another universal
linear inequality on \(\delta_S=I(X:S)\) alone.

**Proposition.** The closed cone generated by finite-dimensional
pure-state local-instrument entropy-loss vectors on the unmeasured
sites is the cone of nonnegative isotone set functions vanishing on
the empty set.

**Proof.** Necessity is (4). For sufficiency, any such set function is
a nonnegative linear combination of indicators of upward-closed
collections, by taking its successive superlevel sets.

Fix one nonempty upward-closed collection. Construct a perfect classical
secret-sharing scheme for a uniformly random secret bit \(X\). For each
minimal qualified set \(Q\), independently make an additive
\(|Q|\)-out-of-\(|Q|\) sharing of the same bit. Give those shares to the
members of \(Q\). A set containing a minimal qualified set reconstructs
\(X\). An unqualified set misses a share in every component scheme; each
component view is independent of \(X\), and the independent masking
randomness makes their joint view independent of \(X\). Consequently
\(I(X:S)\) is exactly the desired zero-one access indicator.

Purify the average state of all share registers at the measuring site.
An efficient measurement of the secret-label register at that site,
retaining its local purifying registers, realizes this classical-quantum
ensemble as pure conditional global states. Its entropy losses are the
specified \(I(X:S)\).

Independent schemes and rational scaling realize all rational
nonnegative combinations. Taking limits gives the full cone. QED.

Thus a stronger route must use joint constraints on the relative-entropy
losses, the particular Bell-network input, or consistency between
different stages of the same protocol. The large LP does not miss a
universal linear entropy-loss inequality of a separate, dimension-free
kind.

## 7. Other candidates and failed shortcuts

### 7.1 State-merging and one-way assistance bounds

Entanglement of assistance between two selected terminals is governed
by the minimum cut in the asymptotic pure-source setting [4]. It is
four here and does not decide the three-recipient task.

The one-way-broadcast GHZ formula in [4] is a restricted-protocol
statement and cannot be imposed on arbitrary interactive LOCC.
There is a small explicit check: three Bell pairs on a triangle have
\(S(A)=S(B)=2\) and \(E_C(AB)=1\), so the corresponding one-way
expression is one. But two triangle copies contain three edge-disjoint
spanning trees, yielding three GHZ bits, or rate \(3/2\), by unrestricted
LOCC. Therefore a one-way formula or a cost for a particular merging
order is not a general converse.

### 7.2 Positive combinations, minima, and regularization

Positive combinations or minima of the correctly calibrated partition
bounds in Section 1 cannot get below four. Regularizing those quantities
on this flat Bell input does not help, because their evaluations already
scale exactly with the copy number.

### 7.3 Rank methods and cut fluctuations

The earlier note establishes positive-success asymptotic yield four,
and vanishing cut-surprisal fluctuations on this input. This search
therefore did not attempt to turn a tensor-rank obstruction or a cut
variance into a strict reliable-rate converse.

## 8. Reproducibility

Discovery:

    python3 research/seven-site-reliable-closure/potential_lp.py \
      --grouped-ree --positive-ree \
      --output research/seven-site-reliable-closure/potential-lp-signed-ree.json

Independent exact verification:

    python3 research/seven-site-reliable-closure/verify_converse_certificates.py \
      --output research/seven-site-reliable-closure/converse-certificate-check.json

The discovery program uses NumPy 2.3.5 and SciPy 1.17.0 in the saved run.
The independent checker uses only the Python standard library. The
largest discovery run took approximately 0.24 seconds after imports;
the independent exact checker took approximately 0.21 seconds.
Neither program performs network access or writes a file unless an
output path is explicitly supplied.

The checks are exact rational certificates for the finite linear
program and finite partition enumeration. They are not Lean
formalizations of the quantum-information ingredients.

## References and provenance

1. M. Ishihara, W. Roga, and M. Takeoka, *Fundamental limits of multipartite
   entanglement and common key distribution in quantum networks*,
   arXiv:2611.38674. The relevant ingredients are Supplementary Lemma 12
   (CMI versus regularized REE), Lemma 13 (continuity), Definition 14,
   and Lemma 16 (MEB instrument-loss proof).
   https://arxiv.org/abs/2611.38674
   The authored PDF was inspected through its indexed mirror:
   https://arxiv.cnoctave.top/pdf/2611.38674

2. S. Shekhar and D. Elkouss, *An Entanglement Monotone for GHZ
   Distillation*, arXiv:2611.37558. Its main network theorem concerns
   all-party GHZ output; the helper calibration above is an explicit
   calculation, not an assertion that the theorem directly solves the
   present assisted task.
   https://arxiv.org/abs/2611.37558
   Authored PDF inspected at:
   https://borowiecki.dev/pdf/2611.37558

3. D. Yang, K. Horodecki, M. Horodecki, P. Horodecki, J. Oppenheim,
   and W. Song, *Squashed entanglement for multipartite states and
   entanglement measures based on the mixed convex roof*,
   IEEE Transactions on Information Theory 55 (2009), 3375--3387.
   https://arxiv.org/abs/0704.2236

4. J. A. Smolin, F. Verstraete, and A. Winter,
   *Entanglement of assistance and multipartite state distillation*,
   Physical Review A 72 (2005), 052317. The one-way-broadcast restriction
   is part of the GHZ optimality statement.
   https://arxiv.org/abs/quant-ph/0505038
   https://arxiv.org/html/quant-ph/0505038v1

5. Local source manuscript: notes/advantage.tex, sections “A crossed
   split”, “The converse from two intersecting cuts”, and
   “An unrestricted finite-block converse”; earlier boundary note:
   research/fluctuation-extensions/SEVEN_SITE_ASYMPTOTIC_BOUNDARY.md.

The optimized cone and its exact certificate are computations made in
this investigation. The underlying entanglement-measure facts are
established or explicitly attributed above. No priority claim is made.
