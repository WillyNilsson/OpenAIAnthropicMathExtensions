# The simultaneous PPT relaxation has rate four

14 December 2026. Willy Nilsson directed the research. ChatGPT performed
the derivation, exact computation and technical work. This is a written
proof with an exact finite checker; it is not a Lean formalization.

## Result and operational boundary

Let P_n be the pure-state projector of n copies of the seven-site Bell
network in `notes/advantage.tex`, with recipients A,B,C and helpers
r,s,p,q. The edge multiplicities per copy are two on
Ar,As,Bs,Bq,Cp,Cr,pq and one on ps,qr,rs.

**Theorem.** For every integer n>=1 there is a completely positive,
trace-preserving channel Lambda_n from all seven input laboratories to
the three recipients such that

\[
 \Lambda_n(P_n)=\Phi_{2^{4n-2}},
\]

where Phi_K is the GHZ_K projector. Moreover, for every bipartition S of
the seven laboratories,

\[
 \mathsf T_{S\cap\{A,B,C\}}\circ\Lambda_n\circ\mathsf T_S
 \quad\text{is completely positive.}                 \tag{1}
\]

Here T denotes partial transpose in fixed product bases. Thus the channel
is simultaneously *completely PPT preserving* across every input/output
laboratory cut, including cuts that isolate only helpers. The exact
asymptotic GHZ capacity of this relaxation is four bits per source copy.

This channel is a mathematical relaxation of the allowed network
operations. It is not asserted to be LOCC or separable, and its global
projector measurement is not a proposed distributed implementation.
Consequently the unrestricted LOCC interval remains [23/6,4]. The new
conclusion is that a converse whose sole operational relaxation is (1)
cannot prove a permanent gap below four, even if it enforces every cut
simultaneously and uses the exact input state.

## 1. The input spectra on all cuts

Write c(S) for the number of Bell pairs crossing a cut in one source
copy, counted with multiplicity. Across S the pure network state is
locally a maximally entangled vector of Schmidt dimension

\[
 d_S=2^{n c(S)}
\]

tensored with pure states of links lying entirely within a cut side.
For every nontrivial cut the nonzero eigenvalues of P_n^{T_S} are
+1/d_S and -1/d_S. Remaining eigenvalues, if present, are zero.
This follows from Phi_d^{T}=SWAP/d and tensoring the internal pure
projectors. In particular its operator norm is 1/d_S.

There are two relevant minimum cut dimensions:

\[
 C:=\min_{0<|S\cap\{A,B,C\}|<3}d_S=2^{4n},\qquad
 H:=\min_{S\cap\{A,B,C\}=\varnothing\text{ or }\{A,B,C\}}d_S=2^{5n},
                                                        \tag{2}
\]

where the second minimum excludes the empty and full input cuts.
Up to complements there are 48 terminal-splitting cuts and 15 cuts
isolating a nonempty helper subset. Their minima in one copy are four
and five respectively. The former is attained by an isolated recipient;
the latter by an isolated p or q. The exact checker enumerates all 63
cuts directly from the ten weighted edges.

## 2. The output noise state

Set K=C/4=2^{4n-2}. On the three K-dimensional output registers define

\[
 P_0=\sum_{i=0}^{K-1}|iii\rangle\langle iii|,
\]

and let P_2 be the diagonal projector on all computational triples with
exactly two coordinates equal. Its rank is 3K(K-1). Put

\[
 a=\frac1{H+1},\qquad b=\frac1{K(C-1)},\qquad
 \sigma_0=aP_0+bP_2,
\]

\[
 q=\operatorname{Tr}\sigma_0
   =\frac K{H+1}+\frac{3(K-1)}{C-1},\qquad
 \sigma=\sigma_0+(1-q)P_0/K.                         \tag{3}
\]

These are positive diagonal operators. For n>=1,

\[
 \frac K{H+1}<2^{-n-2}\le\frac18,\qquad
 \frac{3(K-1)}{C-1}<\frac34,
\]

so q<7/8<1 and sigma is a normalized state. It is diagonal under every
output partial transpose.

## 3. A normalized channel producing the exact target

Define the measure-and-prepare channel

\[
 \boxed{\quad
 \Lambda_n(X)=\operatorname{Tr}(P_n X)\Phi_K
          +\operatorname{Tr}((I-P_n)X)\sigma.
 \quad}                                               \tag{4}
\]

The two positive input effects sum to identity and both prepared states
have trace one. Hence (4) is completely positive and trace preserving.
On the actual input P_n the first outcome has probability one, so its
output is Phi_K exactly. No postselection or omitted failure probability
is involved.

The computational-basis Bell projector is real. Using the standard
unnormalized Choi convention, the partial transpose of the Choi operator
on the input and output factors belonging to S is

\[
 J^{T_{S,\mathrm{out}}}
  =I\otimes\sigma+P_n^{T_S}\otimes(\Phi_K^{T_T}-\sigma),
 \qquad T=S\cap\{A,B,C\}.                             \tag{5}
\]

For an input eigenvalue lambda of P_n^{T_S}, the output block is

\[
 (1-\lambda)\sigma+\lambda\Phi_K^{T_T}.                \tag{6}
\]

For lambda=0 it is sigma. For lambda=+/-1/d, positivity is equivalent to

\[
 (d-1)\sigma+\Phi_K^{T_T}\succeq0,\qquad
 (d+1)\sigma-\Phi_K^{T_T}\succeq0.                    \tag{7}
\]

We prove (7) for sigma_0. Adding the residual positive diagonal operator
in (3) preserves it because d>=1. This also avoids assuming that an
arbitrary positive addition commutes with the target.

### Cuts containing no recipients or all recipients

Here Phi_K^{T_T}=Phi_K. On the P_0 space sigma_0=aI, and Phi_K is a
rank-one projector. The only restrictive inequality in (7) is

\[
 (d+1)a\ge1,
\]

which holds because d>=H. On P_2 the target vanishes. Empty/full input
cuts are already covered by complete positivity of (4); they are not
assigned a fictitious negative eigenvalue.

### Cuts that split the recipients

Partial transpose on one recipient, or equivalently on its complement,
turns Phi_K into K diagonal entries 1/K on P_0 and disjoint two-by-two
off-diagonal blocks on a subspace of P_2. Each block has eigenvalues
+1/K and -1/K. Thus (7) follows from

\[
 (d+1)a\ge1/K,\qquad (d-1)b\ge1/K.                    \tag{8}
\]

The second is immediate from d>=C. For the first,

\[
 K(C+1)>C^2/4=2^{8n-2}\ge2^{5n+1}=2H\ge H+1,
\]

where n>=1. Therefore (C+1)/(H+1)>=1/K. All remaining output
coordinates have a nonnegative diagonal entry or zero. This proves
(7) on every cut and hence the simultaneous complete-PPT property (1).

## 4. The relaxed capacity is exactly four

The construction gives 4n-2 exact GHZ bits. To prove the matching upper
rate, choose a cut isolating recipient A. The input partial-transpose
trace norm is C=2^{4n}. A channel satisfying (1) contracts the trace norm
of Hermitian operators after partial transpose, so for its output omega,

\[
 \|\omega^{T_A}\|_1\le2^{4n}.
\]

The target satisfies ||Phi_K^{T_A}||_infinity=1/K. Therefore its squared
fidelity obeys

\[
 F=\operatorname{Tr}(\Phi_K^{T_A}\omega^{T_A})
 \le\frac{2^{4n}}K.                                  \tag{9}
\]

This proves a strong converse above rate four, while (4) attains rate
four with a constant two-bit loss and zero error. Thus

\[
 \boxed{G_{\mathrm{all\ cuts\ CP\!\! -PPT}}=4.}
\]

In contrast, the existing unrestricted-LOCC theorem in
`notes/advantage.tex`, Theorem `filter`, requires an unbounded logarithmic
loss to keep fidelity bounded away from zero. Our construction therefore
also distinguishes this PPT relaxation from actual LOCC at finite block
length. It does not imply a permanent LOCC rate gap: logarithmic loss
still vanishes per copy.

## 5. Relation to established PPT methods

The enlargement from LOCC to completely PPT-preserving operations is
standard. Ishizaka and Plenio study multipartite pure-state manipulation
and qualitative convertibility under PPT operations in
[quant-ph/0412193](https://arxiv.org/abs/quant-ph/0412193), Physical Review
A 71, 052303 (2005). Matthews and Winter give the explicit
Gamma-out/channel/Gamma-in complete-positivity definition and study
deterministic bipartite conversion in
[0801.4322](https://arxiv.org/abs/0801.4322), Physical Review A 78,
012317 (2008). The single-copy stochastic convertibility statements in
the former are different from the deterministic dimension-dependent
construction above.

The contribution claimed here is the explicit seven-site channel, its
simultaneous treatment of all helper and recipient cuts, and the resulting
proof-method limitation. A global priority claim for a general network
PPT-capacity theorem is not made. The proof is self-contained and does
not import an unverified all-parties-target network theorem.

## Reproducibility

Run `python3 research/seven-site-reliable-closure/coherent-frontier/ppt_relaxation_check.py`.
The checker uses integers and exact fractions. It enumerates all network
cuts, verifies the scalar Choi-block certificates for multiple n,
constructs the actual output partial transposes for small K, and checks
the input partial-transpose polynomial on a separate small Bell network.
The all-n inequalities and complete-positivity argument above are the
written proof. Finite tests alone are not substituted for them.
