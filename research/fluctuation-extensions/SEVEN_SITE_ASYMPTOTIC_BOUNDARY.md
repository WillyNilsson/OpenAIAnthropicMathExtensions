# The seven-site network: rate, success probability and a sharper finite-block converse

13 December 2026. Research directed by Willy Nilsson; mathematical analysis, implementation and writing by ChatGPT. This note distinguishes consequences of established literature from refinements of the current manuscript. It does **not** solve the unrestricted reliable-capacity problem.

## 1. Precise resource and task

The recipients are A, B and C; r, s, p and q are separate trusted helpers. One copy has two Bell pairs on each of Ar, As, Bs, Bq, Cp, Cr and pq, and one Bell pair on each of ps, qr and rs. There are 17 Bell pairs in total. Classical discussion is public; arbitrary local quantum memory and operations are allowed. The reliable GHZ capacity is the supremum of rates ell_n/n for which an unconditional LOCC output approaches ell_n three-recipient GHZ bits with squared fidelity tending to one.

The source manuscript gives

\[
  \frac{23}{6}\le G_{\mathrm{LOCC}}\le4,
\]

the exact stabilizer capacity 23/6, and the classical separate-link key capacity 15/4. The unrestricted key and GHZ asymptotic rates coincide under its pure-source helper conversion theorem. It also proves that an exact full-size 4n-bit target has no positive-probability branch for any n. These source results are assumptions for the refinements below, not newly proved by this note. See the [immutable source manuscript](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ee2166da5ea0b7751098ba5e56123912395640e5/notes/advantage.tex), Sections “A crossed split” and “An unrestricted finite-block converse”.

The source's logarithmic converse has the form

\[
 F_n\le \min\left\{1,\frac{(\sqrt3+2)^2\,2^{4n-\ell_n}}
 {\sqrt{2\lfloor n/6\rfloor+1}}\right\}.
\]

It requires a deficit at least one-half log_2 n minus a constant to keep a fixed positive fidelity. It gives no rate gap: every deficit o(n) vanishes after division by n.

## 2. A decisive boundary for tensor-restriction methods

**Proposition 1.** If the success probability is only required to be positive, the asymptotic exact GHZ yield of this seven-site resource is four bits per copy. This is true even if all seven sites must initially receive the GHZ state.

**Proof.** The weighted graph has global edge connectivity four. The cut isolating A has weight four. For the reverse inequality, there are four edge-disjoint paths from A to every other vertex, counting each capacity-two edge as two parallel edges:

| Destination | Paths, with repetitions indicating parallel copies |
|---|---|
| B | AsB twice; ArqB; ArCpqB |
| C | ArC twice; AspC; AsBqpC |
| r | Ar twice; Asr; AsBqr |
| s | As twice; Ars; ArCps |
| p | ArCp twice; Asp; AsBqp |
| q | AsBq twice; Arq; ArCpq |

Every nontrivial cut with A on one side separates A from at least one such destination and hence crosses at least four edges. Vrana and Christandl's Theorem 1 states that a graph/hypergraph product of GHZ resources has asymptotic exact SLOCC GHZ yield equal to its minimum bipartite log-rank, or edge connectivity here. Their theorem therefore gives yield four across all seven sites. Measuring the four helper GHZ legs in the Fourier basis and correcting the reported phase leaves the same number of GHZ bits at A, B and C. Finally the A cut bounds even the three-recipient positive-probability yield by four. QED.

The cited theorem is established prior work: Péter Vrana and Matthias Christandl, *Entanglement distillation from Greenberger–Horne–Zeilinger shares*, Communications in Mathematical Physics 352 (2017), 621–627; [arXiv:1603.03964, Theorem 1](https://arxiv.org/html/1603.03964v2).

There is no contradiction with the full-size finite-block impossibility. For every fixed R<4, sufficiently large blocks admit an exact positive-probability target of rate R. This does not assert an exact 4n-bit target for any finite n.

**Consequence.** A converse that remains valid under arbitrary nonzero-probability tensor restrictions cannot prove a strict asymptotic rate upper bound below four for this resource. A reliable-LOCC gap proof must use probability, normalization, or another feature discarded by SLOCC. This rules out a method, not the possibility of a reliable rate gap.

### The ideal input also has no cut-information fluctuations

**Proposition 1b.** For any product of ideal Bell pairs on a graph, every cut's reduced state is maximally mixed on its support. If m_S is the number of crossing pairs and logarithms are base two, its supported surprisal is exactly m_S. Every centered cut surprisal annihilates the global pure input, so all cut variances and joint cut covariances vanish. This remains true on every tensor power.

**Proof.** Internal Bell pairs on the chosen side are pure. Every crossing Bell pair contributes one independent maximally mixed half. Thus the reduced state is an internal pure projector tensored with I/2^(m_S), and has only the nonzero eigenvalue 2^(-m_S). Its supported logarithm is constant. The same calculation applies simultaneously to each cut on the common global input vector. QED.

For this example, a criterion that adds only centered cut-fluctuation data to the existing cut entropies receives no extra information: those fluctuations are already zero. This does not invalidate fluctuation methods for non-flat or noisy resources, or a more detailed operator method. It explains why applying a Gaussian cut-fluctuation law alone cannot supply the missing permanent rate gap in this ideal Bell network.

## 3. Heralding has an explicit cost

The following is a consequence of the source manuscript's pointwise product comparison and normalized auxiliary transcript weights. It is not a new monotone construction.

**Proposition 2 (success probability versus output size).** Partition a Bell network into r groups, every group containing at least one intended recipient. Let m be the number of Bell pairs crossing the partition. Suppose a public success flag occurs with probability p, and, conditioned on success, the parties produce a K-symbol common secret key with total-variation error epsilon against a uniform key independent of the successful public transcript. Then

\[
 p(1-\epsilon)^r\le\frac{2^m}{K^{r-1}}.
\]

For a heralded GHZ target of dimension K with conditional average squared fidelity at least 1-eta, it follows that

\[
 p(1-\sqrt\eta)^r\le\frac{2^m}{K^{r-1}}.
\]

In particular, an exact heralded target satisfies p<=min(1,2^m/K^(r-1)).

**Proof.** On successful public transcripts d, use a(d,k) for the actual probability of transcript d and unanimous symbol k and p_d for the entire actual transcript probability, including disagreement events. Let Q_j(d,k) be the source manuscript's auxiliary local-group weights, Q_j(d)=sum_k Q_j(d,k), and q(d)=product_j Q_j(d). The pointwise comparison is a(d,k)<=2^m product_j Q_j(d,k), and the complete protocol has sum_d q(d)=1. It is essential to retain the protocol's failure branches in this normalization.

If epsilon is the actual conditional error, the conditional overlap is

\[
 p(1-\epsilon)=\sum_{d\in\mathrm{success},k}
       \min\{a(d,k),p_d/K\}.
\]

If epsilon is merely an upper bound on the error, replace this equality by a less-than-or-equal sign; the conclusion is unchanged.

Use min(u,v)<=u^(1/r)v^((r-1)/r), apply the pointwise product inequality, then Holder over k and over successful d. This gives

\[
\begin{aligned}
p(1-\epsilon)
&\le 2^{m/r}K^{-(r-1)/r}
 \sum_{d\in\mathrm{success}}q(d)^{1/r}p_d^{(r-1)/r}\\
&\le 2^{m/r}K^{-(r-1)/r}p^{(r-1)/r}.
\end{aligned}
\]

Raising to power r gives the key inequality for p>0; p=0 is immediate. Measuring a conditional approximate GHZ output gives epsilon<=sqrt(eta), by trace-distance contractivity and the pure-target fidelity bound. QED.

**Corollary 2a.** Any all-seven-recipient heralded exact GHZ protocol producing ell_n=4n-o(n) bits has

\[
       p_n\le2^{17n-6\ell_n}=2^{-7n+o(n)}.
\]

The same leading exponent bound holds when its conditional error tends to zero. This applies to the all-seven-recipient route used in Proposition 1. That route is necessarily exponentially rare. It does **not** bound every protocol that targets only A, B and C.

**Corollary 2b.** For every fixed R<4 there exist finite constants c_R and n_R and exact heralded three-recipient protocols at rate asymptotically at least R with p_n>=2^(-c_R n) for n>=n_R. To see this, choose one finite SLOCC block with yield exceeding R and nonzero success probability p_0, repeat the block independently, and accept only when all blocks succeed. Unused copies are discarded. The constants need not stay bounded as R increases to four. Neither this bound nor Vrana–Christandl's theorem supplies a useful nonvanishing success probability at rate four.

For the original three-recipient task, the source network has min two-group crossing weight 4n and min three-group crossing weight 8n. The partition success bound above therefore has no positive linear exponent below rate four. New structure is needed to improve the reliable-rate ceiling.

## 4. A sharper unrestricted finite-block filter bound

This refinement keeps the exact polynomial coefficient norm and optimizes the terminal truncation parameter in the source proof. It makes the numerical converse substantially stronger while preserving its logarithmic character.

Use the source's general crossed parameters b,w, with Delta=3b-w>=0, M=2^(4b), target K<=M, and xi=M/K. For every integer t>=1 set q=2t+1 and

\[
 c_t=\frac{\sinh(q\operatorname{arsinh}1)}q-1,
 \qquad
 a_t(\Delta)=\frac1q+2^{-\Delta/2}c_t.
\]

**Proposition 3.** Under the source manuscript's arbitrary public LOCC model, the unconditional GHZ squared fidelity obeys

\[
 F\le\min\left\{1,\inf_{t\ge1}
       \frac{16}{3^{3/4}}\,\xi\sqrt{a_t(\Delta)}\right\}.
\]

The same right-hand side bounds (pi/4)^4(1-epsilon)^2 for the source's private-key overlap, through its four-helper key-to-GHZ fidelity conversion.

**Proof.** The source uses

\[
 g_t(x)=\frac{1}{q}\sum_{j=0}^t(-1)^j\binom q{2j+1}
                   x^j(1-x)^{t-j}.
\]

It has g_t(0)=1 and sqrt(x)|g_t(x)|<=1/q on [0,1]. Its t roots are sin^2(j pi/q), j=1,...,t. Therefore its coefficients alternate in sign. The absolute coefficient sum of 1-g_t is exactly g_t(-1)-1. Substituting x=-1 in the sine identity gives

\[
       g_t(-1)-1=\frac{\sinh(q\operatorname{arsinh}1)}q-1=c_t.
\]

In the source notation, the W-cut projection estimate consequently remains sqrt(xi)/q, and the complementary L/R-cut estimate is sqrt(xi)2^(-Delta/2)c_t. Thus, for every normalized helper branch phi and every isometrically embedded K-dimensional GHZ vector Gamma,

\[
             |\langle\phi,\Gamma\rangle|
                     \le\sqrt\xi\,a_t(\Delta).
\]

This also holds for a product of local contractions, by the source's convex-isometry argument. Its terminal singular-value truncation therefore gives, for every alpha>0,

\[
     \sqrt F\le\frac{\sqrt3}{\alpha}
                   +\alpha^3\xi^2a_t(\Delta).
\]

The minimum occurs at alpha^4=1/(sqrt(3)xi^2 a_t). Squaring the resulting value gives the stated factor 16/3^(3/4). QED.

### Numerical comparison at the full cut target

Here w=2b, Delta=b, xi=1. Values above one are vacuous and should be clipped at one in application.

| Copies b | Previous fidelity bound | Refined fidelity bound | Refined t |
|---:|---:|---:|---:|
| 100 | 2.424589 | 1.190610 | 18 |
| 138 | 2.031637 | 0.996602 | 25 |
| 582 | 0.997419 | 0.470706 | 111 |
| 600 | 0.982420 | 0.463313 | 115 |
| 1,000 | 0.763261 | 0.357170 | 193 |
| 10,000 | 0.241256 | 0.112073 | 1,961 |

The refined finite-size inequality becomes nontrivial at Delta=138, compared with Delta=582 for the displayed source bound. Exact perfect output at the full cut was already impossible for every Delta>0; this table concerns approximate delivery.

Taking t=(log 2)/(4 arsinh 1) Delta - O(log Delta), with a sufficiently large logarithmic subtraction, gives

\[
 a_t(\Delta)=\frac{2\operatorname{arsinh}1}{\log2}
                    \frac{1+o(1)}{\Delta}.
\]

Consequently one may take asymptotic coefficient

\[
 F\le(11.19\ldots+o(1))\,\frac{\xi}{\sqrt\Delta},
\]

compared with the source coefficient (sqrt(3)+2)^2 sqrt(3)=24.12... . Fixed F>=f_0>0 still implies only

\[
 4n-\ell_n\ge\tfrac12\log_2 n
               +\log_2 f_0-\log_2(11.19\ldots)+o(1).
\]

This remains a sublinear deficit and is not evidence that the actual capacity is below four.

## 5. What this investigation resolves and leaves open

1. The permanent-gap problem is specifically a normalized, reliable LOCC problem. The corresponding nonzero-success asymptotic restriction problem has answer four by established mathematics.
2. The natural all-seven-recipient SLOCC construction cannot be converted into a reliable three-recipient construction by simply repeating until success at no resource cost: its success probability at rate four is at most 2^(-7n+o(n)).
3. The current finite-block LOCC converse can be strengthened quantitatively, with explicit reliability and heralding tradeoffs, but its leading deficit remains logarithmic.
4. No proof here gives a strict unrestricted capacity ceiling below four, and no reliable protocol here approaches four. The certified interval remains [23/6,4]. In particular the interval (23/6,4) still requires either non-stabilizer coding or a new probability-sensitive converse.

The next mathematical target is an asymptotically continuous LOCC monotone normalized to one on a three-party GHZ bit and valued below four on the graph resource, or a protocol whose success/error can be controlled while its rate tends to four. A rank obstruction alone cannot supply the former because Proposition 1 rules out any strict asymptotic bound valid under all nonzero-probability restrictions.

## Verification scope

`verify_seven_site.py` checks all 63 cuts up to complement, verifies the explicit edge-disjoint path certificates, verifies exact polynomial coefficients for degrees through 40, computes the finite-block table, and records the graph and formulas. These are diagnostics of the displayed arguments. Proposition 1 depends on the cited established theorem; Propositions 2 and 3 depend on the indicated source-manuscript lemmas. They are complete written deductions, not newly Lean-formalized physical theorems. No claim of novel priority is made.
