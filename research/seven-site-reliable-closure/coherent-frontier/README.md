# Seven-site coherent frontier: where an improvement must enter

14 December 2026. Research directed and orchestrated by Willy Nilsson.
ChatGPT performed the mathematical, computational and technical work.

**The unrestricted reliable GHZ capacity remains open:**

\[
                 \frac{23}{6}\le G_{\rm LOCC}\le4.
\]

This continuation establishes a larger class whose capacity is exactly
23/6, and proves that two proposed converse strategies cannot close the
unrestricted interval. It also gives an analytic entropy estimate for
one coherent family. These are written mathematical results, checked by
separate AI agents and supported by reproducible finite certificates.
They have not been formalized in Lean or independently reviewed by a
human expert in this pass.

## 1. Arbitrary decoding after stabilizer preparation still has rate 23/6

Suppose all seven laboratories perform adaptive stabilizer operations
until the four helpers have been eliminated. The three recipients may
then perform arbitrary local quantum operations with classical
communication, including non-Clifford operations and joint processing
across all copies. The reliable GHZ capacity of this entire class is
exactly 23/6. Its exact whole-bit yield on n source copies is
\(\lfloor23n/6\rfloor\).

Here a stabilizer operation means local Clifford unitaries, Pauli
measurements, stabilizer ancillas, discarding and classical
communication. The stabilizer stage can interleave actions at all seven
sites. There is no requirement that only helpers act in that stage.
The arbitrary decoder begins after the helpers' quantum systems have
been eliminated.

For fixed \(\ell\)-bit output with unconditional squared fidelity
\(1-\epsilon\), the proof gives the explicit bound

\[
 (1-\sqrt\epsilon-\epsilon/2)\ell
 \le\lfloor23n/6\rfloor+\frac12+
       h_2(\sqrt\epsilon)+\frac12h_2(\epsilon),
 \qquad 0\le\epsilon\le\frac14.
\]

Vanishing error gives the rate ceiling. At zero error, integrality of
\(\ell\) gives the exact whole-bit ceiling. This is a reliable-capacity
converse, without a claim of exponential fidelity decay for this
enlarged operation class.

The proof uses the pure tripartite state functional

\[
 \mathcal C(\psi)=
 \min\left\{S(A),S(B),S(C),
 \frac{S(A)+S(B)-E_R^\infty(A:B)}2\right\}.
\]

It is nonincreasing on average under recipient LOCC. The required
relative-entropy loss inequality comes from
[Brandão, Christandl and Yard, Lemma 1, equation (35)](https://arxiv.org/abs/1010.1750v5).
For a pure three-party qubit stabilizer state, the
[Bravyi–Fattal–Gottesman normal form](https://arxiv.org/abs/quant-ph/0504208)
reduces the state by local Clifford operations to

\[
 {\rm GHZ}^{g}\otimes\Phi_{AB}^{a}
                   \otimes\Phi_{AC}^{b}\otimes\Phi_{BC}^{c}.
\]

On this state the functional is the half-integer

\[
 g+\min\{a+b,a+c,b+c,(a+b+c)/2\}.
\]

Its integer part is attainable by a Clifford protocol pairing Bell
edges into three-party trees. If any stabilizer preparation branch had
a larger integer part than the source's known stabilizer optimum,
that branch followed by this extraction would contradict the source's
positive-branch theorem. This gives a uniform branch bound. Average
monotonicity and entropy continuity then handle arbitrary recipient
decoding and the actual probabilities of every outcome.

The argument also gives a generic transfer theorem for any pure qubit
stabilizer resource with exactly three recipients and any number of
helpers. It does not depend on the helpers being disconnected first
in the original chronological schedule.

**Operational implication:** an improvement above 23/6 must use
nonstabilizer processing before the helpers are eliminated into a
tripartite stabilizer resource. Such processing could occur at helpers,
at recipients while helpers still participate, or both. The theorem
does not identify a protocol that achieves an improvement.

The complete argument and literature dependencies are in
[operational_constructive_frontier.md](operational_constructive_frontier.md).

### A concrete instance and a normalized implementation

The existing six-copy construction prepares, after helper measurements,

\[
 \Omega={\rm GHZ}^{20}\otimes
          \Phi_{AB}^{2}\otimes\Phi_{AC}^{2}\otimes\Phi_{BC}^{2}.
\]

Each recipient has entropy 24, while \(\mathcal C(\Omega)=23\).
Three recipient fusion measurements produce 23 GHZ bits exactly.
Even arbitrary collective recipient processing across many such
blocks cannot exceed 23 per block.

The complete implementation consumes all 102 source Bell pairs and
has 144 helper measurement bits followed by three recipient fusion
bits. Its \(2^{147}\) complete records are equiprobable, each with
actual probability \(p_j=2^{-147}\), and every corrected output is
the same 23-bit GHZ state. The auxiliary replacement-input
probabilities also equal \(u_j=2^{-147}\) for this construction.
This equality is derived for this protocol and is not assumed for
arbitrary protocols.

All complete recipient Kraus matrices in this implementation are
partial monomial. It therefore supplies the previously missing
constructive lower-bound membership for the restricted terminal class:

\[
 \frac{23}{6}\le G_{\rm partial\ monomial}\le\frac{47}{12}.
\]

The upper endpoint comes from the preceding continuation and is not
claimed achievable. That class allows arbitrary helper operations
and differs from the stabilizer-preparation class considered above.
Neither class should be silently substituted for the unrestricted
problem.

The earlier partial-monomial and sparse-terminal converses also survive
independent changes of basis within each physical incoming port,
including collective unitaries across copies within a port. These
unitaries preserve all relevant helper Schmidt ranks when absorbed into
the helper vector. A general joint basis change coupling a recipient's
two ports does not have this property.

## 2. Enforcing every completely-PPT cut still permits rate four

We construct a normalized channel on the actual seven-site source
which is completely PPT preserving across every laboratory cut and
produces exactly

\[
                         4n-2
\]

GHZ bits from n source copies, for every \(n\ge1\). Its relaxed
asymptotic capacity is exactly four, with a matching trace-norm
converse above rate four.

Completely PPT-preserving operations form a standard mathematical
enlargement of LOCC: partial transposition on the input and matching
output side of a cut leaves a completely positive channel. Here the
condition holds simultaneously for all cuts, including cuts isolating
only helpers. The constructed global channel is not asserted to be
LOCC or separable. It is not a distributed communication protocol.

The construction exploits the flat input spectra across every cut.
Let \(P_n\) be the input projector and \(\Phi_K\) the target projector,
with \(K=2^{4n-2}\). An explicit diagonal state \(\sigma\) makes

\[
 \Lambda_n(X)=\operatorname{Tr}(P_nX)\Phi_K+
                 \operatorname{Tr}((I-P_n)X)\sigma
\]

simultaneously completely PPT preserving. The actual input triggers
the first term with probability one. The two noise sectors and the
all-cut Choi positivity proof are given in
[PPT_RELAXATION.md](PPT_RELAXATION.md).

Consequently, a converse that replaces LOCC solely by this all-cut
PPT condition cannot prove a permanent rate gap. This statement remains
true even when the relaxation uses the exact input state and enforces
all cuts jointly.

This also clarifies the difference between finite and asymptotic loss.
Actual LOCC obeys the source's unbounded logarithmic finite-block loss;
the relaxed channel loses only two bits. Both losses vanish per copy.
The distinction does not settle whether actual LOCC approaches rate
four.

The general PPT framework and earlier conversion results are prior art:
[Ishizaka and Plenio](https://arxiv.org/abs/quant-ph/0412193) and
[Matthews and Winter](https://arxiv.org/abs/0801.4322).
The claim here is the explicit network construction and its consequence
for this proposed proof strategy. Global novelty of a broader network
capacity theorem has not been certified.

## 3. The spectral-filter obstruction requires a substantial dimension loss

The earlier continuation disproved a dimension-independent bound for
the rational filter \(f_\varepsilon(t)=t/(t+\varepsilon)\).
The new construction quantifies how much a proposed repair must lose.

Let \(a=1/2-1/p>0\), \(2<p\le\infty\), and let \(\mathcal M\) denote
the crossed flattening of the compatible target tensor. A uniform bound

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le C D^\delta\varepsilon^{-s}K^{-a},
 \qquad 0<\varepsilon\le1,
\]

with fixed finite \(s\), already requires \(\delta\ge a\) on full
targets \(D=4^n,\ K=D^2\). Thus a subpolynomial dimension correction
cannot rescue it.

Restricting to a shrinking but constant-factor range of filter values
does not give a sufficient repair. If a bound

\[
 \|\mathcal M[f_\varepsilon(T)\Gamma]\|_p
 \le C D^\eta K^{-a}
\]

holds for all compatible full targets throughout
\(D^{-\gamma}\le\varepsilon\le4D^{-\gamma}\), with
\(0<\gamma<1\) and \(\varepsilon\le1\), then
\(\eta\ge a(1+\gamma)\).
The helper-rank duality argument would require \(\eta<a/2\) for the
desired decay. These conditions are incompatible.

The proof constructs an exact compatible four-dimensional family whose
effective spectral generator reaches a Fourier phase. It then uses
Mellin continuation, fixed-state tensor powers and two explicit padding
families. The order of the limiting operations is specified in the
proof; a growing constant is removed only after its state and complex
parameter have been fixed.

This is a limitation on the stated norm estimates. It leaves open a
joint helper–target argument, a different filter, an estimate only at
one exact parameter without constant-factor robustness, and specially
restricted target families. It does not construct an operational
counterexample to a permanent gap.

The full proof, exact certificate and explicitly unproved possible
matching upper estimate are in
[adversary_dimensional_filter_obstruction.md](adversary_dimensional_filter_obstruction.md).
The proposed upper estimate remains a conjectural next target.

## 4. A coherent entropy family can be controlled analytically

For a split-GHZ seed acted on by physical partial swaps at all three
recipients, we compute the exact reduced spectra and prove

\[
 S(L)+2S(W)-4\log_2D\ge-\frac{2\log_2D}{D}.
\]

The estimate holds uniformly over the three angles, even if they
depend on D. Every fixed angle triple satisfies the exact desired
Shannon inequality for all sufficiently large D. This rules out an
extensive negative defect in this particular family as D grows.

It does not prove the unrestricted coherent Shannon inequality.
Tensor powers can leave the family, so the estimate is not a general
tensor-stable exclusion. The complete result and bounded exploratory
searches are in [entropy_frontier_report.md](entropy_frontier_report.md).

The searches covered 216 trajectories in symmetric families, 160 around
a nonflat equality state, and a 170-dimensional space of
rank-preserving tangent directions at one equality state. No robust
violation was found. Small negative numerical Hessian estimates shrink
with the differencing step and do not give counterexamples. These
nonviolations are reported only as exploratory evidence.

## Verification, reproducibility and remaining target

Root replayed three bounded exact-arithmetic certificates successfully:

1. All 63 network cuts, 2,775 exact scalar Choi inequalities, 504
   explicit small output-matrix blocks, and seven small input
   partial-transpose identities for the PPT construction.
2. Exact Gaussian-rational Cayley bases, Taylor coefficients, Fourier
   polynomial identities and crossed Gram spectrum for the filter
   obstruction.
3. Every helper outcome in the finite tree components, complete integer
   recipient fusion matrices, the full-block label decoder, and all
   source-resource and probability bookkeeping for the known protocol.

The partial-swap spectral formulas were additionally reproduced on 36
actual six-port states; the largest floating-point discrepancy was
\(2.23\times10^{-16}\). This is a numerical diagnostic for a written
algebraic proof. The broad searches are not rerun by CI.

From the repository root:

    python3 research/seven-site-reliable-closure/coherent-frontier/ppt_relaxation_check.py
    python3 research/seven-site-reliable-closure/coherent-frontier/adversary_fourier_generator_check.py
    python3 -m pip install -r research/seven-site-reliable-closure/continuation/requirements.txt
    python3 research/seven-site-reliable-closure/coherent-frontier/operational_protocol_check.py

The first two use the Python standard library. The protocol checker
uses pinned NumPy for integer incidence matrices. Optional entropy
searches additionally use SciPy; version details are in
[VERIFICATION.json](VERIFICATION.json).

The predecessor's full GitHub verification has now completed:
[run 49193091147](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49193091147)
passed offline replay, strict inherited Lean compilation, axiom audit,
fresh kernel replay, theorem-type matching, release hashes and fresh
PDF typesetting. Those checks concern the inherited project. They do
not formalize the new written arguments in this directory.

The next constructive target is a complete nonstabilizer preparation
before helper elimination, with a fixed-output distillation argument
above 23/6 and all outcomes included. The next converse must use
constraints beyond all-cut PPT feasibility and beyond the excluded
target-only filter norm estimates. The unrestricted reliable-capacity
interval and the general coherent Shannon question remain open.

See [HANDOFF.md](HANDOFF.md) for precise integration scope, source
dependencies and unresolved obligations.
