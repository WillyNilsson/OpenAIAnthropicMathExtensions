# Seven-site continuation: an operational gap under terminal support restrictions

14 December 2026. Willy Nilsson directed the research. ChatGPT performed
the mathematical derivations, computations and technical work.

**The unrestricted reliable GHZ capacity remains between 23/6 and 4 bits
per source copy.** This continuation proves a permanent gap for an explicit
class of terminal operations, extends it to sparse coherent terminal maps,
strengthens the Shannon entropy theorem, and supplies exact counterexamples
to several proposed extensions. It does not claim an unrestricted gap or
a rate-four construction.

This directory continues the immutable checkpoint
[`84f2b766ac17c9eeccd3644b8f36d112448b6fb3`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/84f2b766ac17c9eeccd3644b8f36d112448b6fb3/research/seven-site-reliable-closure).
The original manuscript and all predecessor files remain unchanged.

## The operational result

Take n copies of the original seven-site network. Each terminal has two
ports of dimension D=4^n. Let K=2^ell be the fixed GHZ output dimension,
and let F be unconditional squared fidelity, with every outcome included.

If the complete refined Kraus matrix at each terminal has at most one
nonzero entry per row and per column, then

\[
\boxed{F\le\min\{1,2^{(47/12)n-\ell}\}.}
\]

These maps can select, reweight, phase and permute basis coordinates.
The restriction includes the complete branch, its corrections and all
discarded-register readouts. Helpers retain arbitrary quantum operations
and adaptive classical communication. Helper and terminal operations may
be interleaved. Thus every fixed rate above 47/12 has exponentially
vanishing fidelity in this class, including target sizes
K=2^(4n-o(n)). This is a fixed-output, probability-sensitive theorem.

The result extends to coherent terminal matrices with support degree
s_{T,d}, the maximum number of nonzero entries in any row or column.
With the source's auxiliary transcript probabilities u_d, put

\[
Q_n=\sum_d u_d(s_{A,d}s_{B,d}s_{C,d})^2.
\]

Then

\[
\boxed{F\le\min\left\{1,
 \frac{16}{3^{3/4}}Q_n^{1/4}2^{(47/12)n-\ell}\right\}.}
\]

In particular, Q_n=2^{o(n)} preserves the same permanent rate gap. A
uniform subexponential support-degree bound is sufficient. The condition
is on complete terminal maps, so a sequence of individually sparse gates
need not satisfy it. Arbitrary dense terminal operations remain outside
the resulting restricted ceiling.

A reliable rate-four construction would have to satisfy
Q_n>=2^(n/3-o(n)). If s_n uniformly bounds every terminal degree, it must
grow at least as 2^(n/18-o(n)). These are matrix-support requirements, not
gate-complexity or physical resource-cost lower bounds.

The proofs are in [OPERATIONAL_BRIDGE.md](OPERATIONAL_BRIDGE.md), Section
3.2, and [SPARSE_TERMINAL_EXTENSION.md](SPARSE_TERMINAL_EXTENSION.md).

## The sharp overlap estimate behind it

A pure helper branch has W-rank at most D and crossed L-rank at most chi.
For every monomial embedded GHZ_K comparison state Gamma,

\[
|\langle\phi,\Gamma\rangle|^2
 \le\frac{D^2}{K}\left(\frac\chi{D^2}\right)^{1/3}.
\]

The constant and exponent are sharp under the rank constraints. Explicit
Latin--split encodings attain equality and also have U,V,W ranks exactly
D. Adding the U and V rank bounds alone cannot improve this overlap
estimate. The attaining tensors are rank-feasible examples; their
realizability as a complete helper ensemble is not established.

The proof uses a clipped linear filter with a positivity argument that is
valid for monomial encodings. It does not use the unrestricted
rational-filter hypothesis refuted in the predecessor checkpoint.
The terminal transfer keeps both actual and auxiliary branch
normalizations. Its five-factor Holder step is the ingredient converting
the overlap estimate into unconditional fidelity.

## Stronger Shannon theorem and exact equality structure

For a locally encoded state

\[
\Psi=\sum_{s,t}\sqrt{p_{s,t}}\,a_{s,t}b_{s,t}c_{s,t},
\]

each local family is orthonormal. Only one family, for example B, must
have the form b_st=|s> tensor |u_t^(s)>, with orthogonal u vectors at each
s. A and C may contain arbitrary entangled codewords. Missing labels,
unequal probabilities and unequal port dimensions are allowed.

Let e_A be the mean entanglement within the A codewords. The theorem is

\[
S(L)+2S(W)\ge H(p)+S(B_q)+S(C_p)+e_A
 \ge3H(p)-\log\dim B_s-\log\dim C_r+e_A.
\]

For full uniform size K=D^2, this is S(L)+2S(W)>=4 log D+e_A.
Its slack is exactly a sum of four conditional mutual informations.
The complete identity, including the actual postmeasurement state and
the separate classical-label ensemble, is in
[ENTROPY_GENERAL.md](ENTROPY_GENERAL.md). The identity supplies both a
proof and an equality criterion. A general theorem with all three local
families arbitrary remains open.

## Exact counterexamples and their implications

The explicit full-size D=4, K=16 example has spectra

| Marginal | Nonzero eigenvalues |
|---|---|
| L | 1/4 twice; 1/16 eight times |
| W | 1/4 twice; 1/8 four times |

It obeys S(L)=3 and S(W)=5/2, exactly saturating the Shannon sum of eight
bits. Both spectra are nonflat. Every same-order Renyi replacement above
order one is therefore strictly smaller than eight, contradicting the
proposed strengthening. In particular,

\[
D^4\operatorname{Tr}\rho_L^2
 (\operatorname{Tr}\rho_W^2)^2=45/32>1.
\]

The construction extends to D=4^n with a defect proportional to n.
Fixed-error smoothing of both min entropies leaves an extensive defect.
This is a growing-dimensional sequence, so it does not contradict the
asymptotic equipartition theorem for copies of a fixed state.

Valid mixed-order inequalities remain available. All monomial encodings
obey S_(1/alpha)(L)+2 S_alpha(W)>=3 log K-2 log D for 1<=alpha<=2.
Arbitrary orthonormal quantum families obey the endpoint
S_(1/2)(L)+2 S_2(W)>=3 log K-2 log D and its integer-moment extensions.
The nonflat example saturates that asymmetric endpoint. Full details and
the sharp overlap construction are in
[ENTROPY_ADVERSARY.md](ENTROPY_ADVERSARY.md).

## Why a small entropy deficit does not justify the missing transfer

A normalized symmetric/antisymmetric measurement at one recipient can
lose at most one bit of total recipient entanglement while increasing
the crossed entropy by 2n+1+o(1). Both measurement operators are positive
projections. Even an arbitrary correction unitary at the measured
recipient leaves an increase of at least 2n.

This uses the symmetric/antisymmetric locking mechanism of Christandl
and Winter, [quant-ph/0501090](https://arxiv.org/abs/quant-ph/0501090),
Proposition 7 and Corollary 10. Our calculation realizes it in the
seven-site resource and computes the normalized branch spectra and
recipient entropy balance. Locking itself is established prior work.
The example's terminal state is a Bell triangle, whose capacity is only
three GHZ bits per original source copy, so it is not an improved
seven-site protocol. See the operational note, Sections 4 and 5.

The exact constrained-purification reformulation in the general entropy
note uses the definition of entanglement of purification from Terhal,
Horodecki, Leung and DiVincenzo,
[quant-ph/0202044](https://arxiv.org/abs/quant-ph/0202044).
Neither a general E_P>=I bound for separable states nor a general
E_P+E_F>=I bound is imported without proof.

## Verification and reproducibility

These are written mathematical proofs, independently read by separate AI
research agents, with exact finite certificates and floating-point
diagnostics. They have not been formalized in Lean, and these reviews are
not external human peer review. No formalization status in the main
repository is promoted by this checkpoint. The individual notes state
their operation classes and remaining proof obligations.

From the repository root:

```bash
python3 research/seven-site-reliable-closure/continuation/adversary_mode_sharing_check.py
python3 -m pip install -r research/seven-site-reliable-closure/continuation/requirements.txt
python3 research/seven-site-reliable-closure/continuation/entropy_one_control_check.py
python3 research/seven-site-reliable-closure/continuation/operational_bridge_check.py
python3 research/seven-site-reliable-closure/continuation/sparse_terminal_check.py
```

The standard-library exact checker validates ten entropy constructions and
five overlap-attainment cases, including all local orthogonality
conditions and the rational 45/32 violation. The entropy identity checker
tests 32 weighted/rectangular cases. The operational checker constructs
the normalized projection instrument and complete terminal instruments.
The sparse checker verifies a coherent eight-branch instrument and its
64-piece dephased expansion, distinct actual/auxiliary probabilities, and
five output-row truncation thresholds. CI reruns these bounded checks.

The recorded product-basis, Renyi and purification searches are retained
to document unsuccessful approaches. Their nonviolations prove no
general inequality. They are not rerun by CI. Reproducing those exploratory
optimizations also requires SciPy; the recorded local version was 1.17.0.

## Next mathematical target

The main unresolved issue is the action of unrestricted coherent terminal
maps on helper-feasible states. One route is a probability-sensitive
bound that also covers exponentially large terminal support. Another is
a complete dense collective protocol that approaches rate four, retaining
the separate helpers until its useful quantum correlations have been
exploited. Extending the Shannon theorem is a related finite-dimensional
target, but it does not alone settle that operational transfer.

The [handoff](HANDOFF.md) records the exact source baseline, verification
scope, coordination and the obligations for either conclusion.
