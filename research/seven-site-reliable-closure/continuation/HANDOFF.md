# Seven-site entropy continuation handoff

## Source and integration boundary

- Parent checkpoint: 84f2b766ac17c9eeccd3644b8f36d112448b6fb3.
- Continuation branch: research/2026-12-14-seven-site-entropy.
- Intended review base: research/seven-site-reliable-20261214.
- Task reservation: research/tasks/2026-12-14-seven-site-entropy.json.
- Manuscript: notes/advantage.tex, unchanged from the parent and from main
  at 5c0745ad5bb87f0836fdc06f8fc49cc21ed2c511.
- Governance inspected: supervisor/2026-12-14-portfolio-audit at
  80367c69836992b2e616154f4778ac56b7e4b88c.

The supervisor contribution instructions, portfolio, relevant formalization
queue, advantage claim records and review history were inspected. A fetched
coordination preflight found no open remote reservation. The newer branch
naming convention is used without renaming or editing any other branch.
The original checkpoint is kept as an immutable predecessor. Only this
continuation directory, its task record and its separate CI workflow are
new. This is a research continuation, not a new paper admission or a
modification of an existing published edition.

The review branch deliberately targets the earlier seven-site checkpoint.
Integration into current main should be performed by its integration owner,
with any shared dashboards/registries regenerated once. Do not merge an old
working manuscript snapshot over newer unrelated main-branch research.

## Exact claim status

| Claim | Status and scope |
|---|---|
| Unrestricted reliable seven-site GHZ capacity | Open; 23/6 <= G <= 4. |
| Partial-monomial terminal converse | Written proof; F <= 2^((47/12)n-ell); all actual outcomes included; helpers arbitrary. |
| Sparse coherent terminal converse | Written proof; same ceiling if the auxiliary weighted degree moment Q_n is subexponential. |
| One-controlled entropy theorem | Written proof with arbitrary A/C orthonormal families, weights, missing labels and rectangular dimensions; exact four-CMI decomposition. |
| Monomial helper overlap | Sharp constant-one bound; attaining examples also obey all three pair-rank bounds. |
| Same-order Renyi law alpha>1 | Refuted by actual full-size codeword families, already D=4. |
| Same-order smoothed min-entropy law | Refuted for the stated fixed normalized smoothing error and growing-dimensional family. |
| Recipient-entropy-loss-only transfer | Refuted by a normalized positive-filter instrument, attributed to the known locking mechanism. |
| General coherent Shannon inequality | Open; constrained-purification reformulation recorded. |
| New full Lean certification | None; do not infer it from exact arithmetic or numerical diagnostics. |

The support restriction concerns the complete terminal Kraus matrices,
including corrections and discarded-register readouts. Sparse individual
gates do not imply sparse complete branches. Actual p and replacement u
probabilities remain distinct in every proof. The sparse moment is
u-weighted; an uncontrolled rare branch can affect it.

## Verification performed in this pass

Root reran all four bounded checkers successfully. Separate agents reviewed
the one-controlled entropy proof, the four-CMI identity, interpolation,
smooth-min obstruction, sharp filter optimization, direct Holder transfer
and sparse row-truncation extension. The latter also has a separate
dephased-completeness proof of its subexponential-degree consequence.

The exact certificate checks actual local basis injections and complete
crossed support blocks with integers and rational arithmetic. Numerical
checks construct complex state vectors, partial traces and complete
instruments; they support implementation and sign checks and are not
proofs of universal claims. Search nonviolations are retained only as
exploratory history. No additional generic random scan is needed to
reconfirm the counterexamples.

The new CI workflow checks predecessor and continuation hashes, runs the
exact certificate and reruns the three numerical diagnostic scripts.
Existing Lean sources and manuscripts are unchanged, so no new full-repo
Lean/kernel claim is made. The exact publication commit and CI outcome
are to be recorded in the PR and delivery receipt, outside the immutable
payload, after those operations finish.

## Primary-source comparisons checked

1. Terhal, Horodecki, Leung and DiVincenzo (2002),
   https://arxiv.org/abs/quant-ph/0202044: definition of E_P, half-quantum-MI
   and classical-MI lower bounds, and the orthogonal shared-label example.
   A broader separable-state assertion in later literature is not assumed.
2. Christandl and Winter (2005),
   https://arxiv.org/abs/quant-ph/0501090, Proposition 7 and Corollary 10:
   symmetric/antisymmetric E_P and locking. The mechanism is prior art;
   this pass gives its network realization and explicit entropy balance.
3. Bennett et al. (1999), https://arxiv.org/abs/quant-ph/9804053:
   noncontrolled complete product bases motivate the bounded domino search.
4. Ishihara, Roga and Takeoka, https://arxiv.org/abs/2611.38674,
   Theorem 8, and Shekhar and Elkouss, https://arxiv.org/abs/2611.37558,
   Theorem 6.3: triangle/pure-edge capacity. The primary statements confirm
   that the explicit triangle staging cannot improve the seven-site rate.

This comparison establishes the stated dependencies and prevents treating
locking as a new phenomenon. It is not a comprehensive global novelty or
priority certification for every inequality in the continuation.

## Bounded next tasks

**Unrestricted converse.** Bound the actual total fixed-target fidelity
through dense coherent terminal maps. The matrix-support bound becomes
uninformative when Q_n is exponentially large enough. A valid next lemma
must use additional helper compatibility or normalized map structure;
the false uniform rational-filter hypothesis cannot be used. The existing
entropy-cone relaxation and U/V/W rank constraints have explicit boundary
certificates, so rerunning them unchanged will not close this step.

**General Shannon theorem.** Remove the remaining controlled family.
The exact reformulation is a lower bound on constrained entanglement of
purification for the specific crossed states produced by two orthogonal
codeword families. General mixed states or arbitrary purifier dimensions
are different problems. A proof of this theorem still needs a separate
operational transfer before changing the network-capacity interval.

**Constructive route.** Explore dense collective operations before the
helpers are disconnected into the Bell triangle. A candidate must provide
one complete normalized instrument, an explicit fixed-size output decoder
for every announced outcome, and unconditional fidelity tending to one.
A selected nonzero SLOCC branch or a small entropy/transcript cost does not
establish a reliable rate.

**Formalization.** If the supervisor prioritizes these results, first
formalize an actual finite quantum state/instrument interface and the
probability-sensitive transfer. A scalar inequality whose hypotheses
assume the missing operational facts is only a component. Keep the written
entropy and operator-analytic dependencies visible until composed.
