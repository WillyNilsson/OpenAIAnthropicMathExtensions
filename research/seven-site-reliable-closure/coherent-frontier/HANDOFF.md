# Coherent seven-site frontier handoff

## Identity and preservation

- Date: 14 December 2026.
- Parent checkpoint: bce48e44ea37fe35deba1d9dc43d1be719c1f52a.
- Research branch: research/2026-12-14-seven-site-coherent.
- Intended PR base: research/2026-12-14-seven-site-entropy.
- Existing paper key: advantage.
- Task record: research/tasks/2026-12-14-seven-site-coherent.json.
- Governance read from supervisor/2026-12-14-portfolio-audit at
  80367c69836992b2e616154f4778ac56b7e4b88c.
- Research direction and orchestration: Willy Nilsson.
- Mathematical derivations, computation, agent audits and publication
  work: ChatGPT.

All additions are confined to this directory, the new task record and
research summary, and the separate seven-site-coherent workflow. Both prior immutable
research payloads, manuscripts, Lean sources, shared registries and
generated paper files remain unchanged.

The fetched main update at c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0
now requires a short shared research summary. Its linked overview and
template at f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a were read through
GitHub, including the seven-site, conditional-information and finite
helper-instrument summaries. The new record is
research/briefs/2026-12-14-seven-site-coherent.json. Its final source
reference pins the proof-payload commit; a subsequent metadata commit
adds that reference without changing the proof bytes.

This is a continuation of an existing question, without a new paper
admission or a new certXiv scientific edition. A review PR against the
preceding research branch keeps the new diff isolated. The integration
owner should integrate source additions into current main and update
shared registries/dashboard records once. Do not copy this branch's
older whole-project snapshot over concurrent main-branch research.

## Established statements and precise limits

| Statement | Status |
|---|---|
| Unrestricted reliable seven-site GHZ capacity | Open, 23/6 <= G <= 4. |
| Adaptive all-site stabilizer preprocessing, helpers eliminated, then arbitrary terminal LOCC | Written proof: reliable capacity 23/6, exact whole-bit yield floor(23n/6). |
| Generic transfer for any pure qubit stabilizer input, three recipients, any number of helpers | Written proof: fixed-output approximate bound in terms of positive-branch stabilizer optimum kappa plus 1/2. |
| Known six-copy preparation | Exact resource GHZ^20 times two Bell pairs of each recipient-pair type; arbitrary terminal capacity 23. |
| Known construction's restricted-class membership | Complete partial-monomial terminal implementation; hence lower bound 23/6 in that class. |
| Partial-monomial capacity | Interval [23/6,47/12]; upper endpoint not claimed achievable. |
| Individual-port basis optimization | Previous support converses remain valid after branchwise independent port unitaries; general joint two-port changes excluded. |
| All-cut completely-PPT relaxation | Written proof: exact 4n-2 GHZ output and asymptotic capacity four. Not an LOCC construction. |
| Uniform rational-filter estimate | Necessary dimension exponent delta >= 1/2-1/p, including full targets only. |
| Constant-factor shrinking filter window | Necessary total exponent eta >= (1/2-1/p)(1+gamma), 0<gamma<1. |
| Matching upper filter estimate | Unproved conjectural target with a bounded numerical probe. |
| Three physical partial swaps | Exact spectra and entropy defect at least -2 log2(D)/D; each fixed triple satisfies the exact Shannon law for sufficiently large D. |
| General coherent Shannon inequality | Open; numerical nonviolations do not prove it. |
| New full Lean theorem or independent human review | None in this continuation. |

The operation classes in the first two restricted rows and in the
partial-monomial row are different. The latter permits arbitrary
helpers and restricts complete terminal matrices. The former permits
arbitrary terminal matrices after a stabilizer preparation. Do not
combine their assumptions or bounds without a separate argument.

The late-decoder result includes finite-round adaptive protocols and
limits of such protocols in fixed finite output dimension, by output
continuity. It uses actual outcome probabilities and a fixed output
target. Positive-probability arbitrary-LOCC postselection alone is not
covered by its reliable-output conclusion.

## Principal proof and source dependencies

### Stabilizer preprocessing plus arbitrary terminal decoding

The source manuscript is unchanged. Its Theorem pullback identifies
the positive-branch stabilizer conversion criterion; Theorem firstfail
gives kappa=floor(23n/6) for the present network. The new proof composes
each occurring stabilizer branch with the exact terminal Clifford
extraction on its tripartite normal form.

The primary external inputs are:

1. Bravyi, Fattal and Gottesman, quant-ph/0504208, Theorem 5: pure
   tripartite qubit stabilizer normal form after removal of local pure
   factors.
2. Brandão, Christandl and Yard, arXiv:1010.1750v5, Lemma 1, equation
   (35): regularized relative-entropy loss under discarding is bounded
   by the corresponding conditional mutual information.

The root and a separate agent checked the coherent double-outcome
dilation, the convexity direction, selective monotonicity of the
minimum, half-integer branch bound, integer triangle packing and
Fano-envelope averaging. The separate agent also directly read both
primary statements. No general additivity conjecture or FLAGS equality
for regularized relative entropy is assumed.

### All-cut PPT relaxation

The proof constructs a trace-preserving global measure-and-prepare
channel and verifies complete positivity after every corresponding
input/output partial transpose. The known seven-site cut minima are
also enumerated independently from the edge list.

PPT relaxations and pure-state conversion methods are established
background in Ishizaka–Plenio, quant-ph/0412193, and Matthews–Winter,
arXiv:0801.4322. The new claim is this explicit network channel and
the resulting proof-strategy limitation. The root and two agents
reviewed the argument. This is not a general priority certification.

### Quantitative filter obstruction

The new proof imports the integer-power crossed norm estimate and
the analytic setup of the earlier RATIONAL_FILTER_NO_GO note.
It supplies a new exact Fourier generator and quantifies the unavoidable
dimension exponent. Root and a separate agent reviewed the limiting
argument, Mellin representation, tensor-power order, clipped-filter
corollary and the two padding cases for the shrinking window.

The endpoint after the Fourier phase is used in the analytic
contradiction. It is not itself asserted to be a compatible GHZ
encoding or a realizable helper branch. Its overlap with the original
Latin state is too small to refute the actual helper-overlap bound.

### Entropy calculation and searches

The partial-swap report contains an algebraic spectrum derivation,
followed by bounded numerical checks on actual states. Broader
optimization results and local Hessian estimates are exploratory
records. The general entanglement-of-purification bridge is unproved.
No global minimum, tensor-stable entropy exclusion, or quantum
counterexample is inferred from these searches.

## Verification and release evidence

Root reran all three bounded exact certificates and the partial-swap
spectral diagnostic. The new workflow reruns only the bounded
certificates and checks the hashes of both predecessors and this
payload. The manuscript and Lean files are unchanged.

The predecessor's full workflow has completed successfully:
https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49193091147

It passed offline numerical replay, inherited Lean compilation,
standard-axiom audit, fresh kernel replay, theorem-type comparison,
release hashes and freshly typeset PDFs. Its PR description was updated
with this receipt. Those inherited checks do not certify new proofs
that have only been written in this continuation.

The exact new commit and its actual CI outcome belong in the PR and
delivery receipt after publication. They are intentionally not invented
inside a self-referential immutable payload.

## Remaining bounded research tasks

**Constructive capacity attack.** Change the preparation stage while
helper quantum systems are still available. A complete nonstabilizer
instrument may produce noisy GHZ blocks, but a useful candidate needs
a proved distillation rate above 23/6, a fixed output size and all
actual probabilities. Improving only the terminal decoder after a
stabilizer preparation is now excluded.

**Unrestricted converse.** Work with the helper tensor and coherent
terminal maps jointly. All-cut completely-PPT feasibility reaches rate
four, so that relaxation cannot certify a permanent gap. The precise
uniform target-only norm estimates excluded here also cannot supply
the required decay. A separately justified stronger operational
constraint or a direct normalized-protocol bound is still possible.

**Coherent entropy question.** A proof of the general Shannon law
must extend beyond the controlled family and the three-partial-swap
ansatz. It would still need an operational transfer to alter the
capacity interval. Random nonviolations are not an adequate completion
criterion.

**Optional mathematical endpoint.** The weighted T^(1/2) map inequality
in the adversarial note would match the necessary filter exponents.
It remains unproved and would clarify that analytic boundary without
itself delivering the physical rate gap.

**Formalization if prioritized.** The central unformalized work is the
finite quantum-instrument interface, the relative-entropy/CMI loss
application, the tripartite normal form and the complete operational
transfer. A Lean theorem assuming those conclusions would remain a
conditional component. Record imported theorem types and exact source
builds before upgrading status.
