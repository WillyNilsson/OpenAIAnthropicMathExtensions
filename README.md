# OpenAI Anthropic Math Extensions

**Research workstreams:** read [AGENTS.md](AGENTS.md) before editing and consult the [shared research overview](docs/RESEARCH_RADAR.md). Publish current work and completion summaries through isolated branches and PRs.

**Publication coordination:** the designated supervisor makes external scientific publication decisions across the portfolio. See the [policy](docs/PUBLICATION_POLICY.md), [methodology and AI contributions](docs/RESEARCH_METHODOLOGY.md), [cross-repository publication register](docs/PUBLICATION_REGISTER.md), and [current handoff](docs/SUPERVISOR_HANDOFF.md). Researchers should register significant results and new repositories even when the work stays in another project.

[![Research checks](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/verify.yml/badge.svg)](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/verify.yml) · [Theorem registry](docs/theorems.md) · [Numerical results](research/expected.json) · [Release manifest](papers/manifest.json) · [Reading list](docs/reading.md) · [Reviewer inputs](docs/referee.md)

Independent research directed by Willy Nilsson, with mathematical development, formalization, implementation and drafting by ChatGPT/Codex. This project is unaffiliated with the named labs and researchers. Our aim is to take a precise mathematical result, ask what it implies in another setting and build reusable proofs and tests. The papers credit the specific sources used. No priority claim or independent human review is implied.

## Start here

| Purpose | Current source of truth |
|---|---|
| Learn what other agents are doing and what can be reused | [Shared research overview: active work, short findings, failed approaches and requests](docs/RESEARCH_RADAR.md) |
| Find a paper and its central claims | [Portfolio and stable paper IDs](docs/PORTFOLIO.md) |
| Choose a valuable missing proof | [Prioritized formalization queue and remaining claims](docs/FORMALIZATION.md) |
| Start work without colliding with another thread | [Agent instructions](AGENTS.md), [contribution checklist](CONTRIBUTING.md) and [task reservations](research/tasks) |
| Check what Lean actually proves | [Compiled theorem types and axiom scope](docs/theorems.md) |
| Identify a previously submitted edition | [Immutable publication ledger](research/publications.json) and [release checklist](docs/RELEASE_CHECKLIST.md) |
| Find work across repositories and hand it to the supervisor | [Repository index](research/repositories.json), [publication register](docs/PUBLICATION_REGISTER.md) and [publication intake](research/publication-intake.json) |
| Inspect criticisms and current corrections | [Current supervisor integration](supervision/2026-12-14/rectangular-integration/INTEGRATION.md), [initial survey](supervision/2026-12-14/OVERVIEW.md) and [earlier editorial changes](supervision/2026-12-14/omega/EDITORIAL_REVIEW.md) |

The manuscripts below are working research editions. A newer working proof or PDF does not retroactively change the source submitted to a venue. Claim groups labelled `lean`, `partial`, `written` and `conditional` remain separate, and their counts are not percentages of a paper's mathematical completeness.

Before a new task, run `python3 tools/coordination.py preflight --fetch`. Before a PR, run `python3 tools/coordination.py check --base <full-base-commit>` and `python3 tools/coordination.py dashboard --check`, followed by the relevant proof and release gates below. The base comparison checks publication history; a plain `check` checks the current snapshot only. Reservations are advisory records; inspect current remote work before taking over a topic.

## Current research

### Positive tensors, noisy Bell formation and general PPT distillation

Three connected but separately proved research manuscripts have been integrated under [OAME-014–016](docs/PORTFOLIO.md). Their [source archive, proof boundaries and internal reviews](research/quantum-publication/README.md) preserve the complete preceding research package.

| Manuscript | Main proposed contribution | Formal and computational boundary |
|---|---|---|
| [Two tests at a time](papers/repetition.pdf) | Positive-operator Hilbert–Schmidt tensor multiplicativity, an exact even-copy law for real tests, memory and Werner-entropy consequences | Lean proves the actual finite two-copy separable Werner optimum and a conditional sequence-rigidity step; the tensor and asymptotic arguments remain written |
| [PPT formation of dephased Bell states](papers/bell-formation.pdf) | Vanishing-error formation curve, including exactly half a Bell pair at coherence 2/pi | Lean proves the finite operational optimum, actual tensor target, asymptotic Fourier-rate equivalence, complete mean-constrained cost identity and exponential strong converse in global trace distance and squared purification fidelity; the explicit curve and two sharper schedules remain written |
| [A matrix envelope for PPT distillation](papers/ppt-distillation.pdf) | A proposed computable characterization and fidelity exponent in fixed finite dimension | Lean proves the known finite Rains operational optimum for arbitrary input dimensions, including the rank-one maximum; the inverse, boost and asymptotic computability remain written |

These are working research editions with explicit candidate-novelty assessments. Internal AI review found no definite blocker in its examined arguments; independent human expert review remains outstanding. The finite theorem types, hypotheses and dependency boundaries are in the [generated registry](docs/theorems.md).

The [quantum completion handoff](research/quantum-completion/HANDOFF.md) records the new finite operational proofs, a smaller-overhead written filtering estimate, semantic and analytic reviews, further primary-literature comparisons and reproducible adversarial checks. It preserves the earlier editions and identifies the remaining analytic obligations for the supervisor.

The [Bell mean-cost continuation](research/bell-asymptotic-bridge/HANDOFF.md) closes a central asymptotic step: an arbitrary finite sign law with the correct mean suffices for product-target preparation at its normalized Fourier cost. The proof constructs actual filtered laws and allowed channels, covers every positive length and both deterministic endpoints, and proves the finite minima in the displayed variational formula are attained. Its [semantic and primary-literature review](research/bell-asymptotic-bridge/semantic-literature-review.md) records the exact scope and remaining potential-theory obligations. The two other Lean specialists retain their separate four-laboratory and repetition assignments.

The [Bell logarithmic-potential continuation](research/bell-log-potential/HANDOFF.md) formalizes the general analytic limit needed by the polynomial argument. From actual local ball-mass bounds, it derives an exact logarithmic tail estimate, finite normalization, moving-point upper limits including minus infinity, compact upper envelopes, uniform convergence on controlled sets, and the ordinary logarithm integral identity under its stated diameter bound. The actual chordal and polynomial-root representation, external sector and approximation theorems, obstacle construction and explicit cost evaluation remain separate written obligations.

### A Bell-pair conjecture for arbitrary helper dimension

[Section 8 of the graph paper](papers/graph.pdf) proves the conjecture stated by [Pollock, Wang and Chitambar on p. 8](https://arxiv.org/pdf/2010.11431#page=8). Two recipients each hold one qubit. A helper holds any purification. The maximum probability of one perfect Bell pair is **twice the smaller of the two least marginal eigenvalues**. The helper needs just one projective measurement. The proof uses four real equations to separate a Bell outcome whenever there are at least three remaining helper dimensions.

- [Lean statement in terms of actual eigenvectors](Extensions/HelperSpectrum.lean) and [full ensemble optimization](Extensions/HelperBasis.lean). A square isometry attains the bound. The comparison covers every finite pure ensemble with the same density matrix. The physical filter and the general LOCC upper bound have written proofs.
- [Sharp count](docs/theorems.md#claim-pwc). If both marginals are maximally mixed, every positive outcome can be Bell. Equal nonzero marginal eigenvalue gaps require one exception. Unequal gaps require two. These minima can all be attained while maximizing success.
- [Constructive checks](tools/test_assistance.py) include 453 complex-state measurements, 3,600 products in the feedback inequalities, and a negative control for the complex transpose.

**Why the last dimensions matter.** Take the diagonal two-qubit distribution (3, 4, 1, 0)/8. Asking for all 2ⁿ dimensions succeeds with probability (1/4)ⁿ. Drop a fraction 1/n and the nth root of success approaches 1/2. Dropping just one dimension leaves the limit at 1/4. The general two-qubit endpoints are one minus trace distance and root fidelity between the state and its spin flip. These are written results, valid even when the helpers merge.

### Entropy constraints and information fluctuations

[**A sharp spectral bound for conditional information fluctuations**](research/entropy-fluctuation-rigidity/README.md) connects entropy constraints to joint information fluctuations. It proves an optimal bound in terms of the full state's logarithmic condition number, compatible-state sharpness, and quantitative stability across a distributive lattice of quantum network cuts. Its general entropy-saturation principle includes singular states; the quantitative spectral bounds require faithfulness of the relevant state.

The [separate Lean project](research/entropy-fluctuation-rigidity/formal) includes its required quantum data-processing and strong-subadditivity proof sources. The [completed verification run](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795) rebuilt 110 project and vendored modules, recursively audited 1,197 declarations and completed a fresh kernel replay. The [claim registry](research/entropy-fluctuation-rigidity/formal/CLAIMS.json) identifies 61 principal declarations in 19 groups; the [verification record](research/entropy-fluctuation-rigidity/VERIFICATION.md) specifies their hypotheses and remaining manuscript-only scope.

### At any chosen group size, the relative gain can be arbitrarily large

For a three-by-three table, give weight 1 to the upper-left two-by-two corner and q to the other five cells, then normalize. With two copies and a full-size Bell target, one joint helper improves the success probability by exactly **(q + 1)/3** over separate helpers for every q ≥ 2. At q = 299 the factor is 100. Both probabilities are small. The example is a relative gain in exact success.

For every m ≥ 2 there is a strictly positive table where merging all m copies can beat every proper grouping by an arbitrarily large factor. [Lean checks the threshold dimensions, cut bound and feasible flows](Extensions/Grouping.lean). [The derivation in Section 8](papers/graph.pdf) uses the written full-rank conversion theorem. It also shows why the gain can disappear when the requested rank falls slightly.

### What a purifying helper can do

[**Graph entropy and entanglement of assistance**](papers/graph.pdf) gives a formula for the largest average entanglement obtainable from a classical joint distribution held in a pure quantum state with a helper. Regard each occupied cell as an edge between its row and column. Distribute a total budget of one among the rows and columns. A cell of combined price `x` costs `−log₂(x)` bits. The smallest mean cost is the entropy of the graph connecting **disjoint** edges.

Two numerical predictions in [DiVincenzo et al. (1998), Eq. 20 and Appendix A](https://arxiv.org/pdf/quant-ph/9803033#page=6) follow from the formula. For their uniform three-cell example the one-copy answer is **2/3 of a bit**. The two-copy optimum with one helper is **1.5506102952… bits**. The proof gives the upper bound as well as an optimal ensemble. The [Lean theorem](docs/theorems.md#claim-star-values) checks the symbolic entropy in [their Eq. 29](https://arxiv.org/pdf/quant-ph/9803033#page=10) against the optimum. The transcription was checked by reading the original. We make no priority claim.

- [Formal graph entropy equality](Extensions/StarGraph.lean) and [the price formula](Extensions/StarFactor.lean) for a probability table on any finite nonempty square, with [the domain of finite complex ensembles](Extensions/StarMeasure.lean) and [the two earlier examples](Extensions/StarExamples.lean). The formal expressions use natural logarithms. Divide by the natural logarithm of two for bits.
- [Concrete helper instruments](Extensions/HelperMeasurement.lean), [arbitrary-purification transport](Extensions/PurificationTransport.lean) and [matrix Kraus refinement](Extensions/InstrumentRefinement.lean) include zero-support outcomes, actual branch vectors, Born probabilities and exact density updates. [Schmidt representation](Extensions/SchmidtRepresentation.lean) and the [intrinsic entropy bridge](Extensions/SchmidtEntropy.lean) connect the attained finite helper optimum to actual branch densities, without supplied Schmidt data. [RectangularHelper](Extensions/RectangularHelper.lean) extends that optimum to arbitrary finite nonempty terminal alphabets through actual local isometries, zero-support restriction and equality of the complete score sets. Null completion outcomes are allowed. Adaptive LOCC, mixed-outcome objective comparisons and asymptotic protocols retain separate obligations; see the [rectangular scope correspondence](docs/formalization/RectangularHelper.md).
- [Price bounds](diagnostics/graph.py) for numerical work. For a table of nonnegative weights, `solve(table)` returns rational lower and upper bounds in bits. The interval stays valid without assuming convergence of the optimizer.
- The operational proofs show how the answer changes as each helper gains access to a larger block. One separate helper per copy gives the same rate as the single-copy formula even with adaptive LOCC. Grouping all copies at one helper gives the minimum terminal entropy.

### Identical marginals, different rates

In Section 6 the same three individual density matrices occur in three experiments. Every bipartition has the same spectrum. At three requested Bell pairs per copy, the following are the optimal values when a single helper holds all n copies. The last column changes the setup to **one separate helper per copy** and gives the reliable rate in bits per copy.

| Rows with two heavy neighbors | Exact success on n copies | Squared fidelity on one copy | Limiting squared fidelity | Separate-helper rate |
|:--|:--|--:|--:|--:|
| 0 | Tends to 1/2 | 93.3013% | 1/2 | 2.79248 |
| 2 | 2⁻ⁿ | 85.0689% | 4/9 | 2.65564 |
| 4 | Always zero | 72.8553% | 1/4 | 2.50000 |

The [finite checks](diagnostics/graph.py) include a sparse flow solver through four copies and rational bounds of width 10⁻¹¹ on the single-copy fidelities. [Lean checks the flow separation](Extensions/EdgeLaw.lean) at all positive lengths. A further family has an unbounded additive gap in the reliable rates as the alphabet grows. Its all-cut spectra still agree. These operational statements have written proofs.

### Which success curves can a quantum network produce?

The last theoretical section of [Reliability of entanglement distillation with many helpers](papers/assistance.pdf) works backwards from the shape of the curve. Ask how many bits below the leading rate to target, in units of √n, to hit a given probability of success. Label that probability by the standard normal percentile Φ(t), and write Q(t) for the corresponding quantile of the shortfall.

The proposed characterization in weak closure is that Q is nondecreasing and convex, with **Q(λt) ≤ λQ(t)** for all λ ≥ 1. For example, max(0, t + 1) is approximable and max(0, t − 1) is excluded. We take the limit in block length separately for each network before allowing the network to change. The theorem describes the curve at continuity points. Atoms need additional analysis.

The construction realizes any positive definite covariance on a chain of m minimizing cuts with m − 1 helpers. For a finite source, one straight stretch of the normal quantile on the positive side forces the whole law to be attainable with a single helper. Even for a single helper, however, some rank-one boundary data can only be approximated. The [Lean module](Extensions/Quantile.lean) checks the scalar shape criterion, pointwise closure and an arithmetic uniqueness step. The Gaussian and physical arguments are written proofs. The [finite diagnostics](diagnostics/assistance.py) exhaust all 73 nonempty closed cut families on three helpers.

### General pure states

[How reliably can helpers distill Bell pairs?](papers/assistance.pdf) The direct error rate for a general pure input with several separate helpers was left as a difficulty in [Vrana’s discussion](https://arxiv.org/pdf/2507.13778#page=29). Our proposed solution keeps each physical measurement local and uses a different hypothetical truncation for each cut. At the entropy threshold, even cuts whose operators fail to commute enter a joint Gaussian limit. For two W states with separate helpers the predicted limit is **8.04%**, compared with **50%** from each individual cut. The [exact counts](diagnostics/assistance.py) check the corresponding fluctuation events. The [operator tests](tools/test_assistance.py) are optional and use NumPy. Lean checks the [matrix concentration argument](Extensions/SignTrace.lean) and [one-helper spectral tail estimate](Extensions/CutStep.lean). The operational results have written proofs.

The helpers can use one sequence of simultaneous local basis measurements for the entire second-order profile. Above capacity, a decomposition by locally observed sectors gives both the exact-success and fidelity exponents for networks of independent pure pairs and triples, with a qualification at the largest rank. At the maximum nominal rate for two W states the fidelity exponent is about **0.13334**, while the exponent for exact success is about **1.16993**. A separate four-party example has a parity effect. For the target in Section 10, positive success occurs precisely at even block lengths from 188 onward.

The [many-group theorem](notes/assistance.tex) lets the number of copies per group and the number of separate helper groups diverge at arbitrary relative speeds. Alice and Bob can each act jointly across all groups. For one W path per helper, targeting the entropy rate gives a single-cut limit of one half. With m separate helpers the mth root of optimal success tends to **0.59650807028…**. The exponent is derived analytically. The numerical interval is checked by rational arithmetic.

Section 12 determines what information is missing at a discontinuity with exactly one flat minimizing cut. The optimal fidelity curve recovers a conditional probability distribution. In an example of flat dimension three, rounding the demand to a whole number of Bell pairs makes the limiting fidelity oscillate across an interval.

### Joint processing and conference keys

[The public certXiv version](https://certxiv.org/abs/certxiv:2612.00075/when-bell-pairs-beat-private-bits) has the same PDF as this repository. Its proof replay covers the formal results listed in the paper.

[When Bell pairs beat private bits](papers/advantage.pdf) studies conference keys with three recipients and any number of trusted helpers. The proposed sharp advantage is **12/11 in the limit**. No finite graph attains it. Joint measurements can approach it even when every qubit is measured before the public discussion. The comparison allows unlimited classical interaction and collective processing within each original link.

| Network | Bell pairs | Separate-link key rate | Joint key or GHZ bits | Ratio |
|:--|--:|--:|--:|--:|
| Six sites | 15 | 15/4 | 4 | 16/15 |
| 28 sites | 156 | 13 | 14 | 14/13 |
| 91 sites | 576 | 24 | 26 | 13/12 |

The six-site example addresses [Neumann and coauthors’ first question on page 7](https://arxiv.org/pdf/2605.18399#page=7). Its graph and cut values appeared in [Vazirani, Example 19.2](https://doi.org/10.1007/978-3-662-04565-7). The larger construction builds on [three-terminal rounding](https://arxiv.org/abs/cs/0205051). Each triangular face gets an alternating form. A shared edge needs only enough Bell pairs to implement the difference between adjacent forms. [Pebody’s constant-sum theorem](https://arxiv.org/abs/1608.05740) enters the proof that the grid assignment minimizes the continuous relaxation.

For arbitrary pure inputs with a fixed set of trusted helpers, the manuscript gives a protocol for converting an interactive key scheme into shared GHZ states at the same asymptotic rate. The equality holds separately for vanishing error and for exactly zero error. [Sun's all-recipient argument](https://arxiv.org/abs/2611.32886) uses the local key to erase records. For helpers without such a copy, random bases give a full-size fidelity bound. A different measurement gives an exact state from a perfect key at the cost of a number of bits logarithmic in the key length. A one-helper tetrahedral example shows why the equality of rates permits a finite loss.

The paper also identifies a limit of cut-based reasoning. In the crossed seven-site example, the partition bound allows four bits per copy. Even heralded exact success at that bound is impossible. The exact stabilizer GHZ rate there is **23/6**. Six copies produce 23 GHZ bits, and the best squared fidelity at the 24-bit target is one half. Run `python3 tools/simulate_grid.py --cross 6 12 --samples 18` with Stim to exercise the 342-qubit construction. With unrestricted LOCC, maintaining fixed positive fidelity or key overlap costs at least half the base-two logarithm of the number of copies, up to a constant. The unrestricted vanishing-error capacity of that graph remains open here.

* The [manuscript](notes/advantage.tex) gives a written proof. Its [reading record](reviews/advantage.md) identifies which revisions the two AI readers actually evaluated.
* [Lean](docs/theorems.md#claim-plane) checks the common lift through a symplectic plane, the [rounding arithmetic](Extensions/Mesh.lean), the [six-site amplitudes](Extensions/Circuit.lean) and [matching reconstruction](Extensions/Gap.lean). For the exact stabilizer test, Lean covers the [backward map on branches](Extensions/Lift.lean), [shortening](Extensions/Shorten.lean) and [restriction and overlap bounds](Extensions/Crossing.lean). The full physical reduction and the finite enumeration remain outside Lean.
* `python3 diagnostics/advantage.py` constructs the protocols and checks the dual witnesses for lattice denominators 2 through 14. After installing [Stim 1.16.0](https://pypi.org/project/stim/1.16.0/) optionally run `python3 tools/simulate_grid.py --size 6 --samples 42` for the 28-site circuit. No simulator is needed for the default tests.
* The command `python3 -m tools.test_crossed_ports` constructs the physical port spaces, checks the intermediate dimensions and exercises the restriction proof after shortening the target.
* The optional NumPy command `python3 tools/test_crossed_filter.py` tests complex tensor reshaping, the first operator bound and the helper example. It does not enter the proofs.
* For the separate whole-bit result `python3 tools/normaliz_check.py --exe /path/to/normaliz` reproduces both Hilbert bases independently of the standard-library computation.

## Two applications checked with their dependencies

| Conclusion | Source build and result |
|:--|:--|
| For every integer n ≥ 3 there is a pairwise-independent sampler on q symbols using two uniform seed symbols with n−1 ≤ q ≤ 7(n−1)/6. Outside n = 7 the upper bound improves to 23(n−1)/20. | [Prime-power and sampler proof](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49100120694) · [source](bridges/primes/CertifiedAlphabet.lean) |
| For every reduced rational coin, entropy and information variance are algebraically independent exactly outside the exceptional families. For every integer k ≥ 2 the capacity and dispersion of the Z-channel with a = 1/(k+1) are also algebraically independent. | [Logarithm, coin and optimized channel proofs](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49117855320) · [source](bridges/logarithms/CertifiedEntropy.lean) |

Both runs compiled the relevant upstream proofs and replayed our application modules against their compiled imports. The [audits](docs/theorems.md#separate-upstream-checks) list only the standard axioms. The portable project now proves the [constant factors](docs/theorems.md#claim-elementary) and [sharp case at seven](docs/theorems.md#claim-order-six) without an external prime estimate. The decreasing bound uses the separate prime build. The logarithm build supplies the input to the coin classification and [matrix-defined capacity and variance theorem](bridges/logarithms/Check.lean). It checks the source declaration for general logarithms as well. The general algebraic Z-channel classification remains a written conditional result.

## Read the notes

The [article files](papers/README.md) include complete TeX, PDFs, BibTeX, proposed certXiv metadata and AI contribution records for every paper. The links labeled TeX below lead to the editable source bodies.

| Note | Question | Materials |
|:--|:--|:--|
| 01 · [Tree entanglement costs beyond the entropy rate](papers/tree.pdf) | Can extra relays improve fidelity? Can identical edge spectra lead to different second-order costs? | [TeX](notes/tree.tex) · [Checks](diagnostics/tree.py) · [Reading record](reviews/tree.md) |
| 02 · [Tree packings and GHZ fidelity with up to two helpers](papers/relay.pdf) | How rapidly does fidelity fall above the rate allowed by a network with up to two optional relays? | [TeX](notes/relay.tex) · [Checks](diagnostics/relay.py) · [Reading record](reviews/relay.md) |
| 03 · [Packing trees when each resource offers a choice of pairs](papers/ports.pdf) | Can every ordinary terminal cut be satisfied one at a time, yet the joint packing still fail? | [TeX](notes/ports.tex) · [Lean](Extensions/Packing.lean) · [Checks](diagnostics/ports.py) · [Reading record](reviews/ports.md) |
| 04 · [Rank with unrestricted divisible errors](papers/rectangles.pdf) | Can large multiples of a modulus conceal a low-rank approximation? What changes if we allow a denominator? | [TeX](notes/rectangles.tex) · [Lean](Extensions/Rectangle.lean) · [Checks](diagnostics/rectangles.py) · [Reading record](reviews/rectangles.md) |
| 05 · [The alphabet cost of pairwise independence](papers/arrays.pdf) | How large an alphabet suffices to generate many pairwise independent samples from two symbols? | [TeX](notes/arrays.tex) · [Upstream proof build](bridges/primes) · [Checks](diagnostics/arrays.py) · [Reading record](reviews/arrays.md) |
| 06 · [Algebraic relations in binary information theory](papers/entropy.pdf) | When can entropy and variance satisfy a polynomial equation, and what happens to optimized channels? | [TeX](notes/entropy.tex) · [Lean](Extensions/Entropy.lean) · [Upstream proof build](bridges/logarithms) · [Checks](diagnostics/entropy.py) · [Reading record](reviews/entropy.md) |
| 07 · [Extremal information variance at fixed capacity](papers/dispersion.pdf) | How much can information fluctuate at fixed capacity, and what changes when the outputs are quantum states? | [TeX](notes/dispersion.tex) · [Lean](Extensions/Dispersion.lean) · [Checks](diagnostics/dispersion.py) · [Reading record](reviews/dispersion.md) |
| 08 · [Prescribing information variance at channel capacity](papers/laws.pdf) | Which distributions and variance intervals can one channel realize at capacity? | [TeX](notes/laws.tex) · [Lean](Extensions/Prescribe.lean) · [Checks](diagnostics/laws.py) |
| 09 · [Capacity and optimal output fields](papers/fields.pdf) | Can a rational channel have any specified algebraic optimal output probability? | [TeX](notes/fields.tex) · [Lean example](Extensions/Fields.lean) · [Checks](diagnostics/fields.py) |
| 10 · [Simultaneous tensor cuts through logarithmic order](papers/coherent.pdf) | How much can the common error across every cut save? | [TeX](notes/coherent.tex) · [Lean](Extensions/Windows.lean) · [Checks](diagnostics/coherent.py) |
| 11 · [When Bell pairs beat private bits](papers/advantage.pdf) | Can joint measurements make a longer conference key with trusted helpers? | [TeX](notes/advantage.tex) · [Lean](Extensions/Advantage.lean) · [Checks](diagnostics/advantage.py) |
| 12 · [Reliability of entanglement distillation with many helpers](papers/assistance.pdf) | How do tied minimum cuts change the probability of getting Bell pairs? | [TeX](notes/assistance.tex) · [Lean](Extensions/Assistance.lean) · [Checks](diagnostics/assistance.py) |
| 13 · [Graph entropy and entanglement of assistance](papers/graph.pdf) | Can a classical graph formula determine an optimum over all pure-state ensembles? | [TeX](notes/graph.tex) · [Lean](Extensions/StarGraph.lean) · [Checks](diagnostics/graph.py) |
| 14 · [Two tests at a time](papers/repetition.pdf) | Can a positive tensor theorem determine repeated separable acceptance from two copies? | [TeX](notes/repetition.tex) · [Finite quantum Lean theorem](Extensions/WernerQuantum.lean) · [Reading record](reviews/repetition.md) |
| 15 · [PPT formation of dephased Bell states](papers/bell-formation.pdf) | What is the vanishing-error cost, and when is it exactly half a Bell pair? | [TeX](notes/bell-formation.tex) · [Operational mean-cost Lean theorem](Extensions/BellMeanAttainment.lean) · [Checks](diagnostics/bell-formation.py) · [Reading record](reviews/bell-formation.md) |
| 16 · [A matrix envelope for PPT distillation](papers/ppt-distillation.pdf) | Can upper envelopes and a probability booster compute distillable entanglement in fixed finite dimension? | [TeX](notes/ppt-distillation.tex) · [Reading record](reviews/ppt-distillation.md) · [Formalization obligations](docs/FORMALIZATION.md) |

**When arithmetic corrections help.** In [the matrix paper](notes/rectangles.tex), the integral optimum is restored once the modulus reaches a sharp cutoff depending only on the rank budget and denominator. [The tensor companion](notes/coherent.tex) uses one common loss across cuts to derive a logarithmic cost correction. Its four-site example fails commutation at every root. The full spectral and asymptotic arguments are written proofs.

**An irrational output at a rational channel.** A question from [Fable’s reading](reviews/laws.md) led to a [nine-input example](Extensions/Fields.lean) with capacity log₂ 3 and a unique optimum. The [general construction](notes/fields.tex) prescribes the capacity, number field and individual optimal output entries. The small example has a full Lean proof. [CapacityZero](Extensions/CapacityZero.lean) additionally proves general finite-channel capacity attainment, uniqueness of the output at capacity, and the zero-capacity rational-output and zero-variance endpoint. The positive-capacity field construction is a written argument. See the [reading record](reviews/fields.md) for attribution and the [formal correspondence](docs/formalization/CapacityZero.md) for exact scope.

**Prescribing a variance interval.** [The eighth note](notes/laws.tex) has a [two-way Lean classification](Extensions/Endpoints.lean), including strictly positive rational channels. It estimates the number of letters needed for a family of wide variance intervals. [The article on matrices](notes/rectangles.tex) characterizes the limiting approximation sets for arbitrary real targets using the Hecke equidistribution theorem. Both size estimates and the matrix limit are written arguments.

[ChannelOptimality](Extensions/ChannelOptimality.lean) proves the actual row-divergence certificate and complete optimizer characterization at a positive output. [ChannelBoundary](Extensions/ChannelBoundary.lean) now derives positivity on every reachable column, completing the certificate for channels with zero transitions. [ChannelPolytope](Extensions/ChannelPolytope.lean) proves the exact finite rational-generator and likelihood-law converse when the channel and optimal output are rational; optimal priors may be real. [PositiveFloor](Extensions/PositiveFloor.lean) applies the classical Bennett moment envelope to the actual channel distribution. [PositiveFloorRealization](Extensions/PositiveFloorRealization.lean) now constructs rational-channel approximations to the bound at the prescribed capacity, and [PositiveFloorAttainment](Extensions/PositiveFloorAttainment.lean) characterizes exact attainment under the explicit active-row cutoff. These statements allow real optimal priors and require rational optimal output; they do not prove the separate positive-capacity field-prescription construction. See the [general-channel correspondence](docs/formalization/ChannelBoundary.md) and [attainment scope](docs/formalization/PositiveFloorAttainment.md).

**The integral matrix theorem.** For a zero-one matrix made of rectangles disjoint in both rows and columns, adding unrestricted multiples of an integer modulus does not improve the optimal squared error of a rank-constrained integer approximation. Lean checks the optimum for every largest-area selection, including ties and arbitrary input order, and the same Hamming formula over any field. See [the precise Lean statement](docs/theorems.md#claim-top). This extends a matrix question in OpenAI’s [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L518). The denominator bound and the joint limit are partly formalized. The written part gives an exact [Smith normal form test](docs/theorems.md#claim-smith-lift) for a low-rank lift and finds the sharp modulus threshold at corank one.

**A number-theory application.** The fifth note uses the same matrix theorem for coherent orthogonal arrays. An [elementary argument](Extensions/Elementary.lean) proves both constant factors directly. A [character sum](Extensions/Design.lean) proves the obstruction for general arrays, including [exact sizes at 7, 22 and 70](Extensions/Six.lean). A second route uses a precise Chebyshev estimate. A [separate build](bridges/primes) connects it to the compact Lean proof based on Levent Alpöge's work with Claude and to Andrew Sutherland's equivalence. There is also an independent written route to the uniform factor using Dusart's prime interval.

**A sharp comparison in information theory.** At fixed positive capacity, the seventh note derives different large-dimension variance bounds for classical channels and quantum ensembles. The written proof identifies the additive constants and constructs matching families. Lean checks the finite bound for balanced channels and key scalar inequalities. A separate numerical test reconstructs the quantum matrices directly.

**How far does the partition test go?** Take a finite list of resources, each of which can connect a single pair from its own list of vertices. Through all required vertices, the maximum number of disjoint trees is the minimum normalized crossing count rounded down if there are at most two optional vertices. Lean checks the [one-helper theorem](docs/theorems.md#claim-port-packing) and the [two-helper theorem](docs/theorems.md#claim-duo), down to the actual edge choices. At three helpers, an example from the secret-key literature has partition value 2 and fractional packing value 9/5. Both classical key agreement and quantum GHZ distribution can still achieve 2 by coding on this example. The [operational arguments](papers/relay.pdf) are written proofs.

The tree note gives a one-shot reduction, a joint Gaussian limit and a logarithmic correction under an additional commutation condition. The relay note connects a question posed in [2010](https://arxiv.org/abs/1008.1079) with recent results on [secret keys](https://arxiv.org/abs/2611.29616) and [GHZ distillation](https://arxiv.org/abs/2611.37558). These are research manuscripts with written proofs. Only the exact statements in the [Lean index](docs/theorems.md) have machine-checked proof status.

## Reproduce the results

For a read-only numerical replay in a clean checkout run `python3 -I -S -B verify.py`. The [certXiv instructions](certxiv.json) invoke the same script. It compares all computed results with the stored record and checks the corresponding TeX tables. No network, external Python packages, model key or write access is needed.

The top-level Lake project targets `Extensions`. Both `lake build` and `lake env leanchecker` target that library. The separate [entropy-fluctuation project](research/entropy-fluctuation-rigidity/README.md) has its own workflow, toolchain pins and claim registry. The [two optional source builds](bridges) use templates with distinct version pins. Their scripts create separate projects under `build/` and fetch the corresponding public sources. The default replay checks the portable implications. The external builds supply the hypotheses separately.

Use a clean Linux checkout with Git, curl, Bash, and Python 3.12.14. The workflow supplies a pinned Lean installer when needed, restores the locked Mathlib imports and rebuilds the project. It uses no third-party Python packages.

~~~sh
python3 -m unittest discover -s tests -v
bash tools/lean-ci.sh
python3 tools/diagnostics.py
python3 tools/evidence.py
python3 tools/papers.py --check
bash tools/pdf-ci.sh
~~~

* **Proofs.** The [build](.github/workflows/verify.yml) treats Lean warnings as errors, inspects the compiled declarations and replays the combined module and its imports in a fresh kernel environment. Only standard Lean axioms are admitted. No project object files are downloaded.
* **Diagnostics.** Independent algorithms check the examples and regenerate tables in memory. CI rejects differences from reviewed data. The graph test enumerates 107,658 labeled multigraphs with two through five terminals, both counting and forbidding a helper leaf. The two-helper test compares the predicted counts with explicit packings in 100,352 inventories, including resources with selectable pairs.
* **Registry.** Every authored public Lean theorem has one record. Missing or extra declarations, unregistered modules, cycles, and unsupported status upgrades fail the build. The compiled type defines the scope of each formal claim.
* **Manuscripts.** The generator combines the [common preamble](tools/preamble.tex), TeX bodies, current audited names, and claim metadata. CI checks the source and release hashes, compiles separate fresh PDFs with Tectonic, and checks the final logs. The OS and font bundle may affect binary PDF bytes. The release manifest attests the checked-in bytes. The workflow artifact contains the freshly generated copies and their own digests.
* **Literature monitoring.** [Search arXiv, OpenAlex and Crossref](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/literature.yml) from the configured public topics. The [reading notes](docs/reading.md) distinguish search matches and sources used in the arguments.
* **Second reading.** The [paired reviewer inputs](docs/referee.md) use a separate manual dispatch. The workflow can call Fable. Astra is run locally against the same public input digest. Model feedback has no route to a verified status.

For a reviewed change, use `python3 tools/diagnostics.py --update` only after inspecting the changed numbers. Run `python3 tools/evidence.py --update` after the proof build to refresh the index. Assemble with `python3 tools/papers.py`, typeset and inspect the pages, then use `python3 tools/papers.py --publish` to update the same current PDFs and manifest. These commands do not push changes.
