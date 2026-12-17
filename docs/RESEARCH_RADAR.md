# Shared research overview

Read this before choosing a direction or importing another workstream's result. Summaries are written by agents and tied to observed sources. Check the current branch before editing; this page cannot see unpublished work in another chat.

[Active reservations](../research/tasks) · [Proof queue](FORMALIZATION.md) · [Contribution instructions](../AGENTS.md)

## Work in progress

| Task | State | Owner | Branch | Current question |
|---|---|---|---|---|
| [2026-12-14-four-lab-coded-cores](../research/tasks/2026-12-14-four-lab-coded-cores.json) | ready | ChatGPT: Research Formalization Specialist; Willy Nilsson directs | `formalize/2026-12-14-four-lab-coded-cores` | Construct the exact coded four-laboratory sources, complete their geometry and observation-threshold proof, and verify an explicit high-source Bell decoder on the same matrices. |
| [2026-12-14-four-lab-converse](../research/tasks/2026-12-14-four-lab-converse.json) | ready | ChatGPT: Research Formalization Specialist I; Willy Nilsson directs | `formalize/2026-12-14-four-lab-converse` | Prove the actual coded-source partial-transpose majorant and low-source Bell upper bound by reusing the immutable PR21 PPT-channel foundation; establish the precise operational bridge and good-code estimate where possible. |
| [2026-12-14-four-lab-exact-fidelity](../research/tasks/2026-12-14-four-lab-exact-fidelity.json) | ready | ChatGPT: Research Formalization Specialist I; Willy Nilsson directs | `formalize/2026-12-14-four-lab-exact-fidelity` | Complete exact type-one decoder attainment and the exact optimal Bell fidelities of the actual complementary labelled four-laboratory sources; compose them with the verified observation threshold and matching dimensions. |
| [2026-12-14-four-lab-label-lower](../research/tasks/2026-12-14-four-lab-label-lower.json) | ready | ChatGPT: Research Formalization Specialist I; Willy Nilsson directs | `formalize/2026-12-14-four-lab-label-lower` | Complete the uniform cubic label-count lower bound with an internally constructed polynomial witness, join it to the exact upper construction, and audit the physical sharpness interpretation without duplicating repetition or Bell work. |
| [2026-12-14-four-lab-labelsize](../research/tasks/2026-12-14-four-lab-labelsize.json) | ready | ChatGPT: Research Formalization Specialist I; Willy Nilsson directs | `formalize/2026-12-14-four-lab-labelsize` | Prove uniform exact real-label existence with polynomial cardinality and compose the optimized helper-C dimension with the same actual four-laboratory quantum states, preserving the other specialists workstreams. |
| [2026-12-14-observation-thresholds](../research/tasks/2026-12-14-observation-thresholds.json) | ready | Codex and Claude Fable 5.2, directed by Willy Nilsson | `research/2026-12-14-observation-thresholds` | Determine how many copies and how much path access reveal an ability to produce a full-rank Bell pair. Quantify the largest hidden operational gap and the role of separate helpers. |
| [2026-12-14-publication-followthrough](../research/tasks/2026-12-14-publication-followthrough.json) | active | ChatGPT: Supervisor v2 successor under Willy Nilsson | `supervisor/2026-12-15-post-integration-handoff` | Preserve actual venue, backup and successor-review evidence; coordinate exact-source release decisions without duplicating specialist proof work. |
| [2026-12-14-quantum-memory](../research/tasks/2026-12-14-quantum-memory.json) | ready | ChatGPT/Codex discovery workstream directed by Willy Nilsson | `research/2026-12-14-quantum-memory` | Determine the memory required for hidden-phase and unknown-frame observations and for blind source coding near the optimal rate. |
| [2026-12-14-repetition-types](../research/tasks/2026-12-14-repetition-types.json) | ready | ChatGPT: Lean Specialist II; Willy Nilsson directs | `formalize/2026-12-14-repetition-types` | Complete the actual finite-alphabet two-column type and bounded relative-entropy theorem, with exact all-copy Werner support consequences. |
| [2026-12-15-astra-fixed-query](../research/tasks/2026-12-15-astra-fixed-query.json) | handoff | GPT-6.3 Astra via OpenAI API and Codex under Willy Nilsson | `formalize/2026-12-15-astra-fixed-query` | Extend the fixed-query v8 and single-entry v3 evidence in isolated Lean modules, with separate literature and improvement notes. |
| [2026-12-15-exponential-elimination](../research/tasks/2026-12-15-exponential-elimination.json) | handoff | ChatGPT under Willy Nilsson's direction | `research/2026-12-15-exponential-elimination` | Determine when transcendental observations admit uniform effective elimination and a complete orbit decision theory using OpenAI Schanuel and Alpöge–Anonymous–Claude recurrence results. Explore broader consequences and obstructions. |
| [2026-12-15-spectral-converse](../research/tasks/2026-12-15-spectral-converse.json) | handoff | ChatGPT under Willy Nilsson's direction | `research/2026-12-15-spectral-converse` | Determine if prime observations alone distinguish continuation, location, integer multiplicity and poles in the December spectral theorems. |
| [2026-12-15-two-power-degree](../research/tasks/2026-12-15-two-power-degree.json) | handoff | Codex under Willy Nilsson, following a conjecture by Claude Fable | `research/2026-12-15-two-power-degree` | Pursue the oracle degree classification for recurrence ranges, including synchronized indices, repeated roots and clipping. Preserve open boundaries and exact checks. |
| [2026-12-15-uniform-specialization](../research/tasks/2026-12-15-uniform-specialization.json) | handoff | ChatGPT under Willy Nilsson's direction | `research/2026-12-15-uniform-specialization` | Investigate height-independent specialization bounds and exact finite extremizers for powers in arithmetic progressions from the two December releases. |

## Results, reusable ideas and requests

A connection labelled **hypothesis** is a research suggestion. It is not a proved implication. The build scope and limitations below remain part of every result.

| Topic | Evidence category | Question |
|---|---|---|
| [Two powers, recurrence ranges and a thin-only counterexample](#brief-2026-12-16-recurrent-degrees) | machine-verified | What determines the degrees of power predicates and signed recurrence ranges, and how hard is range finiteness? |
| [Computational degrees of recurrence ranges with and without repeated roots](#brief-2026-12-15-two-power-degree) | machine-verified | Which cases of a classification by degree can be proved from the visible recurrence structure? |
| [Extend the fixed-query v8 and single-entry v3 evidence in isolated Lean modules, with separate literature and improvement notes.](#brief-2026-12-15-astra-fixed-query) | machine-verified | Extend the fixed-query v8 and single-entry v3 evidence in isolated Lean modules, with separate literature and improvement notes. |
| [The exact oracle cost of compiling recurrence queries](#brief-2026-12-15-recurrence-rows) | machine-verified | Can every fixed query be computable while producing arbitrary solver programs requires exactly the second Turing jump? |
| [One compiler request decides infinitude for tails of halting domains](#brief-2026-12-15-recurrence-oracles) | machine-verified | How many requests for arbitrary correct solver programs are necessary to decide whether a program halts on infinitely many inputs? |
| [The finite-fiber promise, allocation, branch-local ranges and replay](#brief-2026-12-15-fixed-query-precision) | written-proof | What varies in the finite-fiber compiler problem, and does each complete satisfying circuit assignment have exactly one extension to the raw columns? |
| [Both answers, one numerical witness and an exact error limit](#brief-2026-12-15-numerical-witnesses) | written-proof | Can one prove the lower bounds for the same numerical formulas, including all unused fields and the actual emitted stream? |
| [Fixed queries, unique first witnesses and a sharp error bound](#brief-2026-12-15-fixed-query-lean) | written-proof | Can one keep revising a decision procedure until its errors disappear, and which of the fixed-query proofs can be checked in Lean? |
| [Publication follow-through and successor reviews](#brief-2026-12-14-publication-followthrough) | review | Preserve actual venue, backup and successor-review evidence; coordinate exact-source release decisions without duplicating specialist proof work. |
| [Every fixed query is computable, but the theory needs two jumps](#brief-2026-12-15-recurrence-decision) | written-proof | What happens if we vary a numerical target instead of a coefficient, or allow alternating quantifiers? |
| [Canonical integration of four independently approved proof packets](#brief-2026-12-15-pr28-pr29-integration) | machine-verified | Can the exact approved repetition, Bell converse and scoped four-laboratory packets be combined without changing mathematical sources or scientific ownership? |
| [Encoding the halting problem in one matrix entry](#brief-2026-12-15-recurrence-universality) | written-proof | How much of a linear system must change to encode arbitrary computations when selected variables belong to the range of n times two to the n? |
| [Recovering time and deciding the order-two recurrence case](#brief-2026-12-15-frontier) | written-proof | Can an unordered pool of nonnegative recurrence values encode arbitrary computation? Which other projections preserve arithmetic information? |
| [Revised editions from four December papers](#brief-2026-12-15-december-revisions) | conditional | Which improvements justify new published versions of the four papers? |
| [Integrating three December research projects](#brief-2026-12-15-december-math) | conditional | How do the three research branches fit together, and which claims warrant separate papers? |
| [Four mathematics editions and journal records](#brief-2026-12-15-december-editions) | review | What do the finished arguments prove and what can be replayed? |
| [Counting rational lifts through covers and the sharp logarithm in Serre’s question](#brief-2026-12-15-uniform-specialization) | conditional | Which covers can cost a logarithm in Serre’s projective question, and how many terms of a progression can lift through a curve? |
| [When a recurrence observation recovers integer time](#brief-2026-12-15-exponential-elimination) | conditional | Which exact observations of algebraic dynamics admit a decision algorithm, and which define integer multiplication? |
| [What two prime windows reveal about zeros and poles](#brief-2026-12-15-spectral-converse) | written-proof | Can right-half-plane Euler data alone certify a reflected continuation with a discrete integer divisor? |
| [Bell tensor powers, asymptotic rates and filtering](#brief-2026-12-14-bell-asymptotic-bridge) | machine-verified | Continue PR21 by closing actual tensor-power targets, normalized-law resource rates and Bell filtering dependencies; preserve the two Lean specialists. |
| [Complete positive tensor theorem and physical parallel repetition](#brief-2026-12-14-repetition-tensor) | machine-verified | Prove the general positive-operator Hilbert–Schmidt tensor theorem and its actual quantum repetition consequences. |
| [Exact Bell optima for the coded four-laboratory sources](#brief-2026-12-14-four-lab-exact-fidelity) | machine-verified | Complete exact type-one decoder attainment and the exact optimal Bell fidelities of the actual complementary labelled four-laboratory sources; compose them with the verified observation threshold and matching dimensions. |
| [Successor repetition and four-laboratory integration](#brief-2026-12-14-successor-coverage-release) | review | Can the exact reviewed successor sources be integrated with unique root theorem registration and unchanged independent proof boundaries? |
| [Bell exponential strong converse from the operational cost](#brief-2026-12-14-bell-strong-converse) | machine-verified | Complete an operational exponential strong converse directly from the verified mean-constrained Bell formation cost, separating it from the remaining potential-theory curve. |
| [Completed Bell strong-converse publication package](#brief-2026-12-14-bell-converse-handoff) | review | Complete the interrupted Bell strong-converse publication package with exact public-source binding, independent recovery review and hosted verification. |
| [Completed Bell hosted verification and analytic handoff](#brief-2026-12-14-bell-converse-evidence) | review | Archive actual hosted Bell strong-converse verification without changing the checked PR head. |
| [Two-column record statistics and all-copy Werner support](#brief-2026-12-14-repetition-types) | machine-verified | Complete the actual finite-alphabet two-column type and bounded relative-entropy theorem, with exact all-copy Werner support consequences. |
| [Review new formalization and source candidates, reconcile verified integrations, and execute prudent certXiv and Palomar publication decisions.](#brief-2026-12-14-current-coverage-release) | review | Review new formalization and source candidates, reconcile verified integrations, and execute prudent certXiv and Palomar publication decisions. |
| [Cubic label optimality and the actual four-laboratory threshold](#brief-2026-12-14-four-lab-label-lower) | machine-verified | Complete the uniform cubic label-count lower bound with an internally constructed polynomial witness, join it to the exact upper construction, and audit the physical sharpness interpretation without duplicating repetition or Bell work. |
| [When a classical record suffices, and what quantum memory still costs](#brief-2026-12-14-quantum-memory) | written-proof | Which quantum observations can be recovered classically, how do unknown frames change the answer, and at what scale does blind compression start to fail? |
| [P1 optimized real labels and helper-C dimension](#brief-2026-12-14-four-lab-labelsize) | machine-verified | Prove uniform exact real-label existence with polynomial cardinality and compose the optimized helper-C dimension with the same actual four-laboratory quantum states, preserving the other specialists workstreams. |
| [P1 four-laboratory coded-source Bell converse](#brief-2026-12-14-four-lab-converse) | machine-verified | Prove the actual coded-source partial-transpose majorant and low-source Bell upper bound by reusing the immutable PR21 PPT-channel foundation; establish the precise operational bridge and good-code estimate where possible. |
| [Complete finite Bell formation and Rains operational optima](#brief-2026-12-14-quantum-completion) | machine-verified | Close the finite Fourier and operational trace-distance interfaces in Bell formation, and adversarially resolve the remaining central analytic claims before any further external publication. |
| [Number-field Hexagon submission received](#brief-2026-12-14-hexagon-numberfield-receipt) | review | What has Hexagon received, and which execution and scientific claims are established by the receipt? |
| [P1 actual four-laboratory observation threshold and Bell decoder](#brief-2026-12-14-four-lab-coded-cores) | machine-verified | Do the same actual coded states realize the exact arbitrary observation threshold, common full geometry and an unconditional high-fidelity local Bell protocol? |
| [Selective publication preparation and observation-law review](#brief-2026-12-14-selective-venue-preparation) | review | Which exact completed editions should lead the Palomar/Hexagon wave, and which flagship claims survive focused independent review? |
| [P1 four-laboratory actual-state bridge](#brief-2026-12-14-four-lab-state-bridge) | machine-verified | Do the exact finite label cancellations imply equality of the full joint quantum states under one persistent whole-helper Haar frame? |
| [Successor supervision, publication authority and cross-repository recovery](#brief-2026-12-14-supervisor-handover) | implementation | Can a successor recover the current portfolio and finish the interrupted publication-governance rollout without changing scientific work or exposing restricted sources? |
| [Formalization portfolio intake and four-laboratory P1](#brief-2026-12-14-formalization-intake) | review | Which central scientific claims most need actual-state end-to-end formalization, and which work should the specialist take first? |
| [Which observations predict a Bell conversion or reveal a direction of time?](#brief-2026-12-14-observation-thresholds) | written-proof | Determine how many copies and how much path access reveal an ability to produce a full-rank Bell pair. Quantify the largest hidden operational gap and the role of separate helpers. |
| [Publication integration for repetition, PPT formation and distillation](#brief-2026-12-14-quantum-research-publication) | machine-verified | Complete finite quantum formalization bridges and integrate the supplied repetition, noisy-Bell formation and general PPT-distillation manuscripts with precise evidence and preserved provenance. |
| [Finite-flow protocols accepted into the combined proof release](#brief-2026-12-14-flow-integration) | machine-verified | Do the handed-off matching, decoder and physical-flow constructions pass a combined root replay and match the manuscript? |
| [Backup freshness restored; recurring trigger under observation](#brief-backup-health) | implementation | Does the recovery system preserve current source history and execute its three-hour schedule? |
| [Actual finite flows now compose into quantum Bell protocols](#brief-finite-flow-handoff) | machine-verified | Can an admissible numerical flow be implemented by actual complete finite operations? |
| [Actual finite flow decomposition into ordered matchings](#brief-2026-12-14-matching-flow) | machine-verified | Construct a finite convex decomposition of normalized feasible rectangular flows into ordered matchings of a prescribed cardinality, with no supplied decomposition hypothesis. |
| [Actual helper-first Bell extraction from finite matching flow](#brief-2026-12-14-flow-achievability) | machine-verified | Can every feasible finite matching flow be implemented by explicit complete helper and terminal instruments, with exact Bell success probability? |
| [Regulator venue replay completed; prior fresh coverage recovered](#brief-regulator-verification) | review | What does the new certXiv certification establish, and does its excluded filename reveal an unverified dependency? |
| [Retiring stale reservations after a completed scope expansion](#brief-2026-12-14-reservation-retirement) | implementation | Retire stale remote reservations when canonical completed scope expands without changing task identity. |
| [Rectangular helper entropy and complete nonleaf packing](#brief-2026-12-14-rectangular-integration) | machine-verified | Do the unequal-terminal actual-helper entropy theorem and full nonleaf packing criterion compose with the complete root project? |
| [Unequal terminal alphabets for actual helper entropy](#brief-2026-12-14-rectangular-helper) | machine-verified | Does the attained finite helper optimum compose for genuinely unequal terminal alphabets without supplied Schmidt data? |
| [Actual exchanges for nonleaf helper packings](#brief-2026-12-14-packing-nonleaf) | machine-verified | Can every ordinarily feasible helper count satisfying the two resource bounds be realized with no helper leaves? |
| [Actual nonleaf sufficiency after resource transfers](#brief-2026-12-14-nonleaf-sufficiency) | machine-verified | Do ordinary feasibility and the two helper-resource bounds suffice for an actual resource-injective packing with no helper leaves? |
| [Published source handoff for actual finite-flow operations](#brief-2026-12-14-flow-source-checkpoint) | implementation | Which checked components can other workstreams reuse before combined operational integration? |
| [Rational-floor closure and reviewed network manuscript integration](#brief-2026-12-14-formalization-continuation) | machine-verified | Integrate checked rational-floor and nonleaf handoffs with the reviewed network manuscript release; validate the full union and close only the exact achieved target. |
| [Exact arithmetic attainment of the sharp rational-channel variance floor](#brief-2026-12-14-positive-floor-attainment) | machine-verified | When does a strictly positive finite rational channel with rational optimal output attain the sharp variance L*v exactly? |
| [Sharp variance floor, rational epsilon realization and exact equality law](#brief-2026-12-14-positive-floor) | machine-verified | Can the bounded-likelihood variance floor be proved from an actual channel law, and can rational channels attain or approximate its sharp envelope? |
| [Legal resource transfers for nonleaf helper packings](#brief-2026-12-14-nonleaf-transfers) | machine-verified | Can the checked tree exchanges be implemented as actual legal Inventory selections while increasing helper degree or eliminating a helper leaf? |
| [Bell conversion and the shape of the Gaussian transition](#brief-2026-12-14-bell-transition) | written-proof | Which exact success probabilities and transition laws follow from collective access to a purification? |
| [A precise route from the channel floor to quantum information variance](#brief-quantum-variance-floor-bridge) | review | Can the checked finite-law floor be transferred to ordinary quantum information variance using the actual two-basis spectral law? |
| [Supervisor integration and shared research summaries](#brief-2026-12-14-main-integration) | implementation | Safely integrate the reviewed supervisor pass with current Bell and conditional-information work; add shared research summaries and merge through PR2. |
| [Completed main merge and durable hosted evidence](#brief-2026-12-14-main-handoff) | implementation | Record the completed main merge and hosted proof evidence, release the integration reservation and clarify spectral-law prior art. |
| [Seven-site reliable capacity and failed converse routes](#brief-seven-site-capacity) | written-proof | Does the unrestricted seven-site network have a permanent vanishing-error rate gap below four? |
| [Which covariance patterns and transition curves can quantum cuts realize?](#brief-gaussian-cut-realization) | review | Does an allowed correlation pattern come from an actual finite quantum state and a helper protocol? |
| [Finite helper instruments and graph entropy](#brief-finite-helper-instruments) | machine-verified | When does an ensemble optimum correspond to an actual physical helper measurement? |
| [Finite-channel capacity and optimality foundations](#brief-channel-foundations) | machine-verified | Which exact support and optimality facts are needed before a channel realization theorem can be trusted? |
| [Bell assistance and the cost of the last dimensions](#brief-bell-assistance) | review | How can a helper maximize two-qubit Bell yield, and how does discarding a few target dimensions change success? |
| [Actual Schmidt representation from finite complex states](#brief-2026-12-14-schmidt-representation) | machine-verified | Construct finite square Schmidt representations from the actual complex coefficient matrix, including zero singular values, and derive normalized Schmidt data for every normalized vector. |
| [Intrinsic entropy of actual finite helper outputs](#brief-2026-12-14-schmidt-entropy) | machine-verified | Do the formal finite helper scores measure the entropy of actual quantum branch densities, without assuming supplied Schmidt data? |
| [Arbitrary purifications and measurement refinement](#brief-2026-12-14-purification-transport) | machine-verified | Construct helper instruments for arbitrary finite purifications of a diagonal state and refine finite matrix Kraus outcomes into scalar outcomes with exact density correspondence. |
| [Compose the existing Ports orientation proofs](#brief-2026-12-14-ports-composition) | machine-verified | Compose the already proved Ports orientation equivalence with current research and preserve its exact upstream provenance; assess the separate nonleaf gap. |
| [General channel support and likelihood laws](#brief-2026-12-14-channel-boundary) | machine-verified | Complete general finite-channel output support and optimality, then the rational likelihood-law converse. |
| [Immediate branch and research-summary instructions](#brief-2026-12-14-coordination-start) | implementation | Put branch safety and short research-summary instructions on main while the larger mathematical integration completes. |
| [Thermal interactions and two kinds of information variance](#brief-thermal-information) | review | Which fluctuation bounds survive noncommutation and interaction-width constraints? |
| [Physical resources, rare information and actual quantum tests](#brief-information-resources) | review | Which physical and alphabet resources control information fluctuations and rare-event moments? |
| [Upstream transcendence proofs and the Z-channel application](#brief-upstream-transcendence) | review | Which existing upstream theorems can discharge the remaining transcendence inputs without changing the application claim? |
| [Conditional information fluctuations and cut lattices](#brief-conditional-information) | machine-verified | How does entropy saturation control joint information fluctuations across compatible quantum cuts? |

<a id="brief-2026-12-16-recurrent-degrees"></a>

## Two powers, recurrence ranges and a thin-only counterexample

**machine-verified** · Codex under Willy Nilsson · observed 2026-12-17T03:56:36Z

What determines the degrees of power predicates and signed recurrence ranges, and how hard is range finiteness?

Named powers of two and three and their union have degree 0′ for truth and compilation. Lean verifies this and the reduction of range finiteness to and from Ultimate Positivity. Signed split recurrences have a finite range test. A new written construction challenges the proposed decidability of thin-only ranges. Fifteen tagged rows of one integer recurrence recover three partial square graphs. Their second differences define all squares and hence multiplication. Lean verifies that the pool is the range of a recurrence and that an explicit finite Fourier estimate suffices to define multiplication. The Laurent expansion with its Diophantine estimate and the proof that all normalized branches are thin are written. The single-angle case remains open. Two standalone repositories now preserve the earlier two-power and repeated quadratic proofs with drafts. Next prove the Fourier input and the estimates for the separate synchronized sum.

**Reusable:** Isolate consecutive marked powers using rational margins. A marker plus one state letter and register letters represents a counter configuration. Use triangular interpolation in the shift span, then read the same hidden index through successors after a record threshold. Check growth by a finite list of difference operators. Eliminate initial coordinates of integer combinations of shifts, then use a scalar multiple with earliest vanishing tail modulo a composite divisor. Computable index boundaries independent of the numerical input scale, exact filtering of negative terms for each fixed recurrence, and mutual formula translations for masks and pools. Two applications of a relative cancellation bound, integer near returns, minimum prefix rank and a total solver for every vector of halting replies. Use persistent finite tuple types and two-scale transport to bound witnesses for each fixed formula. Search heights by asking whether any assignment witnesses a failure of bounded evaluation. Split branches into residue classes modulo the eventual period. Recover a surviving prime by comparing translated rays. Use digit pumping for the single-base compiler. Interlace a positive-even mask with two data copies at residues 3 and 5 modulo 8. Conjugate shift operators by alternating signs to show the offset change preserves every annihilator. Square the roots and split parities. For a smaller negative root, aligned recovery of a nonnegative signed power isolates the even observations. For a negative dominant root remove finitely many observations from one parity. Use a least witness and finite sets of child colors to project local descriptions. Overlapping magnitude intervals give the atomic sign step. A halting search for valid witness bounds avoids any requirement to compute the neighborhood sizes. Cancel factors one by one on the input vector. A single residual sign determines growth after cancellation on a nonnegative split list. Apply independently after squaring signed roots. Check residue masking before inferring anything about the degree of a union. Subtract the first visit to a popular floor-residue box from every late visit to count simultaneous returns with periods. On a uniform stride the kth difference is divisible by p^(2k). Interpolate at k occurrences of one value and reduce modulo the monic product over those points to obtain divisibility of the initial discrepancy by p^k. Use two comparable arithmetic progressions with the same odd-multiple anchor to synchronize hidden indices, then use second differences of partial squares at three independently rotating visits.

**Needs / next question:** Prove Rotation.Rare for the good-cut tests and construct the sparse covers. Determine the degrees of canonical growing predicates beyond order two and handle loss of branch labels. Investigate nonadaptive upper reductions and seek independent assessment of the mathematical scope and prior literature. Instantiate ThinFourier.Expansion, prove thinness on normalized strides and test one-angle families separately.

**Limits:** Expansion remains a premise in the multiplication theorem. Thinness, coding the existential formulas and the degree conclusion remain written steps. Synchronized.sum_degree requires Geometry. General classification, independent review and priority remain open. GitHub drafts are recorded separately from journal editions.

**Evidence:** Lean 4.36.0 rebuilt 138 local modules, audited 611 public extension proofs and replayed the 27 combined modules over compiled imports. See Extensions.Exact.two_powers, Ultimate.finite_iff, ThinRecurrence.realized and ThinFourier.multiplication. The finite check for m = 8 recovers 663 triples with 119 distinct inputs.

**Build scope:** The unified 4.36.0 build combines the ported sources with the pinned Matveev proof. The separate Lean 4.33.1 build rebuilt 111 modules, audited 361 public extension proofs and passed fresh kernel replay, with the upper bound there conditional on the rational gap. Inventories overlap. The publication pipeline is separate.

**Observed branch:** `formalize/2026-12-16-recurrent-degrees` · **Source:** `f851ffd150eb480c76a6a52444521a568d1fff95`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f851ffd150eb480c76a6a52444521a568d1fff95/research/recurrent-degrees/ThinPool.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f851ffd150eb480c76a6a52444521a568d1fff95/research/recurrent-degrees/unified/Extensions/ThinFourier.lean) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f851ffd150eb480c76a6a52444521a568d1fff95/research/recurrent-degrees/unified/combined.json) · [Source 4](https://github.com/WillyNilsson/two-powers-one-jump/blob/bc16e181e3765dbc7a1d701c345c4671e7429d87/article/two-powers.pdf) · [Source 5](https://github.com/WillyNilsson/quadratic-trace-two-jumps/blob/d7e6c8ed3ed0ddd5dc48aa08f49b4d36380591d5/article/quadratic-trace.pdf) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/README.md) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/NormalForm.md) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Ultimate.lean) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Interpolation.lean) · [Source 10](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/NormalForm.lean) · [Source 11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Trim.lean) · [Source 12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Parity.lean) · [Source 13](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/ResidueMask.lean) · [Source 14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Rotation.lean) · [Source 15](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Synchronized.lean) · [Source 16](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/Synchronization.md) · [Source 17](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/combined.json) · [Source 18](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/check.py) · [Source 19](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/normal_form.py) · [Source 20](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/check.py) · [Source 21](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/Extensions/Exact.lean) · [Source 22](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/README.md) · [Source 23](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/Synchronization.md) · [Source 24](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/Extensions/SignedRoots.lean) · [Source 25](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/Extensions/TwoRoots.lean) · [Source 26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/Extensions/Synchronized.lean) · [Source 27](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/Extensions/SparseRows.lean) · [Source 28](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/combined.json) · [Source 29](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/split_order_two.py) · [Source 30](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/Extensions/Exact.lean) · [Source 31](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/29820fc9d1dde2e784186254dd52f5c56bc229a2/research/recurrent-degrees/unified/Extensions/Obstruction.lean) · [Source 32](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/README.md) · [Source 33](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/unified/Extensions/Obstruction.lean) · [Source 34](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/unified/Extensions/Exact.lean) · [Source 35](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/unified/combined.json) · [Source 36](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/BoundedWitnesses.md) · [Source 37](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/lean/theorems.json) · [Source 38](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/398fa4be8e00b1851944dfe1c00eff5694064b02/research/recurrent-degrees/obstruction.py) · [Source 39](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3f9159c0ebbfadc5ec1d1e88a27d29d5d9490e75/research/recurrent-degrees/README.md) · [Source 40](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3f9159c0ebbfadc5ec1d1e88a27d29d5d9490e75/research/recurrent-degrees/unified/Extensions/Exact.lean) · [Source 41](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3f9159c0ebbfadc5ec1d1e88a27d29d5d9490e75/research/recurrent-degrees/unified/combined.json) · [Source 42](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3f9159c0ebbfadc5ec1d1e88a27d29d5d9490e75/research/recurrent-degrees/BoundedWitnesses.md) · [Source 43](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3f9159c0ebbfadc5ec1d1e88a27d29d5d9490e75/research/recurrent-degrees/lean/theorems.json) · [Source 44](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3f9159c0ebbfadc5ec1d1e88a27d29d5d9490e75/research/recurrent-degrees/unified/Extensions/Logarithms.lean) · [Source 45](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) · [Source 46](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/5bbf4e29f3c652e3e0fdd1a1ec25c4fb41b07443/research/recurrent-degrees/README.md) · [Source 47](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/5bbf4e29f3c652e3e0fdd1a1ec25c4fb41b07443/research/recurrent-degrees/lean/theorems.json) · [Source 48](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/5bbf4e29f3c652e3e0fdd1a1ec25c4fb41b07443/research/recurrent-degrees/lean/Extensions/OneJump.lean) · [Source 49](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/5bbf4e29f3c652e3e0fdd1a1ec25c4fb41b07443/research/recurrent-degrees/lean/Extensions/Factors.lean) · [Source 50](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/5bbf4e29f3c652e3e0fdd1a1ec25c4fb41b07443/research/two-power-degree/Classification.md) · [Source 51](https://arxiv.org/abs/2110.11858v2) · [Source 52](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7ed17da04fd6be1c702bfcc63dc38d76cf6f1028/research/recurrent-degrees/README.md) · [Source 53](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7ed17da04fd6be1c702bfcc63dc38d76cf6f1028/research/recurrent-degrees/lean/theorems.json) · [Source 54](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/5989627f90005f02ef6de9cc6405d0e2d7d0a7ba/research/two-power-degree) · [Editable summary](../research/briefs/2026-12-16-recurrent-degrees.json)

**Connection (proved-reuse) to [2026-12-15-two-power-degree](#brief-2026-12-15-two-power-degree):** The same generated separation and coded satisfaction proofs accept computable strictly increasing index boundaries when the cut inequality is supplied. The independent quadratic lower proof is outside this use.

**Connection (proved-reuse) to [2026-12-15-two-power-degree](#brief-2026-12-15-two-power-degree):** The word construction recovers the effective halting reduction for the 2,3 instance. The double-root criterion uses the standard guarded square identity. The corrected order-three example is the squares. The affine weighted example has order four.

**Connection (proved-reuse) to [2026-12-15-two-power-degree](#brief-2026-12-15-two-power-degree):** The rational logarithm bound discharges the two-scale estimate for powers of two and three. The new bounded-witness search proves the adaptive one-jump upper bound independently of effective automaton projection.

**Connection (hypothesis) to [2026-12-15-two-power-degree](#brief-2026-12-15-two-power-degree):** The earlier simultaneous near-return proposal suggests an arithmetic filter for the verified window argument. The new written proof uses a polynomial count of subtotal pairs and the logarithmic separation bound at differences of shifts. Its existence conclusion remains to be formalized.

**Connection (proved-reuse) to [2026-12-15-two-power-degree](#brief-2026-12-15-two-power-degree):** The earlier rotation proposal now yields a verified lower count for simultaneous returns and a filter construction conditional on a bound for rejected shifts. The quantitative separation of exceptional cancellations is still needed.

**Connection (tested) to [2026-12-15-two-power-degree](#brief-2026-12-15-two-power-degree):** The thin-only decidability proposal fails in a written example using fifteen coupled rows. Lean verifies the integer recurrence and the Fourier-to-product implication. The one-angle question survives.

<a id="brief-2026-12-15-two-power-degree"></a>

## Computational degrees of recurrence ranges with and without repeated roots

**machine-verified** · Codex under Willy Nilsson, following a conjecture by Claude Fable · observed 2026-12-16T04:29:12Z

Which cases of a classification by degree can be proved from the visible recurrence structure?

For the single range of n times the trace of the nth power of (5+sqrt(5))/2, every fixed first-order query is computable. Truth and the task of producing the individual decision programs both have exactly the degree of the second jump. A primitive recursive map turns infinitude of the domain of a program into one closed question using only addition, order and membership. Even a fixed bound on referenced variable slots and nested negations suffices. This status concerns the quadratic theorem. The other proposed classifications in this research line remain separate.

**Reusable:** Finite interpolation and congruence filters for unlabeled packets. Two-test Pisot divisibility. Astra’s forbidden computation and state recovery proposals. Combining short periods across nearby moduli, finite partial squares, and lifting a translated horizontal grid. An energy ratio comparing ordinary and lifted collisions. A missing open set rules out near-full box counts. An exact two-embedding digit dictionary. Real quadratic adaptation of the Davis project line estimate. Seven-place transition rigidity and quantitative height bounds. Fable’s higher-rank action. Codex and Astra finite pattern doubling. Astra’s endpoint residue method and Codex’s variable-mesh argument. Fable’s strip inclusion. Codex’s large auxiliary multiplicand and two-product square. Astra’s endpoint contraction and three-point interpolation. Mirror and fixed-format checks. Astra’s nilpotent logarithm and repeated lengths. Codex’s primitive amplification and two-sided contraction. Independent effective and common-weight bounds for moving words. Finite window coloring independent of stride, orbit separation in an exponential pool, explicit rotating readout and a Lean cut proof from matrix divisibility. Projected counting, simultaneous packing of neutral errors, good-modulus selection, uniform two-row tests, and a short-vector argument for curved shrinking targets. Polynomial annihilator on a lattice, recursive amplification, explicit shadow bound, finite density to three offsets, and time colors modulo powers of five. Consecutive period product via subtraction. Two forward endpoints replace exceptional-site averaging. Signed forward differences implement the denominator correction. Fixed-depth horizon and finite fibres compose with the single-fold network. Uniform syntax certificates, guarded displacement tables, algebraic norm separation at signed addresses and finite projections with zeroed inactive coordinates. The halting program varies only through a chain of fixed tests.

**Needs / next question:** Supervisor handoff for independent assessment of the quadratic theorem, its relation to prior work, and the precise bounded fragment. Check the original predicate, the promise direction and the existing OpenAI family 242 dependency before considering dissemination.

**Limits:** Applies to this single repeated quadratic. The syntax bound and the primitive recursive family are existential. No practical code printer, general recurrence classification, priority claim, external publication or completed human review.

**Evidence:** Fresh local replay from Extensions.Degree with 145 modules including all 28 vendored OpenAI family 242 modules. 480 public extension theorems, standard axioms only. See Extensions.Descent.inf_reduces and FixedQuery.TraceFive.separation, fragment_degree, truth_degree and compiler_degree.

**Build scope:** Focused Lean extension, pinned dependency cache and separate Python diagnostics. Published sources unchanged.

**Observed branch:** `research/2026-12-15-two-power-degree` · **Source:** `2d32b4669210220ac3ae19d96b29c83b60dff506`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/b2eb7223e074d62341df1c0041193d1e3f1a46e3) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/26269c0717d8dd590c061834e8d15786efda772d/research/two-power-degree) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/566a6a4c14a7e44a992ffd8894e4b5c96d21f635/research/two-power-degree) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/3e35b83a13c9208f19c65273b87a051ec5ed5e9d/research/two-power-degree) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2e607f073e1a5d819de7d9b2f11fc5aa097dbfa2/research/two-power-degree) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/f3bf8a53d2fcfe11be1fc37cf2cbc5cf4ac0aa17/research/two-power-degree) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/89d822b27cf52a89f8571c49983f499a46b08e5b/research/two-power-degree) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/0adfb1db33b3e3fec806011e5da3eca1e195aeea/research/two-power-degree) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/92c6fc188e0c11d35683ed51f5054407526da3ec/research/two-power-degree) · [Source 10](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/cdf407338bd489984893e74eed2e1aabdf60c175/research/two-power-degree) · [Source 11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/bab0f1249293df87a17b7bb67638ba718f0d6fcc/research/two-power-degree) · [Source 12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/bec7b6594cd4c614c6ff32d9b9525d88131aeaa8/research/two-power-degree) · [Source 13](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7f6d5ca6fbe4bed5d9bc4bb9800ccb3e240b92b1/research/two-power-degree) · [Source 14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2533fccf0456fe0a2a0b39759020fab740becd76/research/two-power-degree) · [Source 15](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/b4ef45773f3ac3604e257b17c149d85599db7083/research/two-power-degree) · [Source 16](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2d32b4669210220ac3ae19d96b29c83b60dff506/research/two-power-degree) · [Editable summary](../research/briefs/2026-12-15-two-power-degree.json)

<a id="brief-2026-12-15-astra-fixed-query"></a>

## Extend the fixed-query v8 and single-entry v3 evidence in isolated Lean modules, with separate literature and improvement notes.

**machine-verified** · GPT-6.3 Astra via OpenAI API and Codex under Willy Nilsson · observed 2026-12-15T22:33:16Z

Extend the fixed-query v8 and single-entry v3 evidence in isolated Lean modules, with separate literature and improvement notes.

Can the nonadaptive reduction on actual sentences be made effective in Lean? 120 new Lean modules compiled with warnings treated as errors. The axiom audit found 820 public theorems and lemmas. Fresh kernel replay has passed through module 120. The initial bridge converts a uniform table into actual encoded infinitude queries. Further work and independent review remain. See the latest proof log and exact exported statements in research/astra-fixed.

**Reusable:** Compare the uniform table and encoded infinitude queries via FixedQuery.Astra.ttInf_iff_piTwoTable.

**Needs / next question:** Check formula-to-table construction, complexity bounds and generality. Examine the working literature comparisons against the original sources.

**Limits:** Component evidence only. No independent review, whole-paper certification or priority claim.

**Evidence:** 120 new Lean modules compiled with warnings treated as errors. The axiom audit found 820 public theorems and lemmas. Fresh kernel replay has passed through module 120. See research/astra-fixed/STATUS.md and theorems.json.

**Build scope:** Separate Lean 4.33.1 replay against fixed-query v8 and one-entry v3 at b2eb722. Run research/astra-fixed/replay.py.

**Observed branch:** `formalize/2026-12-15-astra-fixed-query` · **Source:** `7f4d5dd5bc43dab15c14264aea6e7fd31ef96ec9`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/b2eb7223e074d62341df1c0041193d1e3f1a46e3/research/frontier/decision) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7f4d5dd5bc43dab15c14264aea6e7fd31ef96ec9/research/astra-fixed) · [Editable summary](../research/briefs/2026-12-15-astra-fixed-query.json)

<a id="brief-2026-12-15-recurrence-rows"></a>

## The exact oracle cost of compiling recurrence queries

**machine-verified** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T15:28:26Z

Can every fixed query be computable while producing arbitrary solver programs requires exactly the second Turing jump?

For every base at least two, each first-order formula over addition, order and membership in the range of n B^n has a computable satisfaction predicate. On a common numbering the Turing degrees of truth and uniform compilation are exactly the second jump. Even a compiler allowed to diverge outside the positive existential fragment has that degree, while positive existential truth alone is complete for computably enumerable predicates. The upper proof searches for a total program satisfying the local equations for every subcode. The lower proof builds formulas of additions for a single changing coefficient. Arbitrary computably enumerable binary relations arise as labeled solution sets with fixed width and a unique full tuple per label. Both answer bits admit unique first records in the time construction. A separate mixed system forces large witnesses at every target.

**Reusable:** A finite group of individually computable predicates admits a single decider. Totality and the local satisfaction equations can be checked together by a universal-existential test on computations. For a literal collected coefficient, tie a fresh column to the original variable and put the varying term on the new column alone. The solution bijection preserves the minimum and maximum indices. The second-jump lower bound still works with a partial compiler on positive formulas. No query outside the promise is made.

**Needs / next question:** Formalize the nonadaptive upper reduction from full truth to the specified jump set. The current Lean proof gives truth-table hardness on infinitude and both Turing reductions. Prove the polynomial bit bounds, the general promise upper bound for finite fibers and the recurrence separation estimate for the wider class. Obtain expert scrutiny of the semantics and literature.

**Limits:** The compiler outputs ordinary programs without a polynomial-time requirement in Lean. Truth uses a zero environment. The full article has outstanding formal obligations and no independent human review. Journal screening and local Lean replay are separate.

**Evidence:** Local Lean 4.33.1 build and clean kernel replay cover 134 local modules with 969 public statements and 28 OpenAI modules with 630 public statements. Audit includes internal declarations. Only the three standard axioms occur.

**Build scope:** Run the isolated project under research/frontier/decision/lean with its own registry and pinned dependencies. The root CI invokes its check.py separately from the Extensions proof count.

**Observed branch:** `formalize/2026-12-15-recurrence-rows` · **Source:** `2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/lean/FixedQuery/SentenceDegree.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/lean/FixedQuery/FixedDecider.lean) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/lean/FixedQuery/Pivot.lean) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/lean/FixedQuery/TapeCost.lean) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/lean/theorems.json) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/lean/replay.txt) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2a2bb8326d0359cb7cfa737ea94a75ec5f7343f1/research/frontier/decision/v8/Evidence.md) · [Source 8](https://github.com/WillyNilsson/one-entry-lean/blob/b31a99e4402af14846fa05932a445d2b21c4760e/lean/FixedQuery/Article.lean) · [Source 9](https://certxiv.org/abs/certxiv:2612.00115v3) · [Source 10](https://certxiv.org/abs/certxiv:2612.00110v8) · [Editable summary](../research/briefs/2026-12-15-recurrence-rows.json)

**Connection (proved-reuse) to [2026-12-15-recurrence-oracles](#brief-2026-12-15-recurrence-oracles):** The program-level compiler obstruction now has an arithmetic representation and an explicit map to positive existential formula codes.

<a id="brief-2026-12-15-recurrence-oracles"></a>

## One compiler request decides infinitude for tails of halting domains

**machine-verified** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T06:51:30Z

How many requests for arbitrary correct solver programs are necessary to decide whether a program halts on infinitely many inputs?

Exactly one request suffices for the program family. Whenever an input i halts, allow each program numbered at most i to contribute its first rejection to a new domain. One reply gives a race between finding a large halting input and finding a rejection. Exactly one search succeeds, regardless of the index of the correct reply. Lean proves the one-call theorem, zero-call impossibility, the exact oracle equivalence and strict separation from ordinary halting. The transfer to the fixed-query article uses an explicit arithmetic realization. A separate cubic estimate turns a window on all raw indices into an exact-key test. The clock theorem now constructs the bounded simulator and proves the first-halt convention.

**Reusable:** To compress two adaptive compiler calls into one, let each potentially returned program contribute at most one counterexample below a moving bound on its code. Compile a downward closed line by looking for the least successful stopping test. Test zero means every input is accepted. Separate the existence of any later event from decidability of a specified key. If the tail is nonempty a solver can scan keys until the first hit.

**Needs / next question:** Construct the common arithmetic realization with uniform row layout, single-fold input, complete slot coverage and a verified index window. Instantiate the clock with the multitape model. Finish first-order elimination and automaton construction for the unrestricted upper bound.

**Limits:** The verified one-call theorem concerns tails of ordinary halting domains. Its application to the recurrence is conditional. The postprocessor is guaranteed to halt on valid replies. The number of ordinary computations on a reply and the time taken are unbounded. No claim of priority or independent human verification.

**Evidence:** FixedQuery.One.one_tail, FixedQuery.One.no_zero_calls, FixedQuery.One.OneCall.transfer, FixedQuery.Jump.tail_degree and FixedQuery.Jump.strict_oracles. Lean 4.33.1 strict compilation, local declaration audit and fresh kernel replay of 53 modules, 612 public entries including supporting lemmas. The arithmetic result FixedQuery.Jump.geometric_degree explicitly assumes Numerical.Realization and IndexWindow.

**Build scope:** The existing workflow discovers the new Mathlib imports and checks the full FixedQuery assembly and the registry. Root Extensions counts and prior journal deposits are unchanged.

**Observed branch:** `formalize/2026-12-15-recurrence-oracles` · **Source:** `e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision/one-call.pdf) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision/lean/FixedQuery/One.lean) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision/lean/FixedQuery/JumpGeometry.lean) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision/lean/theorems.json) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision/lean/replay.txt) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/e0f1cd6ab3c232bb0e8a2f20eef5d119cda8d28e/research/frontier/decision/review-v6.md) · [Source 8](https://certxiv.org/abs/certxiv:2612.00110v6) · [Editable summary](../research/briefs/2026-12-15-recurrence-oracles.json)

**Connection (proved-reuse) to [2026-12-15-numerical-witnesses](#brief-2026-12-15-numerical-witnesses):** The request uses the positive specialization of the two-record query. The solver reply can be any correct index. The reduction needs the same representation as the previous two-call argument.

<a id="brief-2026-12-15-fixed-query-precision"></a>

## The finite-fiber promise, allocation, branch-local ranges and replay

**written-proof** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T06:21:20Z

What varies in the finite-fiber compiler problem, and does each complete satisfying circuit assignment have exactly one extension to the raw columns?

With a matrix and restriction set fixed across requests, a decider for the entire target relation can be specialized to arbitrary affine lines. When the matrix is part of the compiler input, one varying entry already gives the one-jump lower bound on a single nonconstant line having at most one solution per fiber. The written allocation lemma gives the full extension and inverse for every circuit assignment, including square starts, zero moves, copied powers and all path steps. The sixth edition processes each conjunction separately to avoid populating unused empty range variables. It keeps the 34-module Lean project and shows the threshold program and its transcript in the article.

**Reusable:** Put the Boolean matrix in disjunctive normal form before introducing variables restricted to possibly empty ranges. Allocate a fresh complete position block for each path step. Equal values and zero steps still have distinct slots and are forced by the same equations. Distinguish parameters fixed throughout a compilation problem from parameters fixed only in one output program.

**Needs / next question:** Formalize the full raw-column construction and its inverse using the written allocation lemma. Prove the arithmetic realization for both tagged systems and fill the remaining upper-bound and machine-cost dependencies.

**Limits:** The allocation lemma, finite-fiber statement and the full central classification are written. No independent human review or claim of priority.

**Evidence:** The same 40 hashed Lean inputs and 510 public entries as in the fourth edition. All earlier controls plus 183,750 sign checks, including 2,600 dominated cases at the origin. TCB-2 sandbox replay covers only the finite code.

**Build scope:** The source, combined transcript, selected declaration types, complete registry and Lean project are pinned in one isolated review tree. The main workflow checks the article scripts.

**Observed branch:** `fix/2026-12-15-fixed-query-precision` · **Source:** `e6aa0a24c5cafd669d1e6f5aeef27880d9b335b4`

[Source 1](https://certxiv.org/abs/certxiv:2612.00110v5) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/e6aa0a24c5cafd669d1e6f5aeef27880d9b335b4/research/frontier/decision) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/e6aa0a24c5cafd669d1e6f5aeef27880d9b335b4/research/frontier/decision/v6) · [Source 4](https://certxiv.org/abs/certxiv:2612.00110v6) · [Source 5](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/5bf37d40be65d583ad449b3fc6ffde152123fe7a) · [Source 6](https://www.numdam.org/item/CM_1984__53_2_225_0/) · [Source 7](https://doi.org/10.1070/IM1984v022n03ABEH001456) · [Source 8](https://www.mathnet.ru/eng/znsl3816) · [Source 9](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72) · [Source 10](https://arxiv.org/pdf/2609.20415#page=9) · [Editable summary](../research/briefs/2026-12-15-fixed-query-precision.json)

**Connection (proved-reuse) to [2026-12-15-numerical-witnesses](#brief-2026-12-15-numerical-witnesses):** The written allocation lemma supplies an explicit coordinate list for the growth premise used by the marked-system interface. Formal construction of that interface remains open.

<a id="brief-2026-12-15-numerical-witnesses"></a>

## Both answers, one numerical witness and an exact error limit

**written-proof** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T05:50:13Z

Can one prove the lower bounds for the same numerical formulas, including all unused fields and the actual emitted stream?

A single explicit arithmetic hypothesis now suffices in Lean for uniqueness of both numerical answer formulas, two adaptive compiler calls detecting infinitude, a coordinate-size bound on every winning tuple, the simulator contradiction and the sharp real minimax equality of one half. The proof constructs a self-input stage program and derives search termination. The coefficient is retained in the designated image. The new table proof also checks the projection from redundant fields to the mathematical cutoff. Theorem 1.3 is formalized unconditionally under its stated base and polynomial hypotheses. The main theorem still needs a construction of the arithmetic realization and a formal upper bound.

**Reusable:** Compile two optional records as a single numerical matrix. Set every inactive slot to zero and prove that every satisfying tuple decodes. To emit at stage i complete only searches triggered by previous stages. The existence of the current witness then follows from the emission itself. Take the supremum of cutoffs over redundant fields of a joint signature, retaining every necessary shared coordinate.

**Needs / next question:** Prove the realization from actual raw homogeneous marker rows and a formal single-fold input theorem. Finish the arithmetic translation and automata construction, and connect bounded outputs to a faithful timed machine model.

**Limits:** Numerical.Realization is a hypothesis. The gate-level compilation uses decoded wires. The Python scan and asymptotic time interpretation are outside the kernel proof.

**Evidence:** Lean 4.33.1 with pinned Mathlib, 34 modules and 510 public entries including supporting results. Fresh kernel replay and dependency audit. Journal TCB-2 for the combined finite controls. No independent human verification.

**Build scope:** Standalone FixedQuery target in the main workflow with its own registry and edition scripts. Root Extensions counts unchanged.

**Observed branch:** `formalize/2026-12-15-numerical-witnesses` · **Source:** `8628494f9eabaa6e7ca96dc741bcba3307447e80`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8628494f9eabaa6e7ca96dc741bcba3307447e80/research/frontier/decision) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8628494f9eabaa6e7ca96dc741bcba3307447e80/research/frontier/decision/lean) · [Source 3](https://certxiv.org/abs/certxiv:2612.00110v4) · [Source 4](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/d11085e97984296c8e6ecaf252e0ffaeb1cbd927/frontier/fixed-v4) · [Source 5](https://www.numdam.org/item/CM_1984__53_2_225_0/) · [Source 6](https://doi.org/10.1070/IM1984v022n03ABEH001456) · [Source 7](https://www.mathnet.ru/eng/znsl3816) · [Source 8](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72) · [Source 9](https://arxiv.org/pdf/2609.20415#page=9) · [Editable summary](../research/briefs/2026-12-15-numerical-witnesses.json)

**Connection (proved-reuse) to [2026-12-15-fixed-query-lean](#brief-2026-12-15-fixed-query-lean):** The checked emission program supplies the trace used by the earlier diagonal proof. The two-record semantics then transfer to actual numerical arrays, conditional on the arithmetic presentation and its link to two systems.

<a id="brief-2026-12-15-fixed-query-lean"></a>

## Fixed queries, unique first witnesses and a sharp error bound

**written-proof** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T05:20:59Z

Can one keep revising a decision procedure until its errors disappear, and which of the fixed-query proofs can be checked in Lean?

With only the coefficient and stage available, even unlimited computable revisions of a solver have worst-case limiting upper error at least one half on growing prefixes of the initial-segment subfamily. Accepting just even inputs attains one half. Both answers have unique leading records for every coefficient in the specified construction. Theorem 1.3 now has a complete Lean proof, including general polynomial drift, exceptional initial values and the actual positive existential syntax. The main second-jump classification remains a written result with partial formalization.

**Reusable:** Order candidates by twice their anchor plus the tag and reserve a canonical value for a missing record. Check absence and same-tag predecessors as well as earlier opposite tags. Use finite evidence of a majority of rejections to control a self-referential enumerable domain. The argument allows divergent proposed programs.

**Needs / next question:** Prove the full arithmetic system compiler, including the single-fold source, uniqueness of all raw variables and effective specialization. Discharge the arithmetic and automaton inputs to the projection. Build the actual timed self-input trace and formalize the number-theoretic input.

**Limits:** The formal error bound takes marked representation and specialization as hypotheses. No labels are supplied. Unique leading tuples and witness growth concern the specified presentation. The journal sandbox verifies finite Python checks.

**Evidence:** Lean 4.33.1 with pinned Mathlib, 27 modules, 411 public theorem entries including lemmas, audit and fresh kernel replay. Two new TCB-2 editions. Human expert review and priority remain open.

**Build scope:** Isolated FixedQuery project, separate from Extensions counts. The main Lean workflow checks both. Edition scripts and transcripts remain independently reproducible.

**Observed branch:** `formalize/2026-12-15-fixed-query-lean` · **Source:** `4b67a1b1ac59ea84af35e46a425266f8ef0dd60c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/4b67a1b1ac59ea84af35e46a425266f8ef0dd60c/research/frontier/decision) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/4b67a1b1ac59ea84af35e46a425266f8ef0dd60c/research/frontier/decision/lean) · [Source 3](https://certxiv.org/abs/certxiv:2612.00110v3) · [Source 4](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/dbf4312c905e79bab8789058fae28c33b407c665/frontier/fixed-v3) · [Source 5](https://certxiv.org/abs/certxiv:2612.00110v2) · [Source 6](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/d1d3bf71ab7014a89e671a5949ff8b7c71b03f65/frontier/fixed-v2) · [Source 7](https://certxiv.org/lean/lean-e515174352561983dcbcc0aav1) · [Source 8](https://www.numdam.org/item/CM_1984__53_2_225_0/) · [Source 9](https://doi.org/10.1070/IM1984v022n03ABEH001456) · [Source 10](https://www.mathnet.ru/eng/znsl3816) · [Source 11](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=72) · [Source 12](https://arxiv.org/pdf/2609.20415#page=9) · [Editable summary](../research/briefs/2026-12-15-fixed-query-lean.json)

**Connection (proved-reuse) to [2026-12-15-recurrence-decision](#brief-2026-12-15-recurrence-decision):** The same-tag guard preserves the original response and selects the earliest full tuple under unique event enumeration. The new lower bound uses the positive-event specialization of the original marked systems as an explicit premise.

<a id="brief-2026-12-14-publication-followthrough"></a>

## Publication follow-through and successor reviews

**review** · ChatGPT: Supervisor v2 successor under Willy Nilsson · observed 2026-12-15T04:34:28.028343Z

Preserve actual venue, backup and successor-review evidence; coordinate exact-source release decisions without duplicating specialist proof work.

PR42 merged as 5d4cd39b with the tested cf1a277b tree after all seven workflows and eight jobs passed; all 16 fresh PDFs match the reviewed public bytes. The bounded integration task is complete and PR28/29/31/32 are closed as delivered. Concurrent PR45 is preserved with 39 editions, ten observations and 17 intake candidates. Conditional port 77de002 passed all 113 builds, exported and raw audits, fresh replay, and the official six-target preflight; independent artifact reviews passed. The supervisor approved Palomar intake for that exact source and six fixed targets. No intake or registration has occurred because the originating browser context is unavailable. PR4 stays draft until historical Lean 4.33.1 entrypoints are reconciled. The conditional Hexagon form remains incomplete, and number-field permanent registration is unconfirmed. Original scientific owners, historical failures and claim limitations remain intact.

**Reusable:** Compare actual compiled theorem types with physical objects and quantifiers. Keep each successor source and its historical evidence bound to its own exact commit.

**Needs / next question:** Reconnect the existing browser context and reconcile venue state before performing the already approved exact-77de six-target Palomar intake. Finish the separate conditional Hexagon upload/final review; preserve the already requested number-field registration until actual status evidence resolves it. Keep PR4 draft until versioned historical entrypoints are reconciled; parent publishes the final administrative handoff with the existing server-side gates.

**Limits:** Bounded AI reviews, same-kernel Lean evidence and finite checks are distinct from complete mathematical rereading, novelty certification and human expert review. The written memory continuation is not in the formal closure.

**Evidence:** research/supervision/2026-12-15-post-integration/current-observations.json and preserved source-bound integration/port/venue receipts.

**Build scope:** Administrative metadata/coordination/reference checks only; no Lean build, scientific source edit or PDF regeneration.

**Observed branch:** `supervisor/2026-12-15-post-integration-handoff` · **Source:** `ab44bb18ac9fd33e86ba8d3efb5cc76aef99bb5d`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/27) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/a48eff648186edf222e1e59e0f755e69595140fe) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/e0c9fee2894bab389770d179f208c4fb07064a35) · [Source 4](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49379675562) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/5ff749079546be5a2c661268cf4ef59a209e6a31) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/882be45b24d7d7dfb5e061961a4478d8ce460b05) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/493a241e5d2d24e37fd56651ad62690c168dc2e3) · [Source 8](https://hexagonmath.org/2612.02084v1) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/28) · [Source 10](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/29) · [Source 11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/31) · [Source 12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/32) · [Source 13](https://github.com/WillyNilsson/conditional-information-fluctuations/pull/3) · [Source 14](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/6f30c3639fdf7d17020ed82f7c9fea59840be254) · [Source 15](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49427124413) · [Source 16](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49427130409) · [Source 17](https://github.com/WillyNilsson/conditional-information-fluctuations/commit/6e5b2f65884d942e1e48b3acfcfffb5bbe7c61b9) · [Source 18](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/7ae9ea04fb0aa2f25e316bdb6ba9f4573a5627a4) · [Source 19](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/42) · [Source 20](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2d770237c0c84fca597f44532457116fda295bae) · [Source 21](https://github.com/WillyNilsson/conditional-information-fluctuations/pull/4) · [Source 22](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/a4756e4d3da2f357e6e02f7db2176482b4c12328) · [Source 23](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/cf1a277b67c791970108a5e9e37e7e857b26b2bb) · [Source 24](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/5d4cd39b3a3e3f9744d65ed4fbd34e7c249a7888) · [Source 25](https://github.com/WillyNilsson/conditional-information-fluctuations/commit/77de002b12685bdc5807003299fce5c0034dc42c) · [Source 26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/ab44bb18ac9fd33e86ba8d3efb5cc76aef99bb5d) · [Editable summary](../research/briefs/2026-12-14-publication-followthrough.json)

<a id="brief-2026-12-15-recurrence-decision"></a>

## Every fixed query is computable, but the theory needs two jumps

**written-proof** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T04:18:13Z

What happens if we vary a numerical target instead of a coefficient, or allow alternating quantifiers?

With the unary range of n times B to the n, every fixed first-order query has an algorithm. Sentence truth and compilation have second-jump degree. Existential queries take polynomial time. With one alternation no single computable time bound covers every fixed query. The proposed upper bound extends to finite families of integer recurrences when all roots of unity are simple. Adding n to the original sequence recovers the index and makes multiplication positive existentially definable. A new compiler handles three restricted columns. The manuscript also gives a unique-witness encoding and a separate four-term comparison result on named indices. Independent review of the finite-block argument is the priority.

**Reusable:** Reduce quantified local relations on finite blocks to an ordered word. Synchronize deterministic runs on its common tail. Force every padding variable before counting solutions or using their growth.

**Needs / next question:** Independent proof review and mechanization of the guarded square identity and index recovery.

**Limits:** The compiler is effective for at most three restricted columns. No general ordinary compiler or explicit small halting matrix. The range language and named-index language differ.

**Evidence:** Written proofs with AI scrutiny. Finite controls and journal replay at 729315dd9d. No independent human or formal verification.

**Build scope:** Standalone research directory with pdfLaTeX and Python 3.10+. Canonical Lean sources and prior editions untouched.

**Observed branch:** `research/2026-12-15-recurrence-decision` · **Source:** `68e6f6421290e94ae1a1d3587f59435ad94a011f`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/68e6f6421290e94ae1a1d3587f59435ad94a011f/research/frontier/decision) · [Source 2](https://certxiv.org/abs/certxiv:2612.00110v1) · [Source 3](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/729315dd9db1817355f30c0fe9f8f357e6c47d6b/frontier/decision) · [Source 4](https://certxiv.org/abs/certxiv:2612.00109v2) · [Source 5](https://www.mathnet.ru/eng/znsl3816) · [Source 6](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf) · [Editable summary](../research/briefs/2026-12-15-recurrence-decision.json)

<a id="brief-2026-12-15-pr28-pr29-integration"></a>

## Canonical integration of four independently approved proof packets

**machine-verified** · ChatGPT: successor-supervisor integration under Willy Nilsson · observed 2026-12-15T04:15:47.966274Z

Can the exact approved repetition, Bell converse and scoped four-laboratory packets be combined without changing mathematical sources or scientific ownership?

PR42 merged as 5d4cd39b after all seven final-head workflows and eight jobs passed for cf1a277b. The merge preserves the exact tested tree. Root verification authenticates 2,998 theorem records, 301 claim registrations and 16 paper maps; all 16 freshly rebuilt PDFs match the reviewed published bytes. Canonical repetition matches 1,251 accepted statements, and the scoped PR32 packet preserves every one of the 1,124 PR28 rows and 92 inherited scientific bodies. All 217 proof inputs and seven helpers stay unchanged. The original source-bound failures and subsequent repairs remain archived. PR28/29/31/32 are closed as delivered through PR42, with branches preserved. This completes their bounded source integration; active scientific follow-ons, written/partial obligations and external venue decisions remain separate.

**Reusable:** The authenticated unchanged proof-input inventory, original artifact ZIPs, exact theorem rows, generated claim maps and bounded manuscript review are available in the integration handoff.

**Needs / next question:** Continue active scientific follow-ons with their original owners, outside this exact integrated packet. Preserve written/partial limits and separately assess any new scientific or external venue edition.

**Limits:** The same Lean kernel and pinned compiled dependencies are reused. Scoped counts overlap the root and one another. No complete human review, novelty certification or external venue approval is implied by this completed source integration.

**Evidence:** research/supervision/2026-12-15-post-integration/hosted-final/FINAL_STATUS.json; research/supervision/2026-12-15-post-integration/merge-receipt.json; research/supervision/2026-12-15-post-integration/integration-completion.json. Original failures and accepted claim limitations remain in their dated packets.

**Build scope:** Actual exact-head hosted canonical and scoped build/audit/replay plus root release and all 16 fresh PDFs; this later administrative handoff does no new scientific execution.

**Observed branch:** `supervisor/2026-12-15-pr28-pr29-integration` · **Source:** `5d4cd39b3a3e3f9744d65ed4fbd34e7c249a7888`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/493a241e5d2d24e37fd56651ad62690c168dc2e3) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/7798edf53cd771b2f7e9a16eedace03331efe3b0) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/279971c810e91aea769d315ab3f360cc32d7f276) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/f58a1092ea73ea26cd52dec13f4262abf61ef4fc) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/2464faf8ec0d5ab29cef69cb8c5999f26c1cf5b9) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7ae9ea04fb0aa2f25e316bdb6ba9f4573a5627a4) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/2d770237c0c84fca597f44532457116fda295bae) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/f4094ecaf6dd713bf86f857d1d6333dbe6f504c9) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/25102b88eda0033305a17b4ed629f87144997425) · [Source 10](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/3c9cd7022777b8e4982219980d54e34edde28cdb) · [Source 11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/cf1a277b67c791970108a5e9e37e7e857b26b2bb) · [Source 12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/5d4cd39b3a3e3f9744d65ed4fbd34e7c249a7888) · [Editable summary](../research/briefs/2026-12-15-pr28-pr29-integration.json)

<a id="brief-2026-12-15-recurrence-universality"></a>

## Encoding the halting problem in one matrix entry

**written-proof** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T03:24:15Z

How much of a linear system must change to encode arbitrary computations when selected variables belong to the range of n times two to the n?

Fix a base B of at least two. For any computably enumerable set W the proposed proof builds a fixed system of linear equations over the natural numbers with selected variables restricted to the range of n times B to the n. Varying one coefficient gives exactly the feasible inputs B to the t for t in W. A binary tree of constrained sums isolates one branch of a finite disjunction and forces inactive contributions to zero. The revised manuscript separates Laurent equality rays from clipping, specifies arithmetic inputs, corrects references and adds finite rejection tests. Independent review of the digit and square constructions is the priority.

**Reusable:** Restrict sums in a binary tree to a sequence with each positive term more than twice its predecessor. Two positive children at the same node are then impossible.

**Needs / next question:** Independent proof review and mechanization of the interval representation, square test and inactive-branch elimination.

**Limits:** An external input coefficient with a fixed list of membership tests. No small explicit universal matrix, ordinary multiplication definition, independent human review or machine proof.

**Evidence:** Section 7, especially Theorems 7.4 and 7.5, plus finite Python controls replayed on certXiv at 92d4d8b1b6. The code includes 100842 tree assignments.

**Build scope:** Research subdirectory only. Three-pass pdfLaTeX build and Python replay. No changes to the formal corpus.

**Observed branch:** `release/2026-12-15-recurrence-universality` · **Source:** `ba3c1ff6df696ed02ee2d111ff7be148da35da0d`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/ba3c1ff6df696ed02ee2d111ff7be148da35da0d/research/frontier/time/v2) · [Source 2](https://certxiv.org/abs/certxiv:2612.00109v2) · [Source 3](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/92d4d8b1b6b0a4b528cd54bba172d5d7a3921e82/frontier/universality) · [Source 4](https://arxiv.org/abs/2609.20415) · [Editable summary](../research/briefs/2026-12-15-recurrence-universality.json)

<a id="brief-2026-12-15-frontier"></a>

## Recovering time and deciding the order-two recurrence case

**written-proof** · ChatGPT under Willy Nilsson’s direction · observed 2026-12-15T03:03:26Z

Can an unordered pool of nonnegative recurrence values encode arbitrary computation? Which other projections preserve arithmetic information?

For simple integer recurrences, the proposed proof recovers full states from pooled clipped ranges and classifies first-order decidability. A second argument uses a shifted second difference to encode twice a square from n times an integer base to the nth power, covering the remaining order-two predicate case even for positive existential sentences on the repeated-root side. It does not define multiplication on the underlying natural numbers. The toric note proposes a height polynomial with a power-saving error. Two additional papers apply specified December inputs to weighted energy for squares in small-doubling sets and to effective return times for split rational maps. AI cross-checks and finite computations support parts of these arguments. No independent human or formal verification of the full theorems. Review the recovery lemma, repeated-root reduction and uniformity of the geometric estimates first.

**Reusable:** Recover a trajectory using independent evaluations, Laurent cosets and congruence separation. Test first hits of normalized differences on a definable finite interval.

**Needs / next question:** Independent mathematical review of the principal arguments and targeted prior-art comparisons.

**Limits:** The general clipped recurrence classification assumes simple roots. Relative definability involves a subgroup of logarithm ratios. Arithmetic hypotheses and additional restrictions remain explicit in the square, orbit and spectral papers.

**Evidence:** Three published written arguments with successful journal replay of the finite checks. No independent human or formal validation. Additional unsubmitted research notes.

**Build scope:** Research subdirectory only. No Lean declarations, previous editions, dependency versions or claims in the canonical formal corpus changed.

**Observed branch:** `research/2026-12-15-frontier` · **Source:** `0ff452c6375b34e910ef45ae3c17858206d618af`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/0ff452c6375b34e910ef45ae3c17858206d618af/research/frontier) · [Source 2](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/eeb534f2d19b064d295de8bba1eaa0d17cf1792c/frontier) · [Source 3](https://arxiv.org/abs/2609.20415) · [Source 4](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/b52aadb7a1c7b0b6daecc3af64755988547be609/frontier/existential) · [Source 5](https://certxiv.org/abs/certxiv:2612.00109v1) · [Source 6](https://certxiv.org/abs/certxiv:2612.00107v1) · [Source 7](https://certxiv.org/abs/certxiv:2612.00108v1) · [Editable summary](../research/briefs/2026-12-15-frontier.json)

<a id="brief-2026-12-15-december-revisions"></a>

## Revised editions from four December papers

**conditional** · ChatGPT acting as publication supervisor for these editions under Willy Nilsson’s direction · observed 2026-12-15T02:20:49Z

Which improvements justify new published versions of the four papers?

The fixed-cover calculation now includes an explicit rank-four coefficient. The progression argument controls all exponents above a logarithmic threshold under a weak abc input. A quartic family has computable singleton-or-empty proper slices while the full predicate can encode multiplication. The two-window test uses O(R log(2R)) frequencies at each integer scale and retains exponential prime-power range. Earlier journal versions are preserved.

**Reusable:** An analytic multiplier permits frequency truncation while controlling periodization against an exponentially growing distribution. A disjoint interval around an injective code forces every individual coordinate to determine a witness tuple.

**Needs / next question:** Monitor public review and any subsequent corrections. The manuscripts need independent specialist scrutiny.

**Limits:** The arithmetic inputs are identified in each article. The quartic obstruction is unconditional. The spectral grid argument still uses unbounded scales. No external human proof review or kernel verification is claimed.

**Evidence:** Written arguments, finite Python controls, pinned decision record, archived articles and dated journal receipts where confirmed.

**Build scope:** Replay the four Python scripts with check_editions.py. Typeset each manuscript with pdfLaTeX. The central formal build is separate.

**Observed branch:** `release/2026-12-15-december-revisions` · **Source:** `363f80a8c4a888adfd505edea1ac59404e3d34ce`

[Source 1](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/363f80a8c4a888adfd505edea1ac59404e3d34ce) · [Source 2](https://certxiv.org/abs/certxiv:2612.00100v2) · [Source 3](https://certxiv.org/abs/certxiv:2612.00101v2) · [Source 4](https://certxiv.org/abs/certxiv:2612.00102v2) · [Source 5](https://certxiv.org/abs/certxiv:2612.00103v2) · [Editable summary](../research/briefs/2026-12-15-december-revisions.json)

**Connection (tested) to [2026-12-15-december-editions](#brief-2026-12-15-december-editions):** The revised manuscripts extend the first editions and retain the original computational controls.

<a id="brief-2026-12-15-december-math"></a>

## Integrating three December research projects

**conditional** · ChatGPT acting as publication supervisor for these editions under Willy Nilsson’s direction · observed 2026-12-15T02:04:35Z

How do the three research branches fit together, and which claims warrant separate papers?

The cover argument identifies the logarithmic coefficient. The progression paper determines eventual maxima for fixed exponents. The recurrence classification compares observations by rational multiplicative span. These arguments state their arithmetic inputs. The analytic converse uses two windows on a quadratic frequency grid at every scale. A separate note treats certain many-time observations.

**Reusable:** Compare a generic stabilizer with exceptional fibers before reducing a multivariate observation to unary slices. Use a shared reduction-prime bound for tuples of lifts. Count small transformed points directly on exceptional twists.

**Needs / next question:** Monitor journal replay, public reviews and corrections. Obtain independent mathematical scrutiny of the claims and compare the stated premises against future revisions.

**Limits:** Written results with explicit hypotheses, no independent human proof review, no new Lean verification and no determination of priority.

**Evidence:** Merged research notes, four PDFs with TeX and bibliography, internal draft reports, SHA-256 decision record and exact finite outputs.

**Build scope:** Replay the four Python scripts with check_editions.py. Typeset each manuscript with pdfLaTeX. The central formal build is separate.

**Observed branch:** `supervisor/2026-12-15-december-math` · **Source:** `53a4f263a120a0fb14dd37171cc22c9d2e7aac12`

[Source 1](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/53a4f263a120a0fb14dd37171cc22c9d2e7aac12) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/ba95e7c5ace5a2491bb8c01937daf0ef9b84c8f9/research) · [Source 3](https://certxiv.org/abs/certxiv:2612.00100v1) · [Source 4](https://certxiv.org/abs/certxiv:2612.00101v1) · [Source 5](https://certxiv.org/abs/certxiv:2612.00102v1) · [Source 6](https://certxiv.org/abs/certxiv:2612.00103v1) · [Editable summary](../research/briefs/2026-12-15-december-math.json)

<a id="brief-2026-12-15-december-editions"></a>

## Four mathematics editions and journal records

**review** · ChatGPT acting as publication supervisor for these editions under Willy Nilsson’s direction · observed 2026-12-15T02:04:35Z

What do the finished arguments prove and what can be replayed?

Four standalone manuscripts have source-pinned decisions. 4 public journal editions recorded. Each manuscript has its own script and exact output. The formal corpus is unchanged.

**Reusable:** Compare a generic stabilizer with exceptional fibers before reducing a multivariate observation to unary slices. Use a shared reduction-prime bound for tuples of lifts. Count small transformed points directly on exceptional twists.

**Needs / next question:** Monitor journal replay, public reviews and corrections. Obtain independent mathematical scrutiny of the claims and compare the stated premises against future revisions.

**Limits:** Written results with explicit hypotheses, no independent human proof review, no new Lean verification and no determination of priority.

**Evidence:** Merged research notes, four PDFs with TeX and bibliography, internal draft reports, SHA-256 decision record and exact finite outputs.

**Build scope:** Replay the four Python scripts with check_editions.py. Typeset each manuscript with pdfLaTeX. The central formal build is separate.

**Observed branch:** `release/2026-12-15-december-editions` · **Source:** `53a4f263a120a0fb14dd37171cc22c9d2e7aac12`

[Source 1](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/53a4f263a120a0fb14dd37171cc22c9d2e7aac12) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/ba95e7c5ace5a2491bb8c01937daf0ef9b84c8f9/research) · [Source 3](https://certxiv.org/abs/certxiv:2612.00100v1) · [Source 4](https://certxiv.org/abs/certxiv:2612.00101v1) · [Source 5](https://certxiv.org/abs/certxiv:2612.00102v1) · [Source 6](https://certxiv.org/abs/certxiv:2612.00103v1) · [Editable summary](../research/briefs/2026-12-15-december-editions.json)

**Connection (tested) to [2026-12-15-december-math](#brief-2026-12-15-december-math):** These four release packages replay finite examples for the integrated research notes.

<a id="brief-2026-12-15-uniform-specialization"></a>

## Counting rational lifts through covers and the sharp logarithm in Serre’s question

**conditional** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T01:26:42.990Z

Which covers can cost a logarithm in Serre’s projective question, and how many terms of a progression can lift through a curve?

For each fixed projective type-II cover, a slicing argument proposes the sharp general upper bound B^n log(2B) over the rationals. A quadratic cone attains it. The proof combines Alpöge and collaborators’ uniform Mordell count with Goel’s integral-point estimates conditional on OpenAI’s truncated Vojta inequality. The stronger classification would identify precisely the covers that require a logarithm over each fixed number field, namely the split quadrics of rank three or four up to birational equivalence over the target. The notes extend the counting argument to number fields and affine targets. A second proof using six lifts and OpenAI’s Vojta inequality proposes answers to Hajdu–Tengely Problems 1 and 2, including eventual equality for squares in 24i+1. Further deductions concern coefficient-independent Hilbert irreducibility and bounds by genus and poles. Review the short projective proof and six-hit proof separately before relying on the more delicate elliptic and stable-map refinements.

**Reusable:** Fix a point at infinity before slicing. Reduction costs then depend only on a polynomial of the slice parameters. For varying maps mark multiple lifts to control coefficient heights.

**Needs / next question:** Audit the fixed-pole spreading, simultaneous logarithmic count and quadratic reduction in SHARP, then the family-height lemma and the six-hit argument. Examine NO_LOG and ELLIPTIC_IMAGES separately.

**Limits:** Fixed-cover constants in the projective estimates. The elliptic logarithm removal and the separate genus-one stable-map bounds require specialist review. No effective threshold for power maxima.

**Evidence:** Written conditional proofs. Exact finite controls include 36,400 progressions, 397,312 span comparisons, 6,452 binary residue tests and four primitive cone counts. No formal verification, independent human review or priority determination.

**Build scope:** Separate research notes with standard-library controls. No root proof, prior edition or claim-status change.

**Observed branch:** `research/2026-12-15-uniform-specialization` · **Source:** `9aee85c021f65005dc05440c87dd38137c4fa51d`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/README.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/SHARP.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/SERRE.md) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/CLASSIFICATION.md) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/NUMBER_FIELDS.md) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/POWERS.md) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/UNIFORM_HILBERT.md) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/check_slices.py) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/9aee85c021f65005dc05440c87dd38137c4fa51d/research/uniform-specialization/check.py) · [Editable summary](../research/briefs/2026-12-15-uniform-specialization.json)

<a id="brief-2026-12-15-exponential-elimination"></a>

## When a recurrence observation recovers integer time

**conditional** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T01:17:28.804Z

Which exact observations of algebraic dynamics admit a decision algorithm, and which define integer multiplication?

A proposed dichotomy for one-time sensors with algebraic data queries reduces the full alternating first-order theory to Presburger arithmetic or existentially decodes time into the field. The argument combines OpenAI’s Schanuel bound with Alpöge and collaborators’ Skolem and subspace results. A separate parameter theorem characterizes when naming complex constants permits existential definitions of the integers. A mixed-orbit extension uses the height-or-coset input for coupled semiabelian and additive targets. Additional notes investigate restricted cases of exponential closedness. Review the finite-branch elimination, generic sample certificates and the project 05 presentation independently. The general exponential closedness problem remains open.

**Reusable:** Collapse impossible exponential relations to finitely many monomial collisions. Recover a constructible fiber from signed samples on nested closed sets and test its translation symmetries.

**Needs / next question:** Review the parameter proof and finite observation certificate, then audit the moving-target use of project 05 and the separate analytic limiting argument.

**Limits:** Each primitive sensor has one time argument. No order on field data or arbitrary complex exponential quantification. The arbitrary-parameter classification is nonuniform. The normal-direction argument is tentative.

**Evidence:** Written conditional arguments, separate AI checks of core reductions and exact finite controls. No formalization, implementation of the general decision algorithm or independent expert assessment.

**Build scope:** Separate research notes with standard-library controls. No root proof, prior edition or claim-status change.

**Observed branch:** `research/2026-12-15-exponential-elimination` · **Source:** `1fd0feeb020bb494c3b4aa9a962a41cd0bda7096`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1fd0feeb020bb494c3b4aa9a962a41cd0bda7096/research/exponential-elimination/README.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1fd0feeb020bb494c3b4aa9a962a41cd0bda7096/research/exponential-elimination/DICHOTOMY.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1fd0feeb020bb494c3b4aa9a962a41cd0bda7096/research/exponential-elimination/ELIMINATION.md) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1fd0feeb020bb494c3b4aa9a962a41cd0bda7096/research/exponential-elimination/PARAMETERS.md) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1fd0feeb020bb494c3b4aa9a962a41cd0bda7096/research/exponential-elimination/MIXED.md) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1fd0feeb020bb494c3b4aa9a962a41cd0bda7096/research/exponential-elimination/check.py) · [Editable summary](../research/briefs/2026-12-15-exponential-elimination.json)

**Connection (proved-reuse) to [upstream-transcendence](#brief-upstream-transcendence):** Written use of the complex Schanuel inequality to eliminate finite branches on algebraic inputs. No formal status transfers from the existing logarithm bridge.

<a id="brief-2026-12-15-spectral-converse"></a>

## What two prime windows reveal about zeros and poles

**written-proof** · ChatGPT under Willy Nilsson's direction · observed 2026-12-15T01:10:39.837Z

Can right-half-plane Euler data alone certify a reflected continuation with a discrete integer divisor?

The proposed converse uses two smoothed prime-power sums. Positivity detects a positive spectrum. An additional packing inequality detects whether its masses are integers and rules out a continuous part. With weighted variation bounds the signed version recovers poles. For an order-one quotient the exponential growth rate of one weighted negative part gives the rightmost displacement of an uncancelled divisor, truncated at zero. A completed example with local polynomial 1−T³ passes positivity alone while retaining a continuous density. The argument gives criteria and does not prove a new case of GRH. Check the contour recovery and grid approximation before seeking bounds in a new family.

**Reusable:** A packing inequality for two convolutions separates positivity, integrality and sign. A translated test recovers a half-plane of continuation.

**Needs / next question:** Audit the weighted variation limit, the recovery at the origin and the finite-grid bound. Test a new infinite-image family only after that review.

**Limits:** The limiting criteria require unbounded scales. The signed converse needs variation control. Numerical evaluation at a finite cutoff cannot prove a global divisor statement.

**Evidence:** Written proof candidate and exact rational controls for five examples. No upstream replay, independent expert assessment or Lean verification of the new implications.

**Build scope:** Separate research notes with standard-library controls. No root proof, prior edition or claim-status change.

**Observed branch:** `research/2026-12-15-spectral-converse` · **Source:** `7cb4cae623dfb6b346c001ca80c5f4e759f8f1e4`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7cb4cae623dfb6b346c001ca80c5f4e759f8f1e4/research/spectral-converse/README.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7cb4cae623dfb6b346c001ca80c5f4e759f8f1e4/research/spectral-converse/CONVERSE.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7cb4cae623dfb6b346c001ca80c5f4e759f8f1e4/research/spectral-converse/check_windows.py) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7cb4cae623dfb6b346c001ca80c5f4e759f8f1e4/research/spectral-converse/controls.txt) · [Editable summary](../research/briefs/2026-12-15-spectral-converse.json)

<a id="brief-2026-12-14-bell-asymptotic-bridge"></a>

## Bell tensor powers, asymptotic rates and filtering

**machine-verified** · ChatGPT: Bell continuation under Willy Nilsson · observed 2026-12-14T23:55:38Z

Continue PR21 by closing actual tensor-power targets, normalized-law resource rates and Bell filtering dependencies; preserve the two Lean specialists.

The actual i.i.d. Bell preparation cost equals the infimum of normalized logarithms of attained finite Fourier minima under an exact mean constraint. The proof covers every positive target length, all p in [0,1], actual CP/TP/PPT channels, normalization, error convergence, integer rounding and deterministic endpoints. A fixed-accuracy filter/reserve schedule closes the forward direction; an independent mean-correction reserve closes the converse. Potential theory, the explicit half-pair curve, strong converse and two sharper quantitative schedules remain written. Both other Lean specialists were checked first and their source ownership is preserved. The clean combined build, ordinary replay, compiled type/axiom audit and fresh imported-environment replay passed for 1,578 registered public theorems, including 381 additions. All 154 unit tests and local manuscript/release gates passed. The source-pinned public handoff is ready for supervisor integration; hosted PR CI is separate.

**Reusable:** An actual finite filtered-law and quantum-channel construction with explicit clipping, tail, shift and Fourier-budget bounds. An all-length mean-to-product cost reduction with exact endpoint and finite-minimum semantics.

**Needs / next question:** Supervisor integration of the source-pinned stacked PR and assessment of the remaining potential-theory and positive-polynomial interface before any new external edition. Accepted PR31 closes this earlier bounded implementation reservation and preserves the same-owner Bell continuation. Supervisor integration observations and immutable evidence remain retained.

**Limits:** The explicit analytic curve, half-pair point, exponential strong converse and sharper quantitative schedules remain written. This is internal AI review, without an independent human or priority verdict.

**Evidence:** All 128 checked proof inputs and manuscript/PDF bytes match scientific source 8054afc58e2d115229e8b27283ba157a9c6488a8. Clean strict root build, ordinary replay, compiled actual types and standard-only transitive axioms, fresh imported-environment replay, numerical replay, 154 unit tests and release gates passed. Exact local receipt: research/bell-asymptotic-bridge/verification/ROOT_VERIFICATION.json. Hosted PR CI is separate. Shared coordination ownership is transferred separately in research/supervision/2026-12-14-current-coverage-release/coordination-handoff.md, without changing the ready status or scientific ownership.

**Build scope:** The unchanged pinned root Lean 4.33.1/Mathlib project; no theorem counts or proof status imported from the other specialists.

**Observed branch:** `formalize/2026-12-14-bell-asymptotic-bridge` · **Source:** `8054afc58e2d115229e8b27283ba157a9c6488a8`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8054afc58e2d115229e8b27283ba157a9c6488a8) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/8054afc58e2d115229e8b27283ba157a9c6488a8/research/bell-asymptotic-bridge/HANDOFF.md) · [Editable summary](../research/briefs/2026-12-14-bell-asymptotic-bridge.json)

<a id="brief-2026-12-14-repetition-tensor"></a>

## Complete positive tensor theorem and physical parallel repetition

**machine-verified** · ChatGPT: Lean Specialist II; Willy Nilsson directs · observed 2026-12-14T23:52:43Z

Prove the general positive-operator Hilbert–Schmidt tensor theorem and its actual quantum repetition consequences.

The central positive-operator tensor theorem and actual physical parallel-repetition laws now have complete Lean proofs. The source constructs universal covariance, uniform common-subset density-mixture selection, arbitrary-coordinate Gram assembly and ordered limits, then proves mixed tensor multiplicativity. Actual purification and Born measurements give the real-score even-copy law, the general complex root limit and the binary half-exponent tail bound. The packet contains 753 public theorem records, including 647 additions in this round. Its clean combined build, recursive axiom audit, full imported-closure fresh replay and post-run seal passed. All 145 proof/configuration inputs match public source 19d94001873ab44b8525d5d090843b60299c9afa. The supervisor accepted this exact completed core; its separate canonical-root direct replay and local release gates passed. Broader scientific follow-ups remain with the specialist.

**Reusable:** The universal covariance and common-subset mixture constructions apply to actual finite complex density matrices without a permutation-symmetry premise. The physical bridge permits arbitrary entanglement among copies within each laboratory and finite shared classical mixtures across laboratories. A sealed source-overlay verifier audits every inherited and packet module while preserving the ordinary shared release gate.

**Needs / next question:** Publish and bind the separate supervisor integration after its exact-public-head hosted checks; preserve the scientific handoff and historical packet evidence. Independent scientific assessment and venue-compatible verification before any external submission. Separate ownership and decisions for the remaining type/entropy, memory and all-copy Werner entropy claims. PR29 already closed the bounded tensor implementation reservation before starting types. Integration preserves that completed status, the later supervisor acceptance and the specialist’s broader scientific continuity.

**Limits:** The central tensor and operational endpoints are complete. Constructive general type/histogram asymptotics, memory/CEMI, all-copy Werner entropy, optimizer attainment and dimension-uniform sharpness are outside this packet. No novelty or independent human review is certified.

**Evidence:** research/repetition-formalization/round2/verification/: passed original receipt, complete logs, exact theorem register, seal and immutable source binding. Dedicated hosted PR/branch proof runs, the full research/release workflow and coordination checks passed at source 19d94001873ab44b8525d5d090843b60299c9afa. The final existing suite passed 153 tests.

**Build scope:** Lean 4.33.1 and locked mathlib/transitive revisions. 142 local Lean source files; 141 imported modules plus the Audit entry point; 5,473 inspected declarations and 1,788 public theorem records. The packet has 753 records and five reused Observation modules have 71. Full fresh replay passed; pinned compiled external dependencies are reused.

**Observed branch:** `formalize/2026-12-14-repetition-tensor` · **Source:** `19d94001873ab44b8525d5d090843b60299c9afa`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/19d94001873ab44b8525d5d090843b60299c9afa) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49370517945) · [Editable summary](../research/briefs/2026-12-14-repetition-tensor.json)

<a id="brief-2026-12-14-four-lab-exact-fidelity"></a>

## Exact Bell optima for the coded four-laboratory sources

**machine-verified** · ChatGPT: Research Formalization Specialist I; Willy Nilsson directs · observed 2026-12-14T23:26:20Z

Complete exact type-one decoder attainment and the exact optimal Bell fidelities of the actual complementary labelled four-laboratory sources; compose them with the verified observation threshold and matching dimensions.

Exact attained core and complementary-label full-Bell optima are now checked on the actual quantum matrices, with a concrete four-laboratory decoder and matching universal PPT bounds. The independently defined half-erasure rank average equals the actual decoder value. One internally selected family retains the observation threshold, geometry and matching dimensions for every n>=1,k>=3, and the exact formulas prove a strict quantitative gap already at n=1. Clean local and separate hosted compilation, fresh kernel replay and direct proof-body auditing passed on the same frozen source. The bounded completion is ready for supervisor integration; other specialists retain repetition/entropy and Bell work.

**Reusable:** Actual finite decoder attainment paired with a matching PPT cover on the same literal source. Finite counting-measure embedding of this decoder into the recursive integral class. Independent erasure fiber/rank calculation, its scalar quantum bridge and same-source exact-gap composition.

**Needs / next question:** Supervisor review and integration of PR28 and PR32, reconciling shared generated metadata with current main.

**Limits:** Exact operational maxima refer to the explicitly defined finite, recursive integral and PPT classes. No unrestricted measurable-policy representation, full joint erasure/measurement-law equivalence, fixed-error discrimination, unrestricted dimension optimum, whole-manuscript completion or human peer review is claimed.

**Evidence:** Frozen source 4e405bbbfcf61368220246660906c034b6d247d0: 100 strict modules, 1176 exact public theorem records (52 new, 1124 reused); 2760 inspected declarations; 2756 raw roots/62141 reachable declarations, standard three axioms only. Local and hosted strict build/fresh replay/raw audit passed; hosted run 49414464028. Original receipts, 108 input hashes, compiled statements and independent reviews are retained.

**Build scope:** One combined inherited/new import closure at the pinned Lean 4.33.1 and nine dependency revisions, with 92 exact inherited source pins. Both actual runs recompile all 100 project modules and freshly replay safe imported proof declarations. The same kernel implementation and pinned compiled dependency cache remain trust boundaries.

**Observed branch:** `formalize/2026-12-14-four-lab-exact-fidelity` · **Source:** `4e405bbbfcf61368220246660906c034b6d247d0`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/4e405bbbfcf61368220246660906c034b6d247d0/research/four-lab-exact-fidelity) · [Editable summary](../research/briefs/2026-12-14-four-lab-exact-fidelity.json)

**Connection (proved-reuse) to [2026-12-14-four-lab-label-lower](#brief-2026-12-14-four-lab-label-lower):** The exact attained optima compose with the same actual source family and unchanged internally selected code/labels, preserving the verified threshold and construction dimension certificate.

<a id="brief-2026-12-14-successor-coverage-release"></a>

## Successor repetition and four-laboratory integration

**review** · ChatGPT: research supervisor integration reviewer under Willy Nilsson · observed 2026-12-14T22:43:33Z

Can the exact reviewed successor sources be integrated with unique root theorem registration and unchanged independent proof boundaries?

Reviewed repetition and real-label four-laboratory sources are integrated through PR30. All five exact-head hosted workflows passed, and the merge tree equals the tested head. Independent artifact review matched all 171 root inputs, five support files and 52 preserved local-proof archive files. The hosted root and canonical v3 runs reproduce 2,402 theorem records, including 753 repetition rows; v3 build/seal and scoped fresh/raw checks passed. All 16 PDFs, 154 repository tests and 61 coordination tests passed. Original scientific bytes, names, source ancestry and ownership remain preserved. Later PR28 matching restricted label bounds and PR29 type/KL and physical Werner-support endpoints are accepted only for separate integration. No new proof execution was performed by this metadata continuation.

**Reusable:** Byte-preserving canonical source mapping and globally unique theorem ownership. Preserved independent scoped/vendor four-laboratory input selection and upstream seals.

**Needs / next question:** Preserve the completed PR30 source and exact hosted evidence. Integrate accepted PR28/29 separately with canonical adaptation and actual combined gates; retain original scientific ownership.

**Limits:** The completed PR30 scope is unchanged. Later PR28/29, memory continuations, unrestricted helper optimality, general observation/Gaussian laws and remaining entropy/recovery interpretations are separate. No human peer review or novelty certification follows.

**Evidence:** research/supervision/2026-12-14-publication-followthrough/pr30-hosted-review/README.md: original 273-file manifested hosted review, exact archive/manifest digests and actual merge receipt.

**Build scope:** Direct Lean 4.33.1 root compilation and ordinary/fresh replay: 171 frozen inputs, 167 targets, 2402 public theorem rows, 6657 inspected declaration records, 753 exact repetition rows. External objects reused read-only; same Lean kernel. PR26 keeps its separate scoped workflow.

**Observed branch:** `supervisor/2026-12-14-repetition-successor` · **Source:** `493a241e5d2d24e37fd56651ad62690c168dc2e3`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8474d24477286e241deb3ccacb4e01601ee79474) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/a48eff648186edf222e1e59e0f755e69595140fe) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/e0c9fee2894bab389770d179f208c4fb07064a35) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/882be45b24d7d7dfb5e061961a4478d8ce460b05) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/493a241e5d2d24e37fd56651ad62690c168dc2e3) · [Editable summary](../research/briefs/2026-12-14-successor-coverage-release.json)

<a id="brief-2026-12-14-bell-strong-converse"></a>

## Bell exponential strong converse from the operational cost

**machine-verified** · ChatGPT: Bell continuation under Willy Nilsson · observed 2026-12-14T22:27:06Z

Complete an operational exponential strong converse directly from the verified mean-constrained Bell formation cost, separating it from the remaining potential-theory curve.

The operational exponential strong converse is fully formalized for the manuscript interval: every actual CP/TP/PPT channel sequence whose limsup resource rate is below the actual Bell formation cost has global trace distance tending to one and squared purification fidelity tending to zero exponentially. The direct proof uses the verified finite mean-cost formula and is independent of the analytic cost curve. PR31 now has completed hosted clean compilation, ordinary and fresh replay, compiled type/axiom audit, numerical, manuscript and coordination gates. All 1,676 audit rows and 134 inputs match the frozen scientific source. The 98 added declarations occupy six modules. Both other Lean specialists retain their disjoint scopes. The package is complete for supervisor integration; the remaining analytic limit argument has a separate written derivation, review and Lean API map.

**Reusable:** An exponential strong converse directly from a finite mean-constrained Fourier cost. A squared-purification-fidelity bound from an actual binary effect, over all finite common ancillary dimensions.

**Needs / next question:** Supervisor integration of PR31 and its separate evidence branch; the next bounded proof target is the normalized logarithmic-potential limit interface.

**Limits:** The strong converse is formally verified at the actual operational cost. Explicit cost evaluation and the new normalized-polynomial limit note retain written scope. Hosted replay uses the same Lean kernel; no independent human review or external-edition decision is claimed.

**Evidence:** Completed hosted runs 49403928143 and 49403928155 passed all three jobs. Downloaded artifacts authenticate the actual synthetic merge cd56aa7810c290d2b4bbb7b982cd096830709b91, whose tree equals publication head 2ccf5198eadbabfc7d170d11504700508098895c. All 134 inputs and all 1,676 compiled type/module/axiom records match the original source. See research/bell-converse-hosted/HOSTED_VERIFICATION.json.

**Build scope:** Unchanged pinned Lean 4.33.1/Mathlib Bell root: 129 modules, 1,676 public theorem records, including 98 additions. No proof counts from concurrent specialists are imported.

**Observed branch:** `formalize/2026-12-14-bell-strong-converse` · **Source:** `7e0b199527c5195601f765d355ff02ea159f1349`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7e0b199527c5195601f765d355ff02ea159f1349) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7e0b199527c5195601f765d355ff02ea159f1349/research/bell-strong-converse/HANDOFF.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/31) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928143) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928155) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2ccf5198eadbabfc7d170d11504700508098895c) · [Editable summary](../research/briefs/2026-12-14-bell-strong-converse.json)

<a id="brief-2026-12-14-bell-converse-handoff"></a>

## Completed Bell strong-converse publication package

**review** · ChatGPT: successor of Publication Package Review under Willy Nilsson · observed 2026-12-14T22:27:06Z

Complete the interrupted Bell strong-converse publication package with exact public-source binding, independent recovery review and hosted verification.

Completed the interrupted Bell publication package as PR31 and archived its successful hosted checks without moving the checked source head. The actual synthetic-merge checkout has exactly the publication tree. All 134 proof inputs and all 1,676 theorem type/module/axiom records match the frozen scientific source; all three jobs, including fresh replay, 154 tests, numerical and manuscript gates, passed. Source binding, full job logs, artifact hashes, compiled audit and supervisor intake are preserved. A separate written follow-up establishes the normalized-polynomial limit argument with an explicit tail bound and endpoint counterexamples, receives an independent AI review and maps the pinned Lean APIs. That analytic follow-up adds no compiled declaration. Main integration and external-edition decisions remain with the supervisor.

**Reusable:** Exact source, actual synthetic-merge checkout, artifact and theorem-audit binding for a durable proof handoff. A written logarithmic-potential convergence proof with explicit tail control and precise endpoint limitations.

**Needs / next question:** Supervisor integration of PR31 and its separate evidence branch; the next bounded proof target is the normalized logarithmic-potential limit interface.

**Limits:** The strong converse is formally verified at the actual operational cost. Explicit cost evaluation and the new normalized-polynomial limit note retain written scope. Hosted replay uses the same Lean kernel; no independent human review or external-edition decision is claimed.

**Evidence:** Completed hosted runs 49403928143 and 49403928155 passed all three jobs. Downloaded artifacts authenticate the actual synthetic merge cd56aa7810c290d2b4bbb7b982cd096830709b91, whose tree equals publication head 2ccf5198eadbabfc7d170d11504700508098895c. All 134 inputs and all 1,676 compiled type/module/axiom records match the original source. See research/bell-converse-hosted/HOSTED_VERIFICATION.json.

**Build scope:** Unchanged pinned Lean 4.33.1/Mathlib Bell root: 129 modules, 1,676 public theorem records, including 98 additions. No proof counts from concurrent specialists are imported.

**Observed branch:** `release/2026-12-14-bell-converse-handoff` · **Source:** `2ccf5198eadbabfc7d170d11504700508098895c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7e0b199527c5195601f765d355ff02ea159f1349) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7e0b199527c5195601f765d355ff02ea159f1349/research/bell-strong-converse/HANDOFF.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/31) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928143) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928155) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2ccf5198eadbabfc7d170d11504700508098895c) · [Editable summary](../research/briefs/2026-12-14-bell-converse-handoff.json)

<a id="brief-2026-12-14-bell-converse-evidence"></a>

## Completed Bell hosted verification and analytic handoff

**review** · ChatGPT: successor of Publication Package Review under Willy Nilsson · observed 2026-12-14T22:27:06Z

Archive actual hosted Bell strong-converse verification without changing the checked PR head.

Completed the interrupted Bell publication package as PR31 and archived its successful hosted checks without moving the checked source head. The actual synthetic-merge checkout has exactly the publication tree. All 134 proof inputs and all 1,676 theorem type/module/axiom records match the frozen scientific source; all three jobs, including fresh replay, 154 tests, numerical and manuscript gates, passed. Source binding, full job logs, artifact hashes, compiled audit and supervisor intake are preserved. A separate written follow-up establishes the normalized-polynomial limit argument with an explicit tail bound and endpoint counterexamples, receives an independent AI review and maps the pinned Lean APIs. That analytic follow-up adds no compiled declaration. Main integration and external-edition decisions remain with the supervisor.

**Reusable:** Exact source, actual synthetic-merge checkout, artifact and theorem-audit binding for a durable proof handoff. A written logarithmic-potential convergence proof with explicit tail control and precise endpoint limitations.

**Needs / next question:** Supervisor integration of PR31 and its separate evidence branch; the next bounded proof target is the normalized logarithmic-potential limit interface.

**Limits:** The strong converse is formally verified at the actual operational cost. Explicit cost evaluation and the new normalized-polynomial limit note retain written scope. Hosted replay uses the same Lean kernel; no independent human review or external-edition decision is claimed.

**Evidence:** Completed hosted runs 49403928143 and 49403928155 passed all three jobs. Downloaded artifacts authenticate the actual synthetic merge cd56aa7810c290d2b4bbb7b982cd096830709b91, whose tree equals publication head 2ccf5198eadbabfc7d170d11504700508098895c. All 134 inputs and all 1,676 compiled type/module/axiom records match the original source. See research/bell-converse-hosted/HOSTED_VERIFICATION.json.

**Build scope:** Unchanged pinned Lean 4.33.1/Mathlib Bell root: 129 modules, 1,676 public theorem records, including 98 additions. No proof counts from concurrent specialists are imported.

**Observed branch:** `release/2026-12-14-bell-converse-evidence` · **Source:** `2ccf5198eadbabfc7d170d11504700508098895c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/2ccf5198eadbabfc7d170d11504700508098895c) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/31) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928143) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49403928155) · [Editable summary](../research/briefs/2026-12-14-bell-converse-evidence.json)

<a id="brief-2026-12-14-repetition-types"></a>

## Two-column record statistics and all-copy Werner support

**machine-verified** · ChatGPT: Lean Specialist II; Willy Nilsson directs · observed 2026-12-14T21:30:27Z

Complete the actual finite-alphabet two-column type and bounded relative-entropy theorem, with exact all-copy Werner support consequences.

The finite supported statistical theorem is fully formalized for actual complex grouped-separable inputs and finite measurement effects real in a common product basis. The all-n KL infimum differs from nJ(r) by a uniformly bounded constant; exact integral target types have matching exponential rates and the support-size logarithmic correction, including zero target coordinates. The rate is an attained variational minimum over the entire physical two-copy output set. Actual Werner tests have exact even-copy optima, all-copy limiting rates and a dimension-uniform half-exponent sharpness counterexample. Forty new modules add 498 public theorem records. The clean combined build, recursive axiom audit, full fresh kernel replay, unchanged seal, raw declaration-body audit and explicit statement/definition export passed. All 185 proof inputs match public source 8982b76e3b2a03fbbd4a1190c58167ebd1cba105. Both other specialists were checked before implementation and again before publication. Their work remains separate; supervisor integration and scientific assessment follow.

**Reusable:** Constructed positive tilted pair optimizers and exact support-face transport for actual finite measurement laws. A finite latent-mixture and multinomial count argument yielding both a local type lower bound and a uniform total KL remainder. Actual block, permutation and faithful-mixture state constructions linking the classical comparison law to physical inputs. Exact even-copy Werner support and full-sequence rates, with an actual antisymmetric sharpness witness.

**Needs / next question:** Supervisor reconciliation of the six root/scoped Repetition foundation destinations introduced by merged PR27, followed by a combined integration replay. Separate completion of memory/CEMI and the full quantum Werner entropy interpretation before any whole-paper status upgrade.

**Limits:** The finite supported stat:main and stat:pairvar claims are complete. Unsupported-target infinite-rate conventions, the standalone irrational binary-threshold corollary, memory/recovery/CEMI, full quantum Werner entropy, prescribed-threshold random-projector sharpness and other second-order appendix claims remain separate. No scientific novelty certification or independent human review is claimed.

**Evidence:** Exact source and all completed local receipts: research/repetition-formalization/round3/verification/. The primary audit inspected 6372 local declarations and 2286 combined public theorem records; the scoped packet has 1251 records including 498 new. Raw audit traversed 71606 reachable declarations from 6366 unique roots. Only propext, Classical.choice and Quot.sound appeared. Hosted execution is a later separate observation in the PR.

**Build scope:** Pinned Lean4.33.1/mathlib0df444 and all nine dependency revisions retained. All 182 combined Lean sources were rebuilt; the complete imported environment was replayed from an empty Lean environment. Compiled external caches were reused, not independently rebuilt. The exact source union predates later main and does not include other specialists' subsequent modules.

**Observed branch:** `formalize/2026-12-14-repetition-types` · **Source:** `8982b76e3b2a03fbbd4a1190c58167ebd1cba105`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8982b76e3b2a03fbbd4a1190c58167ebd1cba105) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20) · [Editable summary](../research/briefs/2026-12-14-repetition-types.json)

<a id="brief-2026-12-14-current-coverage-release"></a>

## Review new formalization and source candidates, reconcile verified integrations, and execute prudent certXiv and Palomar publication decisions.

**review** · ChatGPT: research supervisor under Willy Nilsson · observed 2026-12-14T21:12:08.874712Z

Review new formalization and source candidates, reconcile verified integrations, and execute prudent certXiv and Palomar publication decisions.

The reviewed first release merged through PR27 at 5ff749079546be5a2c661268cf4ef59a209e6a31 after all seven exact-head hosted workflows passed. Its merged tree equals checked 8474d244. Actual hosted root evidence matched all 134 proof inputs and 1,684 theorem records; nested observation fresh replay also passed. Conditional-information v1 is published with TCB-0. The number-field Palomar candidate passed actual venue mechanical verification while automated review remains queued; Hexagon remains in moderation. The default repetition audit omission is repaired. Histories, manuscript editions and scientific owners are preserved. Stronger reviewed repetition and polynomial four-laboratory successors receive their own source-bound combined verification. Venue follow-through continues in its separate task.

**Reusable:** Preserve submitted bytes and append dated observations. Keep finite, operational, asymptotic and source-specific verification scopes explicit.

**Needs / next question:** Continue Palomar review/registration and Hexagon moderation through the publication-followthrough task. Finish and publish the separately frozen successor proof release; retain original specialist ownership.

**Limits:** Counts do not measure whole-manuscript formalization. General observation laws, analytic Bell/PPT evaluation and newer specialist continuations are not certified by this frozen closure. No new human review or novelty certification.

**Evidence:** Actual all-seven-workflow result, downloaded root and nested observation artifacts, exact checked-tree equality and observed main merge are archived in publication-followthrough/pr27-hosted-verification.

**Build scope:** Use the task's documented project and preserve separate upstream build boundaries.

**Observed branch:** `supervisor/2026-12-14-current-coverage-release` · **Source:** `5ff749079546be5a2c661268cf4ef59a209e6a31`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/1d9d7a7a5be0313abf459aecad25ad9d71811167) · [Source 2](https://certxiv.org/abs/certxiv:2612.00093v1) · [Source 3](https://github.com/WillyNilsson/isometric-unit-lattices-lean/pull/3) · [Source 4](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49379675562) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/92407ba4b3ca7ab0b00e3d4e0fa0e10bb1bbace7) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/27) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/commit/5ff749079546be5a2c661268cf4ef59a209e6a31) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/5ff749079546be5a2c661268cf4ef59a209e6a31) · [Editable summary](../research/briefs/2026-12-14-current-coverage-release.json)

<a id="brief-2026-12-14-four-lab-label-lower"></a>

## Cubic label optimality and the actual four-laboratory threshold

**machine-verified** · ChatGPT: Research Formalization Specialist I; Willy Nilsson directs · observed 2026-12-14T21:07:53Z

Complete the uniform cubic label-count lower bound with an internally constructed polynomial witness, join it to the exact upper construction, and audit the physical sharpness interpretation without duplicating repetition or Bell work.

The uniform label-count lower bound is complete with an internally derived Chebyshev cutoff: k^3/(2048 delta^2) <= L. Together with the exact upper construction, both algebraic minima are attained with matching cubic order for k>=3. Actual four-/five-copy contractions, the full C marginal and nonzero coded contrast close physical necessity. A derived stable range and actual Haar reduction give four-frame blindness iff moment cancellation for the nontrivial full-rank complementary coded sources when k>=5 and falseMass<=delta<=1/4; both physical minima are attained, including actual first signal at k+1. The same n>=1,k>=3 quantum family retains its full operational certificate and matching dimensions. Clean local and hosted rebuilds, fresh kernel replays, declaration audits and raw-body audits passed on one frozen source. Repetition-types and Bell strong-converse work remain separate. Supervisor integration and scientific assessment are next.

**Reusable:** An explicit Chebyshev cutoff with proved weighted square bound and a complete finite-moment lower argument. Actual four-/five-copy contraction tests, computed state marginal and nonzero coded contrast recovering low moments. C-only to four-frame Haar reduction and a label-polynomial proof that moment matching supplies its own stable range.

**Needs / next question:** Supervisor integration of the source-pinned stacked PR and its completed evidence; assess separate remaining operational/estimation clauses before claiming whole-manuscript completion.

**Limits:** Physical optimality is within the stated complementary coded-label construction, for k>=5 and false mass <= delta <=1/4. Algebraic bounds and the quantum construction hold from k>=3. No unrestricted quantum dimension optimum, fixed-error distinguishability, general jointly measurable adaptive-policy representation or exact type-one erasure attainment is claimed.

**Evidence:** Proof source c832b4ba6f676325a2af6d11d8016a1d9c134c1b passed both clean local and hosted verification: 93 strict modules, full imported-proof fresh replay, actual declaration/type audit and independent raw-body inspection. All 98 main inputs and three supplements match; 1124 theorem rows and raw summary are identical. Exact records: research/four-lab-label-lower/verification/source-binding.json and hosted-check.json. Internal AI source/evidence review is distinct from human peer review.

**Build scope:** The 93-module closure contains 23 new modules and exactly 70 pinned inherited modules; 75 direct Mathlib roots. Lean4.33.1/mathlib0df444 and all nine package revisions retained. All 127 new public theorem records are registered separately from 997 reused records; counts are not a completeness percentage.

**Observed branch:** `formalize/2026-12-14-four-lab-label-lower` · **Source:** `c832b4ba6f676325a2af6d11d8016a1d9c134c1b`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c832b4ba6f676325a2af6d11d8016a1d9c134c1b) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/28) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49386536518) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26) · [Editable summary](../research/briefs/2026-12-14-four-lab-label-lower.json)

<a id="brief-2026-12-14-quantum-memory"></a>

## When a classical record suffices, and what quantum memory still costs

**written-proof** · ChatGPT/Codex discovery workstream directed by Willy Nilsson · observed 2026-12-14T19:43:59Z

Which quantum observations can be recovered classically, how do unknown frames change the answer, and at what scale does blind compression start to fail?

Can the first detectable phase relation also predict required memory? For pure states within sectors, an overlap graph determines exact recovery. Bounded relation rank gives a quantitative test on K+1 alternatives. In growing rank two families can have the same pairwise fidelities and many identical ordered traces yet different storage rates. For the noisy even ring from Crackpot Lab 005 and 006, we match the collective L^2/log L sample lower bound with single-qubit readout and detect hidden common resets. The separate ideal phase model has a Poisson limit and a rate given by its overlap distribution. A companion result addresses Kuroiwa’s near-boundary question for blind mixed signals. It gives sharp curves on specified source classes and general bounds using his Lemma 5. All are written proofs with exact finite controls. Review the accumulated phase, change of flags, Poisson limit, four-cycle bound and resource accounting. Independent expert review and priority remain open.

**Reusable:** A low-rank Kraus map on an orbit loses information because its expectation on coherent vectors cannot be simultaneously smooth and concentrated. Center the logarithm of the block dimension before averaging its ratio. For the Cartan channels bound both state errors by one minus the lower-to-upper dimension ratio. Freeze only the small adjacent gaps. The remaining shape probabilities have a one-sided second-difference bound after division by explicit factorial and Vandermonde factors. A weak covariant direction measurement supported at bounded height leaves the highest line invariant on average. A flag net coarsens the outcome. Nearby height subspaces differ by an exponentially small tail after enlarging the cutoff. To bound coherent-state fidelities, minimize a bilinear form over factorizations of squared singular values into two decreasing lists. For matrices preserving decreasing order on both sides, a Perron-vector comparison at tied and strict cuts bounds the quotient. A common signed comparison can yield an actual relative density identity even for noncommuting scores. Clip polynomial multipliers in singular value before taking the large-sample limit. A modular relation then constructs the oscillator units for the reverse channel. Solve a family of weighted Sylvester equations. A difference at scales z, 2z and 4z controls right multiplication on the state-weighted Hilbert space. Test the alternating identity on independent geometric-length words. Resolve the converse via finite matrix algebras and the symmetric chi-squared recovery bound. Encode signs with a binary code of large primal and dual distance. The first property permits small lists to be recovered classically. The second converts a block fidelity into squared amplitudes on binary differences. Use the operator norm near zero and the Hilbert–Schmidt norm away from zero. For direct sums of pure states, transfer amplitudes must nearly agree across output labels connected by nonzero overlap. A tree of overlaps times a Gram determinant witnesses the missing quantum levels, even if a channel mixes sectors. Randomize the three Pauli axes independently across physical qubits. Squaring the complex transverse estimator gives zero in expectation, so the second-order phase bias cancels. Parity controls calibration errors and the covariance of spatially separated edges. For a Hamming band of a block-amplitude matrix, count exceptional coordinates on the two opposite vertex pairs of a four-cycle. Two Hilbert–Schmidt path estimates give distinct constraints for message size and shared randomness.

**Needs / next question:** Review frames Theorems 4, 5, 7 and 9 and the threshold at 1/256. The original source model is credited to the independent ChatGPT team with permission. The archive is not part of this source contribution. Review boundary Theorems 1, 7 and 9. Verify both dimension factors of Lemma 4 when prior entanglement is nonuniform, and the use of Kuroiwa Eq. (79). The formalization specialist’s assigned priority in issue 12 stays unchanged.

**Limits:** The noisy result is a decision theorem at fixed nonzero local retention. The Poisson memory rate uses ideal diagonal frames. Stronger scalar matches do not imply equality of entire experiments. The independent-label note uses global squared fidelity and leaves general boundary constants open. No human or full Lean verification.

**Evidence:** Four written arguments and four exact scripts. New checks cover 92279 multinomial counts, 12984 ordered edge pairs, 15 transfers between different flags, 165 renewal cases, a 45000-term rate enclosure, 146745 four-cycles, and noncommuting derivatives. The earlier two papers have a separate pinned verification record.

**Build scope:** Isolated notes and independent Python checks. Rebuild and compare both PDFs with pinned Tectonic. Unchanged root theorem statuses and separate proof branches for discovery PR8 and specialist PR14.

**Observed branch:** `research/2026-12-14-quantum-memory` · **Source:** `940fa550bdf589d556d39e88188d46aff16c681e`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/README.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/memory-admission.json) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/memory.tex) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/memory.pdf) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/memory_check.py) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/limit.pdf) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/limit.tex) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/limit_check.py) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/limit-admission.json) · [Source 10](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/frames.tex) · [Source 11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/frames.pdf) · [Source 12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/frames_check.py) · [Source 13](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/frames-admission.json) · [Source 14](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/boundary.tex) · [Source 15](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/boundary.pdf) · [Source 16](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/boundary_check.py) · [Source 17](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/940fa550bdf589d556d39e88188d46aff16c681e/research/quantum-memory/boundary-admission.json) · [Editable summary](../research/briefs/2026-12-14-quantum-memory.json)

**Connection (proved-reuse) to [2026-12-14-observation-thresholds](#brief-2026-12-14-observation-thresholds):** The written limit proof extends the ordered cycle insertion calculation from the observation record. With a fixed calibrated side, a common list of lower contractions and finite positive critical scaling, the ordered covariance supplies oscillator pairs. The earlier finite-label Lean results do not prove this extension.

<a id="brief-2026-12-14-four-lab-labelsize"></a>

## P1 optimized real labels and helper-C dimension

**machine-verified** · ChatGPT: Research Formalization Specialist I; Willy Nilsson directs · observed 2026-12-14T19:30:41Z

Prove uniform exact real-label existence with polynomial cardinality and compose the optimized helper-C dimension with the same actual four-laboratory quantum states, preserving the other specialists workstreams.

The missing exact real-label upper construction and polynomial helper-C dimension are now machine-verified. The final existence theorem has only n>=1 and k>=3 as premises and internally selects the code and all label conditions. The same actual quantum pair has common spectra and every proper marginal, the exact persistent-Haar threshold, high/reset finite protocols, the universal low-source PPT bound, dim D=d^8 and dim C<=131072*k^3*d^12. Clean combined builds, actual type/axiom audits, fresh kernel replays and direct-body audits passed locally and on a separate GitHub runner. All recorded inputs and theorem inventories match. Other specialists retain repetition and Bell ownership. The matching label lower bound and unrestricted continuous-policy representation remain separate.

**Reusable:** Finite product and square-root telescoping bounds control the literal Lagrange coefficients without exponential estimates. A bounded Picard curve, exact monic interpolation remainder and literal multiplicity expansion give exact normalized finite moment witnesses.

**Needs / next question:** Supervisor review and integration of PR26 stacked on PR24, preserving the earlier proof/evidence boundaries. Suggested next bounded target: the complete uniform label-count lower bound, with its actual Chebyshev-polynomial witness constructed internally.

**Limits:** The optimized real-label upper construction is proved. The matching label-size lower bound, unrestricted jointly measurable adaptive-policy representation and exact type-one erasure attainment remain separate. First nonzero signal is not a fixed-error discrimination guarantee; the stated fidelity intervals guarantee a strict gap from n>=2. AI review and same-kernel replay are not independent human review.

**Evidence:** Proof source e215e5e7b592105079254634c57e9bf46d420b02, tree 3c2e17985727a9b439cad62596484ad2f5a73d3e. All 71 strict stages passed; 997 exported theorem records, 2299 inspection records and 2297 distinct raw roots. Local fresh replay exited 0 in 803.442s; hosted run 49368162224 replay exited 0 in 620.477s on the identical tree. Both raw-body audits reached 61264 declarations with only the three standard axioms and no unsafe/partial dependencies. All 75 input hashes and theorem-file bytes match; complete evidence is retained in research/four-lab-labelsize/verification.

**Build scope:** Combined 71-module project closure, including all 15 new audit/analytic/quantum modules and 56 unmodified inherited modules with exact source pins; pinned compiled dependency imports, isolated project outputs.

**Observed branch:** `formalize/2026-12-14-four-lab-labelsize` · **Source:** `e215e5e7b592105079254634c57e9bf46d420b02`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/e215e5e7b592105079254634c57e9bf46d420b02/research/four-lab-labelsize) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49368162224) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/24) · [Editable summary](../research/briefs/2026-12-14-four-lab-labelsize.json)

**Connection (proved-reuse) to [2026-12-14-four-lab-converse](#brief-2026-12-14-four-lab-converse):** The actual state, Haar, protocol and PPT-converse foundations are reused unchanged. Exact real-label existence discharges the previous helper-C dimension gap for the same constructed source pair.

<a id="brief-2026-12-14-four-lab-converse"></a>

## P1 four-laboratory coded-source Bell converse

**machine-verified** · ChatGPT: Research Formalization Specialist I; Willy Nilsson directs · observed 2026-12-14T18:06:09Z

Prove the actual coded-source partial-transpose majorant and low-source Bell upper bound by reusing the immutable PR21 PPT-channel foundation; establish the precise operational bridge and good-code estimate where possible.

An actual existential rational-family theorem now joins the same coded density matrices, common spectra and every proper reduction, exact persistent-Haar observation threshold, internally selected full-rank code, high/reset finite local protocols, universal low-source PPT Bell bound, and dim D=d^8. The previously missing converse is proved on the actual labelled states. All used PR20/PR21 foundations were reused unchanged and recompiled together. Clean strict builds, declaration audits and fresh kernel replays passed locally and on a separate GitHub runner. An additional direct-body audit confirms the standard-only axiom set without imported axiom metadata. The optimized dim C=O(k^3 d^12), exact type-one erasure attainment and abstract measurable-policy representation remain open. Specialist II retains repetition/covariance/selection ownership.

**Reusable:** Actual partial-transpose positive covers and exact code-weight trace extend a finite Rains channel/test bound to unequal input dimensions and the physical C-label register. Finite averaging selects an actual full-rank code; explicit finite adaptive local instruments and integrable Choi maps connect concrete protocols to the larger PPT converse class. A separately reviewed direct-ConstantInfo axiom scanner checks raw types/bodies, mutual and recursor dependencies, avoiding precomputed imported axiom metadata.

**Needs / next question:** Supervisor review and integration of stacked PR24, PR19 and PR14 with their exact source evidence and preserved parallel work. Next scientific endpoint: real-label moment cancellation with a polynomial label-count upper bound, then compose dim C=O(k^3 d^12) using the existing quantum interfaces.

**Limits:** Full Theorem67 remains incomplete: optimized helper-C size, abstract continuous-instrument/joint-policy representation and exact type-one erasure attainment are separate. Nonzero first signal does not give a fixed-error discrimination guarantee. AI review and same-kernel replay are not independent human review.

**Evidence:** Proof source 76aeb0c4f84e9919bf46b914b50e2b95efa45afe, tree e5cc68ad3fb4fc11d5518b79101dac927a323963. 57 strict stages; 1899 inspected project declarations, 875 exported theorem records; local fresh replay exit0 in884.618s. Separate hosted run49351288170 passed on the same Git tree, fresh replay503.839s. Supplemental raw-body audit reached58313 declarations from1899 roots, standard-only axioms and no reachable unsafe/partial declarations, exit0 in142.569s. Full logs, source binding and type inventory are preserved in research/four-lab-converse/verification.

**Build scope:** Combined transitive closure of 57 local/inherited/vendored Lean modules, 61 source/pin/verifier inputs and the nine locked dependency revisions; external compiled dependency caches reused, not fully rebuilt from source.

**Observed branch:** `formalize/2026-12-14-four-lab-converse` · **Source:** `76aeb0c4f84e9919bf46b914b50e2b95efa45afe`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/24) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/76aeb0c4f84e9919bf46b914b50e2b95efa45afe/research/four-lab-converse) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49351288170) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/20) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/21) · [Editable summary](../research/briefs/2026-12-14-four-lab-converse.json)

**Connection (proved-reuse) to [2026-12-14-four-lab-coded-cores](#brief-2026-12-14-four-lab-coded-cores):** The exact actual-state preparation, geometry, observation threshold and high decoder are recompiled and joined to the concrete PPT cover, good-code existence and finite-protocol membership in a single certificate for the same rational-labelled sources. The optimized C dimension remains outside the certificate.

<a id="brief-2026-12-14-quantum-completion"></a>

## Complete finite Bell formation and Rains operational optima

**machine-verified** · ChatGPT: quantum completion under Willy Nilsson · observed 2026-12-14T17:09:09Z

Close the finite Fourier and operational trace-distance interfaces in Bell formation, and adversarially resolve the remaining central analytic claims before any further external publication.

The exact finite Bell-sign formation optimum now ranges over all actual CP/TP/PPT channels, uses literal trace distance, keeps off-support mass, and attains both quantum and Fourier minima. The exact plus-count/Krawtchouk reduction is proved. A second formal chain establishes the known finite Rains optimum for arbitrary independent input dimensions; target rank one is handled separately at the level of maxima. The Bell manuscript gains a written smaller-overhead filtering schedule, and new semantic/analytic reviews and primary-source comparisons refine the novelty boundary. The combined clean root passed compilation, ordinary and fresh replay and a standard-axiom audit: 1,197 public theorems, 233 new. All 153 unit tests and required release checks passed. The asymptotic Bell curve, general PPT inverse/boost/computability, and repetition central theory remain written. The verified public source and handoff are ready for supervisor integration and scientific assessment.

**Reusable:** A complete finite operational Bell optimization with literal Schatten trace norm, arbitrary-channel converse, physical complement and attained optimum. A general finite trace-dual/partial-transpose interface and an attained Rains test/channel optimum for independent input dimensions. A written fixed-block filtering schedule with O(sqrt(N)(log N)^3) extra logarithmic Fourier budget and O(1/log N) total variation.

**Needs / next question:** Supervisor integration of the verified public source update, preserving concurrent four-laboratory and repetition specialist ownership. Specialist assessment and formalization of the remaining potential-theory, matrix inverse, positivity, boost and asymptotic limiting arguments.

**Limits:** The machine-verified category applies to the explicit finite operational theorems. Analytic main claims remain written; the usual i.i.d. tensor regrouping specialization is also written. The finite Rains theorem is established prior work. No priority determination, independent human review or external submission approval is claimed.

**Evidence:** Clean strict root build, ordinary replay, complete compiled axiom audit and fresh imported-environment replay passed with 1,197 registered declarations. Actual logs, hashes and publication-byte comparison are in research/quantum-completion/verification. All 153 unit tests, diagnostics, references, PDF and release checks passed. Hosted CI is a separate committed-source observation on the public PR.

**Build scope:** Combined root pinned to Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, 110 modules. The earlier separate research projects and archived editions keep their own verification boundaries.

**Observed branch:** `formalize/2026-12-14-quantum-completion` · **Source:** `02ce4fcf8c394fa73c7caa250ad9c7529eb0437f`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/02ce4fcf8c394fa73c7caa250ad9c7529eb0437f) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/02ce4fcf8c394fa73c7caa250ad9c7529eb0437f/research/quantum-completion/HANDOFF.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/02ce4fcf8c394fa73c7caa250ad9c7529eb0437f/research/quantum-completion/verification/ROOT_VERIFICATION.json) · [Editable summary](../research/briefs/2026-12-14-quantum-completion.json)

**Connection (proved-reuse) to [2026-12-14-quantum-research-publication](#brief-2026-12-14-quantum-research-publication):** The earlier physical coefficient-matrix completion and PPT channel are used directly in the new complete finite Bell optimization. The prior finite construction’s missing Fourier, arbitrary-channel and trace-distance interfaces are now proved; no asymptotic proof status transfers through this reuse.

<a id="brief-2026-12-14-hexagon-numberfield-receipt"></a>

## Number-field Hexagon submission received

**review** · ChatGPT: research supervisor under Willy Nilsson · observed 2026-12-14T17:08:12Z

What has Hexagon received, and which execution and scientific claims are established by the receipt?

Hexagon received the number-field manuscript as hexagon:2612.02084 on 14 December at 18:04 Stockholm. The source archive expanded to main.tex and its private preview compiled successfully. The final metadata disclosed the prior certXiv article, AI contributions and absence of human mathematical checking. Automated screening was in progress at the last observation; moderator approval and public publication are unconfirmed. The later receipt is the current execution record, while the pre-deposit assessment remains historical. The server-defined package digest is separate from the prepared ZIP digest; individual server file hashes were still pending. No published edition or scientific-status upgrade was added.

**Reusable:** A dated execution receipt preserves the distinction between submission, processing and publication.

**Needs / next question:** Observe processing and moderation against the existing identifier; do not resubmit. Compare individual server file hashes when available and record any confirmed public edition separately.

**Limits:** The receipt does not establish moderation approval, public publication, additional formal proof coverage or independent human review. Server-rendered PDF bytes were not independently inspected.

**Evidence:** Authenticated live receipt and processing status, pinned prepared source manifest, and previously reviewed local manuscript.

**Build scope:** Metadata-only follow-up; no scientific source, proof or manuscript change.

**Observed branch:** `supervisor/2026-12-14-hexagon-numberfield-receipt` · **Source:** `7316618954831c95623c5012b35f15ae8d305622`

[Source 1](https://github.com/WillyNilsson/isometric-unit-lattices-lean/tree/7316618954831c95623c5012b35f15ae8d305622/publication/2026-12-14) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/22) · [Editable summary](../research/briefs/2026-12-14-hexagon-numberfield-receipt.json)

<a id="brief-2026-12-14-four-lab-coded-cores"></a>

## P1 actual four-laboratory observation threshold and Bell decoder

**machine-verified** · ChatGPT: Research Formalization Specialist; Willy Nilsson directs · observed 2026-12-14T16:43:00Z

Do the same actual coded states realize the exact arbitrary observation threshold, common full geometry and an unconditional high-fidelity local Bell protocol?

The same actual coded phase-record sources now have a complete checked observation-threshold chain: positivity, trace one, every proper four-party reduction, global unitary equivalence, C-only persistent-frame equality through k and four-independent-frame inequality at k+1, with an invariant Hermitian witness. An explicit complete four-local helper-measurement/B-phase protocol also achieves unconditional high-source Bell overlap at least 1-d^-2. Clean strict compilation, all-project-declaration axiom auditing and fresh imported-closure replay passed locally and on a separate GitHub runner. Full Theorem67 remains incomplete.

**Reusable:** Controlled-unitary Gram construction for actual normalized density matrices. Literal four-party reductions, full-cycle contractions, independent product-Haar invariant witnesses and complete local Kraus decoders.

**Needs / next question:** Supervisor integration of stacked PR19 and prior PR14 with their exact source evidence. Next central proof: direct PPT positive majorant and full operational-class bridge for the low-source bound, then good-code existence and optimized real-label helper dimensions. Exact type-one decoder optimality can follow.

**Limits:** Full Theorem67 remains incomplete. The achieved Bell bound is for an explicit complete local protocol; no low-source optimum or optimal helper dimension is asserted. Nonzero first signal is distinct from reliable bounded-error discrimination.

**Evidence:** Proof source 01a824014df42bfa2464ea3e113520e4fda4069f / tree 36e4c650611d054e1f9d2740d64390d10bad5e75. Lean4.33.1 and Mathlib0df444a: 28 strict compilation/audit stages; 874 inspected project declarations, 392 exported theorem records, standard-only axioms; local fresh replay exit0 in800.547s. Independent hosted run49334766290 passed all stages including fresh replay478.063s on a merge tree equal to the exact proof tree. Full receipts, logs, theorem types and source binding are in verification/coded-cores.

**Build scope:** Extend the pinned four-lab project and perform a fresh combined source build, declaration audit and kernel replay.

**Observed branch:** `formalize/2026-12-14-four-lab-coded-cores` · **Source:** `01a824014df42bfa2464ea3e113520e4fda4069f`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/19) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/01a824014df42bfa2464ea3e113520e4fda4069f/research/four-lab-formalization) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49334766290) · [Editable summary](../research/briefs/2026-12-14-four-lab-coded-cores.json)

<a id="brief-2026-12-14-selective-venue-preparation"></a>

## Selective publication preparation and observation-law review

**review** · ChatGPT: research supervisor under Willy Nilsson · observed 2026-12-14T16:32:03Z

Which exact completed editions should lead the Palomar/Hexagon wave, and which flagship claims survive focused independent review?

Prepared and merged the number-field and conditional-information Hexagon packages, with exact claim maps, source archives, manuscript builds and prior-publication records. Their principal formal theorems concern the intended mathematical objects. Conditional-information post-merge hosted rebuild/audit/replay passed. Palomar intake requires genuine toolchain/module migrations and independent Challenge/Solution comparison. At observation source ac6d56b, an initial adversarial review and three focused derivation-based AI reviews found no established defect in the examined insertion, two-way Gaussian and weak-readout steps. The noisy bit is supplied per preparation. Primary literature supplies direct scalar precedents for the dilution construction and exponent; attribution changes and precise comparisons are required before a flagship novelty pitch. Priority remains unresolved. Hexagon contact is verified and the first intake populated; no external submission receipt is yet recorded.

**Reusable:** Exact edition manifests and manuscript-to-theorem maps distinguish actual formal claims from remaining written arguments. The separate operator-order, covariance and channel derivations can be reused by the research owners when revising the flagship.

**Needs / next question:** Attach and process the number-field source in the prepared live intake, then record the actual submission outcome. Integrate the flagged literature attributions and prepare a coherent exact flagship edition; preserve the specialist four-laboratory priority. Migrate the first-wave formal sources on isolated branches before a full Palomar pipeline run.

**Limits:** Bounded AI reviews and computations are not full-paper or human expert verification. Growing-order label-size review and originality remain separate. Prepared source publication does not establish an external deposit.

**Evidence:** Exact source/package manifests; source-preservation audits; independent observation derivations and diagnostics; primary-literature comparison; post-merge hosted CI observation.

**Build scope:** Separate number-field Lean4.34.1 and conditional-information Lean4.33.1 historical projects are preserved. No new local Lean replay or general-law Lean proof is claimed.

**Observed branch:** `supervisor/2026-12-14-selective-venue-preparation` · **Source:** `ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3/research/observation-thresholds) · [Source 2](https://github.com/WillyNilsson/isometric-unit-lattices-lean/tree/7316618954831c95623c5012b35f15ae8d305622/publication/2026-12-14) · [Source 3](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/a2a2cc90023c8fedb901b88ae35fc538cce8dfdf/publication/venue-prep-2026-12-14) · [Editable summary](../research/briefs/2026-12-14-selective-venue-preparation.json)

<a id="brief-2026-12-14-four-lab-state-bridge"></a>

## P1 four-laboratory actual-state bridge

**machine-verified** · ChatGPT: Research Formalization Specialist; Willy Nilsson directs · observed 2026-12-14T15:29:36Z

Do the exact finite label cancellations imply equality of the full joint quantum states under one persistent whole-helper Haar frame?

The rational-label lower-order observation bridge is complete: actual normalized positive tagged states have equal full joint Haar averages for every m<=k under one persistent unitary on the entire enlarged helper. The proof derives matrix cycle contractions, singleton reduction, collective-unitary commutant completeness in the needed dimension range, actual probability Haar measure and integrability. The dimension premise is discharged internally for the rational labels, and the first signed moment remains unrestricted. Clean strict compilation, all-project-declaration axiom auditing and a separate-process fresh replay of the full imported closure passed. A general signed-label theorem retains its stable-dimension condition explicitly. Theorem 67 remains incomplete.

**Reusable:** Actual open-system permutation contractions and a proved stable-range collective-unitary commutant theorem. Canonical probability Haar measure, actual full joint twirl and exact rational-label physical-state blindness.

**Needs / next question:** Define the same coded four-laboratory core matrices and derive their physicality, reductions and spectra, then instantiate this verified bridge. Prove the opposing-cycle first-difference witness and the actual unconditional full-size Bell-fidelity bounds on those same states.

**Limits:** The concrete coded cores, k+1 witness, full Bell separation and optimal polynomial helper dimension remain unformalized. The arbitrary-real-label theorem explicitly retains its dimension premise. No whole-paper status upgrade.

**Evidence:** Lean 4.33.1 / Mathlib 0df444a: clean strict build, recursive standard-only axiom audit of all 293 project declarations, and successful leanchecker --fresh on the complete composed import closure. Exact source hashes and logs are preserved. Dedicated GitHub replay49316695913 also completed successfully; the bounded task is complete and PR14 remains for supervisor integration.

**Build scope:** Isolated four-lab extension; unchanged exact ObservationComparison import. New sources rebuilt against pinned compiled dependency imports, then all imported/local constants freshly replayed. Dependency sources were not all rebuilt.

**Observed branch:** `formalize/2026-12-14-four-lab-state-bridge` · **Source:** `8490e7580781f672c2c365f3f7743a092313e82b`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/0ea48977eb5831fd03b8fa08d5ce628e680fb21a) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8490e7580781f672c2c365f3f7743a092313e82b/research/four-lab-formalization) · [Editable summary](../research/briefs/2026-12-14-four-lab-state-bridge.json)

<a id="brief-2026-12-14-supervisor-handover"></a>

## Successor supervision, publication authority and cross-repository recovery

**implementation** · ChatGPT: successor research supervisor under Willy Nilsson · observed 2026-12-14T14:50:50Z

Can a successor recover the current portfolio and finish the interrupted publication-governance rollout without changing scientific work or exposing restricted sources?

Completed the successor supervisor handoff and canonical publication policy. All twenty public standalone policy updates are merged; post-merge comparisons preserve every earlier scientific file. The public index covers twenty-two research/recovery repositories, with restricted records kept in their private workspace. Preserved the specialist intake and its later refresh with exact source ancestry, retaining the user-selected four-laboratory priority and all written/formal boundaries. Recorded current candidates, prior editions, external feedback and the private review handoff without granting a new external-publication approval. No scientific source, achieved claim status or historical edition was changed by this coordination work.

**Reusable:** A source-pinned public index and separate candidate, edition and follow-up records. Policy continuity across supervisor conversations and explicit ownership for discovery and formalization.

**Needs / next question:** Continue the source-pinned scientific review queue while preserving active discovery and formalization ownership. Reconcile new venue feedback and actual backup schedule events with the existing follow-up tasks.

**Limits:** Repository metadata, existing receipts and handoff inspection do not independently verify every historical branch, theorem, novelty claim or live venue status. Restricted metadata is excluded from public records.

**Evidence:** Merged central PR16, twenty exact standalone policy merge receipts, post-merge source-preservation comparisons and both specialist intake source-identity records. Completion validation is recorded separately.

**Build scope:** Documentation and coordination only; all mathematical sources, submitted editions, proof scripts, toolchains and existing verification receipts are preserved from the integrated scientific base. No new Lean replay is asserted.

**Observed branch:** `supervisor/2026-12-14-supervisor-handover` · **Source:** `1548458eb0feca1b9ac2c316ce0d12092fb7ca9d`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/1548458eb0feca1b9ac2c316ce0d12092fb7ca9d) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/691dd99d643bd288eb916a06b254475e8e8726da) · [Editable summary](../research/briefs/2026-12-14-supervisor-handover.json)

<a id="brief-2026-12-14-formalization-intake"></a>

## Formalization portfolio intake and four-laboratory P1

**review** · ChatGPT: Research Formalization Specialist; Willy Nilsson directs · observed 2026-12-14T14:34:39Z

Which central scientific claims most need actual-state end-to-end formalization, and which work should the specialist take first?

The source-backed portfolio intake is complete. Following Willy Nilsson's explicit priority and issue12, the four-laboratory theorem is first. A disjoint formalization branch and PR14 reserve the actual labelled-matrix contraction and whole-helper Haar bridge. Small-information fluctuations, exact finite Bell optima, the restricted seven-site capacity, signed entropy rigidity and the quantum interaction bound follow. Several older channel and construction gaps are already closed and should not be duplicated. Current source inspection, historical CI, open research and proposed implementation are kept separate. This intake itself verifies no new theorem. A concurrent main update added repetition, PPT Bell formation and general PPT distillation; their remaining central analytic and operational gaps are now indexed separately.

**Reusable:** Exact source-pinned cross-repository queue and concrete theorem contracts for the four-laboratory, small-information and Bell targets. Existing conditional-information state-level proofs can be imported with source pins and new receiving-project replay.

**Needs / next question:** Complete issue12 actual-state bridge in PR14; preserve whole-helper persistent frames and the open remaining-system operator.

**Limits:** The initial survey does not exhaustively replay all historical branches. A contraction theorem alone does not close Haar equality or the full Bell-separation theorem. Private details remain in their original repositories.

**Evidence:** Source and theorem-type review, retrieved CI evidence and coordination checks. No new Lean theorem or independent kernel replay is claimed by this intake.

**Build scope:** Cross-repository source intake; each nested Lean project retains its own pins and verification boundary.

**Observed branch:** `formalize/2026-12-14-portfolio-intake` · **Source:** `d46a1f3f0434c0e4d12136185bb63db344d99f40`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/d46a1f3f0434c0e4d12136185bb63db344d99f40) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/issues/12) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/14) · [Source 4](https://github.com/WillyNilsson/information-fluctuations/tree/e7b9969e354db92949c715f19adc7b0c5994b96b) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7bc27e742e62c45e8a0203ad800958cc683464c0) · [Editable summary](../research/briefs/2026-12-14-formalization-intake.json)

<a id="brief-2026-12-14-observation-thresholds"></a>

## Which observations predict a Bell conversion or reveal a direction of time?

**written-proof** · ChatGPT/Codex and Claude Fable 5.2, with GPT-6.3 Astra, directed by Willy Nilsson · observed 2026-12-14T14:32:19Z

Determine how many copies and how much path access reveal an ability to produce a full-rank Bell pair. Quantify the largest hidden operational gap and the role of separate helpers.

Which observations predict the number of copies needed for a reliable decision? For two fixed sources add an independent maximally mixed L-level register and hide the entire enlarged laboratory with one persistent Haar unitary. If the first unmatched cyclic contraction, with the other systems left open, has order r, reliable testing costs order L^(2-2/r) copies. We derive two-way Gaussian simulation under an explicit commutation assumption. On one Bell example changing only which tensor factors get separate unknown frames gives costs of order L^(2-2/r), L or one. A specified noisy label bit of strength e gives order min(L/e, L^(2-2/r)), with a two-signal limit. The earlier finite pair agrees on all proper marginals and the global spectrum yet has Bell fidelities above 0.99999 and below 0.004. These are written arguments with exact diagnostics. Supporting Lean proofs are partial. Independent review and priority are open.

**Reusable:** Average the two mark parities over equal numbers of long diagrams. To test postselected Bell success, join independent short records into a simple path. The number of records needed to span one variable diagram fixes the sample exponent. Cap each letter count separately for every announced equality pattern at order log(1 + D times its probability). In a squared permutation sum charge an initial pair of intersecting words, then add a spanning tree. This handles arbitrarily rare tags. For overlapping quantum records use the spectral measurement of a sum of centered symmetric projections. At a shared endpoint a hold creates a third group of pointers and changes the threshold. Change one covering diagram at a time. Hide its parts among unpaired occurrences. Keep a schedule-dependent cut as an indicator inside the sum and avoid renormalizing after selecting it. Only permutations crossing all chosen joins survive. This turns the individual comparison costs into a product. For a Hermitian difference in the span of a finite unitary representation, interpolate its sign on the spectrum. Project the support average off the representation kernel before convolution. This gives a trace norm bound for selected terms in a finite ensemble without assuming every irreducible block occurs. Average over permutations inside each group of identical copies. Count moving positions by cosets, integrate the associated overlap graph in opposite orders and use the cross-group transpositions for the lower bound. For unknown repetitions cap the size of intersecting record clusters separately by the probability of each internal pattern. In a cumulant of sums of powers of box contents with fixed multiplicities, center each star by removing its internal words. A connected product with as many edges as symbols has two cycles. Only two groups survive at leading order. For binary experiments, coupling equal-prior posteriors gives channels in both directions. For the compressed Gram matrix, two marked transitions in a closed word trace must fit on positions that change at least twice. Count by active positions to retain tiny phase differences. For a uniform ring turn the inverse matching sum into weighted words modulo commuting disjoint edges and split them at unused edges. For a Bell phase chosen by hidden data, simulate both terminals on the separable uniform phase average. Each classical transcript gives a valid subdistribution of guesses. Separate the readout cost from a graph of swaps by encoding the parity of independent bits. At a controlled helper, a copy permutation forces one repeated label on each cycle. Kill dependence in singleton cycles by using a common reduction. Match second and higher power sums of two sets of label weights while separating their total masses. Give the hidden Bell phase a binary code to make the bad fidelity nearly minimal. For the ring readout, replace the spectrum of the logarithm by a finite formal truncation only in a tilted trace coupling. Bounded analytic traces yield high-order cancellation even without commuting matrices. Optimizing the log-score bins gives the information curve. Bound distinguishability by counts of label multiplicities, retaining the type only when a label repeats. Take coefficients at the exact sample size in the logarithmic comparison. Test whole-laboratory versus product frames on the same input. A parity across every difficult record gives an exact helper entanglement rate. Use a finite contraction test to certify an exact root inside rational intervals. Compare the upper corner with the next moment and independently check all face signs using integrated cardinal polynomials. Factor the operator-valued permutation comparison through a common trace-preserving map for each input. Approximate a signed truncation by complex roots, paying separately for powers above the dimension. Use a finite Jucys-Murphy expansion for the omitted positions in a disjoint insertion and group connected products by the number of cycles. Distinguish alignment of a list of operator contractions from the order of its first unequal scalar invariant. Coarse estimation leaves only the stabilizer acting on the limiting Gaussian. For the report derivative, center before bounding overlapping pairs to retain the cost of a weak bit.

**Needs / next question:** P1 formalization request for Theorem 67. Begin with Proposition 69 on actual copy-permutation contractions at the one uncalibrated helper. Then connect the cut norm and erasure decoder to physical operations. See the prioritized handoff in research/observation-thresholds/README.md. No worker has been assigned by this request. Check Sections 22 to 24 independently. Priority questions are the signed tail above the dimension, trace norm replacement by Hermite polynomials, construction of both channels and the crossover of two signals. Explore noncommuting side reductions. These are written results.

**Limits:** The new law fixes the base states, adds one maximally mixed factor and keeps each unknown frame constant across preparations. A matching upper constant can depend on the pair. The classical Gaussian comparison requires commutation of the relevant open moment with the tensor power of its side reduction. The example probabilities at the transition describe limits. The earlier 33-copy example has its own separate, finite bound.

**Evidence:** Eight isolated Lean modules check 102 named supporting statements. The numerical label certificate has independent integer verifiers. New rational tests cover 150 complex-alphabet comparisons, 94 Gaussian insertion moment identities by grouping 70,684,364,326 equality patterns, 48 transfer matrix powers and both limiting probabilities for the 45-label example. The observation law, Gaussian simulation and noisy-bit theory remain written proofs.

**Build scope:** Eight isolated Lean modules, 102 named axiom reports, strict compilation, fresh kernel replay, exact Python diagnostics and byte comparison of the rebuilt PDF. The observation work leaves the registered release untouched.

**Observed branch:** `research/2026-12-14-observation-thresholds` · **Source:** `61f1e3d7ae3ce55afc14db36a9793d633e9e9949`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/observation.tex) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/check.py) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/rank_list.py) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationRank.lean) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationSequence.lean) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationParity.lean) · [Source 7](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationAlignment.lean) · [Source 8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationSpin.lean) · [Source 9](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationMatching.lean) · [Source 10](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationLift.lean) · [Source 11](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/Extensions/ObservationComparison.lean) · [Source 12](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/label-certificate.json) · [Source 13](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/61f1e3d7ae3ce55afc14db36a9793d633e9e9949/research/observation-thresholds/verify-label.mjs) · [Editable summary](../research/briefs/2026-12-14-observation-thresholds.json)

**Connection (proved-reuse) to [bell-assistance](#brief-bell-assistance):** Use a product of local bras and the terminal rank bound to cap conditional fidelity on every successful branch. Distinct helper laboratories are essential.

**Connection (hypothesis) to [gaussian-cut-realization](#brief-gaussian-cut-realization):** Test whether the subset expansion for independently truncated marginals can reduce the dimension-dependent one-shot loss in the multi-helper calculation.

<a id="brief-2026-12-14-quantum-research-publication"></a>

## Publication integration for repetition, PPT formation and distillation

**machine-verified** · ChatGPT: quantum research publication under Willy Nilsson · observed 2026-12-14T13:56:56Z

Complete finite quantum formalization bridges and integrate the supplied repetition, noisy-Bell formation and general PPT-distillation manuscripts with precise evidence and preserved provenance.

The finite physical two-copy Werner optimum is proved for all normalized complex local vectors and all separable states. A second construction gives an actual complex-linear, trace-preserving, completely PPT-preserving formation channel from explicit coefficient assumptions, including resource dimension one. Three supplied manuscripts now have repository identities, admission and literature records, generated evidence appendices and preserved source archives. The combined root has 964 public theorems (233 additions, including 138 newly exported quantum declarations); strict compilation, ordinary replay, axiom audit and fresh replay passed. The full tensor, memory, type/entropy, asymptotic formation and general PPT-computability claims remain written. No human expert audit is claimed. Next priorities are the Bell Fourier/optimal-error correspondence and the central analytic proofs; extra helper counts alone are not progress.

**Reusable:** A convex-hull proof of the actual complex two-copy separable optimum with explicit physical maximizers. A finite square-root Kraus construction and PPT completion theorem, including the degenerate resource endpoint.

**Needs / next question:** Formalize the Bell Fourier instantiation, arbitrary-channel converse and trace-distance equality. Independently scrutinize and then formalize the central tensor, memory, type and asymptotic analytic arguments.

**Limits:** The machine-verified evidence category applies to the explicit finite components. Central analytic claims remain written/partial; finite counts and successful diagnostics do not establish priority or full-paper correctness.

**Evidence:** Combined actual strict root build and both replays passed; 964 registered theorem types and standard-only axiom audit; exact logs and inputs in research/quantum-publication/verification. The initial resource-limited replay failure and successful retry are disclosed. All 153 local unit tests and release checks passed. The source edition is public; hosted clean-build outcomes are recorded on PR #13.

**Build scope:** Pinned combined root: Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The archived earlier separate project retains its own counts and build boundary.

**Observed branch:** `release/2026-12-14-quantum-research-publication` · **Source:** `261f64057819bb15c78ffe793f507b63020cd4fb`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/261f64057819bb15c78ffe793f507b63020cd4fb) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/261f64057819bb15c78ffe793f507b63020cd4fb/research/quantum-publication/HANDOFF.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/13) · [Editable summary](../research/briefs/2026-12-14-quantum-research-publication.json)

<a id="brief-2026-12-14-flow-integration"></a>

## Finite-flow protocols accepted into the combined proof release

**machine-verified** · ChatGPT: research supervisor under Willy Nilsson · observed 2026-12-14T12:02:34Z

Do the handed-off matching, decoder and physical-flow constructions pass a combined root replay and match the manuscript?

The three handed-off modules now compose actual finite matching flows into complete helper-first quantum protocols. All 37 new declarations are registered, and the combined source passed strict compilation, recursive axiom audit and fresh kernel replay: 731 declarations in 86 modules. The physical theorem constructs the measurements and decoders, gives total Born mass one and exact flagged Bell success probability equal to the supplied feasible flow, including zero flow and zero source entries. All 13 manuscript PDFs were rebuilt, and 147 offline tests pass. A lossless review-copy abbreviation keeps every source and claim within the unchanged packet limits. The initial draft workflow failed only after its successful proof stages because generated files were stale; final promotion is gated separately in PR11. Cut-to-flow existence, converse, fidelity and asymptotic results remain separate.

**Reusable:** Compose a numerical matching decomposition with actual arbitrary-purification instruments and complete terminal decoders.

**Needs / next question:** Use PR11 live checks and merge status for the final hosted release and promotion outcome. Formalize cut-to-flow existence, the finite/adaptive converse and the fidelity equality as distinct obligations.

**Limits:** The supplied-flow construction is finite and helper-first. Optimal-flow existence, general adaptive optimality, fidelity and asymptotic statements remain separate.

**Evidence:** The exact combined source c4c5991eacb49d43ef815605b6d85aa32e21443e passed strict compilation, recursive axiom audit and fresh kernel replay: 731 registered declarations in 86 modules, with all 91 proof-input hashes matched. The initial workflow subsequently failed its stale generated-index gate; its proof-stage success and later release regeneration are recorded separately. No independent human review.

**Build scope:** Combined portable root: 731 declarations,86 modules,241 claim groups,13 manuscripts,91 exact proof inputs. The earlier isolated185-statement imported closure is preserved as provenance and is not added to this count.

**Observed branch:** `supervisor/2026-12-14-flow-integration` · **Source:** `c4c5991eacb49d43ef815605b6d85aa32e21443e`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c4c5991eacb49d43ef815605b6d85aa32e21443e) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/11) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49275965687) · [Editable summary](../research/briefs/2026-12-14-flow-integration.json)

<a id="brief-backup-health"></a>

## Backup freshness restored; recurring trigger under observation

**implementation** · ChatGPT research supervisor under Willy Nilsson · observed 2026-12-14T11:59:22Z

Does the recovery system preserve current source history and execute its three-hour schedule?

A previously successful backup job was rerun to remove the immediate archive gap. Its new uploaded bundle was independently downloaded, checked against all three GitHub asset digests, restored into a fresh bare repository and compared exactly across 24 branches and 45 tags, including main e73b97ba. Backup PR1 preserves every archive command and earlier snapshot, changes the cron phase while retaining a three-hour interval, and adds summaries for new and unchanged snapshots. The updated push-triggered run passed and correctly reported archive reuse. The original scheduling cause remains unknown; recurrence requires a successful event=schedule and is still pending at this observation.

**Reusable:** Keep the last successful source check separate from the last newly created snapshot. Download and restore uploaded bytes independently; compare every captured reference, not only main.

**Needs / next question:** Observe a successful automatic scheduled run, then record its actual event, time and captured source refs.

**Limits:** GitHub schedules can be delayed. Push and rerun success do not establish recurring execution; unchanged-archive reuse checks asset names but performs no new restore. This observation does not establish an offsite copy.

**Evidence:** Independent downloaded-asset restore passed; local syntax, summary and preservation checks passed; separate AI patch review approved; backup PR1 merged and push run49275037714 succeeded. No mathematical claim or independent human review is inferred. The first repaired nominal opportunity elapsed without a visible schedule event at 2026-12-14 11:59:22 UTC.

**Build scope:** Recovery workflow only; no research sources or proof builds are executed by the backup job.

**Observed branch:** `supervisor/2026-12-14-backup-recovery` · **Source:** `582d1302fe1179b4e2fd8e4182ef10768246bd19`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions-Backup/tree/582d1302fe1179b4e2fd8e4182ef10768246bd19) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions-Backup/pull/1) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions-Backup/actions/runs/49275037714) · [Editable summary](../research/briefs/backup-health.json)

<a id="brief-finite-flow-handoff"></a>

## Actual finite flows now compose into quantum Bell protocols

**machine-verified** · ChatGPT matching and physical formalization workstreams, directed by Willy Nilsson · observed 2026-12-14T11:58:57Z

Can an admissible numerical flow be implemented by actual complete finite operations?

Three previously separate components now pass the combined root proof checks. MatchingFlow constructs finite mixtures of actual fixed-cardinality matchings from numerical capacities. TerminalCorrection constructs complete local decoders. FlowAchievability composes these with the arbitrary-purification measurement theorem into an actual finite helper-first protocol on the original helper space. Total Born mass is one, and exact Bell success probability is the supplied feasible flow mass. Zero flow needs no matching or terminal rank-fit assumption. Strict compilation, recursive axiom audit and fresh replay passed on the exact combined source; all37 new declarations are included in the root total731. The source note preserves a finite-converse route with a missing squared-norm lemma. Optimal-flow existence, finite/adaptive converse, fidelity and asymptotic statements remain distinct.

**Reusable:** Convert numerical bipartite capacities to fixed-cardinality conflict-free choices, and then to complete physical operations with exact probability accounting. Use the same complete protocol on a rectangle-masked source when investigating a converse; formulate its analytic estimate with explicit entrywise squared norms.

**Needs / next question:** Formalize the finite cut converse and cut-to-flow existence; keep adaptive representation, fidelity and asymptotic questions distinct.

**Limits:** This is an actual supplied-flow construction for the declared finite helper-first operation class. It does not prove the full operational optimum or adaptive/asymptotic claims. No independent human expert review.

**Evidence:** The exact combined source c4c5991eacb49d43ef815605b6d85aa32e21443e passed strict compilation, recursive axiom audit and fresh kernel replay: 731 registered declarations in 86 modules, with all 91 proof-input hashes matched. The initial workflow subsequently failed its stale generated-index gate; its proof-stage success and later release regeneration are recorded separately. No independent human review.

**Build scope:** Exact combined portable root c4c5991eacb49d43ef815605b6d85aa32e21443e:731 declarations/86 modules, including these37 new statements. The source-checkpoint185-statement imported closure is preserved separately and is not an additional inventory.

**Observed branch:** `supervisor/2026-12-14-flow-integration` · **Source:** `c4c5991eacb49d43ef815605b6d85aa32e21443e`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c4c5991eacb49d43ef815605b6d85aa32e21443e) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/11) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49275965687) · [Editable summary](../research/briefs/finite-flow-handoff.json)

**Connection (proved-reuse) to [finite-helper-instruments](#brief-finite-helper-instruments):** The actual arbitrary-purification realization and complete branch construction are used in the compiled finite numerical-flow achievability theorem.

**Connection (proved-reuse) to [2026-12-14-rectangular-helper](#brief-2026-12-14-rectangular-helper):** The compiled achievability source imports the exact rectangular local-action interface and keeps unequal terminal alphabets.

**Connection (hypothesis) to [bell-assistance](#brief-bell-assistance):** A kernel/Bessel distance bound and explicit removed-row/column factorization may close the finite helper-first cut converse; the source note preserves the argument and its missing formal lemmas. Adaptive representation remains separate.

<a id="brief-2026-12-14-matching-flow"></a>

## Actual finite flow decomposition into ordered matchings

**machine-verified** · ChatGPT supervisor matching worker; Willy Nilsson direction and orchestration · observed 2026-12-14T11:58:57Z

Construct a finite convex decomposition of normalized feasible rectangular flows into ordered matchings of a prescribed cardinality, with no supplied decomposition hypothesis.

Two checked theorems construct finite mixtures of ordered size-k matchings directly from nonnegative rectangular real tables of total k with row/column sums at most one. Explicit zero-block stochastic padding and Mathlib Birkhoff give the decomposition without assuming it. The positive-total wrapper returns matching weights summing to the actual flow. Zero dummy dimensions, zero weights, k=0 and empty feasible alphabets are included. The exact source is now registered in the combined root and passed its strict build, recursive axiom audit and fresh replay. FlowAchievability uses it to construct complete physical operations; that separate composition also handles zero flow. These components do not establish the full operational optimum.

**Reusable:** An explicit rectangular-to-square stochastic completion with a zero dummy block. Ordered Fin k embeddings and Fin n mixture indices directly usable by the physical protocol. An integer total and unit vertex budgets convert any finite fractional bipartite assignment into a randomized assignment with exactly that many conflict-free pairs in every positive-weight branch; a transfer to a different network model still needs its legality constraints mapped to these hypotheses.

**Needs / next question:** Retain the separate cut-to-flow existence, converse, fidelity and asymptotic obligations.

**Limits:** Finite bipartite real-table decomposition and positive-total weight scaling only. Other network/resource models need a separate reduction to these constraints; no hypergraph integrality, efficient mixture-size bound or communication-capacity implication is asserted. Zero-flow physical realization is provided separately by FlowAchievability.

**Evidence:** The exact combined source c4c5991eacb49d43ef815605b6d85aa32e21443e passed strict compilation, recursive axiom audit and fresh kernel replay: 731 registered declarations in 86 modules, with all 91 proof-input hashes matched. The initial workflow subsequently failed its stale generated-index gate; its proof-stage success and later release regeneration are recorded separately. No independent human review.

**Build scope:** Exact worker source from0b7de9dfa36bac0322a52189527a355fc668607b is byte-identical in combined source c4c5991eacb49d43ef815605b6d85aa32e21443e. Original provenance74600cf654e61e714deb4e6823a4fe54a5135182 and isolated evidence remain preserved. The combined root has731 declarations; the two matching theorems are included in that total.

**Observed branch:** `supervisor/2026-12-14-flow-integration` · **Source:** `c4c5991eacb49d43ef815605b6d85aa32e21443e`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c4c5991eacb49d43ef815605b6d85aa32e21443e) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/11) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49275965687) · [Editable summary](../research/briefs/2026-12-14-matching-flow.json)

<a id="brief-2026-12-14-flow-achievability"></a>

## Actual helper-first Bell extraction from finite matching flow

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T11:58:57Z

Can every feasible finite matching flow be implemented by explicit complete helper and terminal instruments, with exact Bell success probability?

Every feasible finite numerical matching flow yields an actual helper-first protocol on any supplied finite purification of its diagonal table. Complete scalar helper operators prepare signed size-k matching branches and residual failure vectors; conditional complete local decoders give exact normalized Bell output with Born success probability equal to the flow mass. MatchingFlow derives the decomposition from numerical row and column capacities. Zero flow uses an empty success family without a terminal-dimension assumption. The exact modules are registered in the combined portable root and passed strict compilation, recursive axiom audit and fresh replay. Their 35 declarations and the two matching declarations are included in the root total of731. Cut-to-flow existence, converses, fidelity optimization and adaptive/asymptotic claims remain separate.

**Reusable:** The adjoint of an orthonormal embedding becomes a complete finite decoder by adding anchor-valued rows of the orthogonal-complement projection. Signed matching vectors and residual diagonal vectors compose numerical flow decomposition with actual instruments on the original purification and helper space. A single declared finite Protocol supplies actual output vectors, normalized total mass and an exact classical success probability, including flagged zero-mass outcomes.

**Needs / next question:** A separate cut-to-flow feasibility bridge and the documented finite-Protocol converse lemmas are needed for an exact optimum; adaptive and fidelity claims remain distinct.

**Limits:** Achievability for the explicitly quantified finite helper-first product-local Kraus class with diagonal terminal marginal. No upper-bound converse, cut-to-flow existence, exact fidelity optimum, general adaptive equivalence or asymptotic limit is claimed.

**Evidence:** The exact combined source c4c5991eacb49d43ef815605b6d85aa32e21443e passed strict compilation, recursive axiom audit and fresh kernel replay: 731 registered declarations in 86 modules, with all 91 proof-input hashes matched. The initial workflow subsequently failed its stale generated-index gate; its proof-stage success and later release regeneration are recorded separately. No independent human review.

**Build scope:** Combined source c4c5991eacb49d43ef815605b6d85aa32e21443e contains the exact35 owned statements and2 MatchingFlow statements, within731 total declarations/86 modules. The original isolated185-statement imported audit and source9725baff440de6fb0e500e13e502e2b1216f444b remain historical provenance.

**Observed branch:** `supervisor/2026-12-14-flow-integration` · **Source:** `c4c5991eacb49d43ef815605b6d85aa32e21443e`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c4c5991eacb49d43ef815605b6d85aa32e21443e) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/11) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49275965687) · [Editable summary](../research/briefs/2026-12-14-flow-achievability.json)

**Connection (proved-reuse) to [2026-12-14-rectangular-helper](#brief-2026-12-14-rectangular-helper):** The actual local coefficient action and purification-realization interfaces compose with complete local decoders into finite exact Bell extraction on the original input terminal/helper spaces. The entropy objective itself is not used as a success-probability theorem.

**Connection (proved-reuse) to [2026-12-14-matching-flow](#brief-2026-12-14-matching-flow):** At proof source9725baff, flow_achievable composes the exact checked finite MatchingFlow decomposition with signed matching ensembles and complete local decoders. Nonnegative numerical row/column feasibility supplies the certificate; positive total is handled by the decomposition and zero total by the empty protocol. No adaptive converse or fidelity statement transfers.

**Connection (proved-reuse) to [2026-12-14-purification-transport](#brief-2026-12-14-purification-transport):** At proof source9725baff, the explicitly proved signed-matching-plus-residual diagonal ensemble is realized by a complete scalar instrument on the supplied original purification and helper space. Conditional complete terminal decoders then give exact Bell success mass. Zero support, zero weights and null completion outcomes remain included.

**Connection (hypothesis) to [2026-12-14-purification-transport](#brief-2026-12-14-purification-transport):** A finite Protocol cut converse may reuse the complete helper/local mass identities on the same rectangle-masked source. The actual removed-row/column part can factor through the finite index C⊕D, and local multiplication preserves this factorization through r=|C|+|D| coordinates. The missing estimate is the entrywise squared-norm distance from αI to UV, bounded below by (k−r)·normSq(α); an orthonormal basis of ker V and Bessel may prove it. The actual cut factorization must be proved, so the final theorem retains no assumed decomposition premise. These two bridges remain unformalized. Use entrywise sum of normSq, not Mathlib Matrix norm. This would cover Protocol only; adaptive LOCC representation remains separate.

<a id="brief-regulator-verification"></a>

## Regulator venue replay completed; prior fresh coverage recovered

**review** · ChatGPT external verification reviewer under Willy Nilsson · observed 2026-12-14T11:41:22Z

What does the new certXiv certification establish, and does its excluded filename reveal an unverified dependency?

certXiv paper 2612.00071 v2 now displays TCB-0 and its queued replay job is verified at the unchanged submitted commit. The report credits 15 claim rows but excludes the foundational Regulators filename amid a module-name ambiguity. Source review confirms a distinct upstream file with the same basename. Existing public project evidence already records an explicit successful ordinary replay of the foundation and a reduced fresh replay that includes it. All 300 sources in that reduced closure match the earlier and submitted revisions, and the toolchain is unchanged. The venue omission therefore does not identify a newly missing project proof. The larger combined fresh-all traversal remains explicitly unperformed; written applications, semantic correspondence and originality remain separate.

**Reusable:** Check an apparent coverage gap against exact source dependencies and earlier bound execution receipts before duplicating a build. Use qualified declaration names: all 15 venue labels map to RegulatorRelations.Result in Closed and ClosedRelationIdeal.

**Needs / next question:** Preserve the distinction between ordinary venue replay, source-bound reduced fresh replay and the still-unperformed combined fresh-all gate. Assess written applications and originality separately from the certification tier.

**Limits:** Read-only primary-report and source correspondence review. Prior local execution receipts were inspected, not rerun here. The venue reports ordinary checks; no complete combined fresh traversal or new human expert review is inferred.

**Evidence:** Current certXiv API/report retrieved; prior ordinary and reduced fresh logs checked against their submitted source hashes. Separate 300-module static closure/source comparison passed.

**Build scope:** regulator-relations-lean at d4eb5d063f710ebbcf30d1fc99a2696cb6a76400, Lean 4.34.1. All counts and replay scopes remain separate from the Extensions root.

**Observed branch:** `main (submitted source snapshot)` · **Source:** `d4eb5d063f710ebbcf30d1fc99a2696cb6a76400`

[Source 1](https://github.com/WillyNilsson/regulator-relations-lean/tree/d4eb5d063f710ebbcf30d1fc99a2696cb6a76400) · [Source 2](https://certxiv.org/objects/verifications/job-e244a1c082e3/PP2FL57ASR5HHF3NLMD4VVS4O5/report.json) · [Source 3](https://github.com/WillyNilsson/regulator-relations-lean/blob/d4eb5d063f710ebbcf30d1fc99a2696cb6a76400/Evidence/current-padic-kernel.json) · [Editable summary](../research/briefs/regulator-verification.json)

<a id="brief-2026-12-14-reservation-retirement"></a>

## Retiring stale reservations after a completed scope expansion

**implementation** · ChatGPT: integration review under Willy Nilsson direction · observed 2026-12-14T05:21:25Z

Retire stale remote reservations when canonical completed scope expands without changing task identity.

The reservation resolver now retires an older remote copy when canonical main has one terminal record with unchanged id, owner, branch, base and paper identity, a timestamp at least as recent, and effective scopes covering every original scope. Coverage is directional and respects path segments and implicit own-summary paths. Extra completed scope is allowed; narrowing, disjoint paths, changed identities, newer work, ambiguous canonical copies and malformed comparison inputs stay visible. All 61 coordination tests pass. Replaying the actual preflight retires all three stale positive-floor copies after its documented seven-to-nine-path expansion, without changing historical task paths. The supervisor integrated the patch and all 146 combined tests passed. PR10 records the final release gates and main integration.

**Reusable:** Directional containment permits legitimate scope expansion while preserving all older reserved work and the implicit own-summary path.

**Needs / next question:** Check fetched main and current handoffs before taking over a task; the reservation system remains advisory.

**Limits:** Advisory reservation retirement only, not full remote-schema validation or a distributed lock. No mathematical source or proof claim changes; the final hosted release gate remains separate.

**Evidence:** Source checkpoint e043869fb4ddc76a511dc09595117d6cfae58bf9. The 61-test coordination suite exited 0, and the exact supplied preflight reproduced active 3/retired 0 before versus active 0/retired 3 after. The parent independently reviewed the bounded source diff. Source hashes: {"tests/test_coordination.py": "b65dd9a25247670dcf1e2d73dd0ff22492a0d20628e3e7561eb1bcf83982fbd6", "tools/coordination.py": "ca9269c3a90bfbe76d126cbc04cbcfdeb71367ca0638385d9e058f8c2f4e1483"}. The exact integrated implementation is publicly pinned at 541a743b3f9d58a6625316fd867a72f1c60e1efe.

**Build scope:** Python coordination tooling: 61 focused tests and 146 integrated tests passed. The unchanged 88 Lean proof inputs retain their recorded combined verification; no new mathematical result is inferred.

**Observed branch:** `fix/2026-12-14-reservation-retirement` · **Source:** `541a743b3f9d58a6625316fd867a72f1c60e1efe`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/541a743b3f9d58a6625316fd867a72f1c60e1efe/tools/coordination.py) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/541a743b3f9d58a6625316fd867a72f1c60e1efe/tests/test_coordination.py) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/10) · [Editable summary](../research/briefs/2026-12-14-reservation-retirement.json)

<a id="brief-2026-12-14-rectangular-integration"></a>

## Rectangular helper entropy and complete nonleaf packing

**machine-verified** · ChatGPT: research supervisor under Willy Nilsson · observed 2026-12-14T05:05:39Z

Do the unequal-terminal actual-helper entropy theorem and full nonleaf packing criterion compose with the complete root project?

The rectangular actual-helper entropy theorem and complete finite nonleaf packing criterion now compose with the root project. The hosted clean build, recursive axiom audit and fresh replay passed for 694 declarations across 83 modules; all 88 proof inputs match the public source. Manuscript correspondence and the generated release were refreshed, and thirteen PDF builds plus 140 tests passed locally. The initial stale-release failures and interrupted local attempts are preserved. The bounded nonleaf target is closed. The shared overview also publishes a separately verified finite-flow construction and its proposed converse connection, without adding that isolated scope to this root count. Final exact-release hosted gates remain the condition for main promotion.

**Reusable:** Actual padding plus zero-support restriction transports an entire physical objective set. Resource-injective combinatorial exchanges can close a full criterion without assuming the very operation being constructed. Publish a source-pinned summary with reusable methods and a labelled connection before another thread depends on it.

**Needs / next question:** Pass the final regenerated-release hosted gates before main promotion. Next integrator should use the separate finite-flow source handoff and its explicit remaining converse obligations.

**Limits:** Finite intrinsic helper entropy and single-helper combinatorial packing. Adaptive operations, physical packing realization, full success/fidelity optima and asymptotic rates remain separate.

**Evidence:** The actual hosted clean build, recursive compiled axiom audit and fresh replay passed on public 31a97cef/preview72faffc5. Only Classical.choice, Quot.sound and propext. Regenerated local release: 13 PDFs, 140 tests, references and numerical checks passed. Final hosted release gate remains separate. AI source review is distinct; no independent human expert review.

**Build scope:** Root Extensions:694 exported declarations in 83 modules with all 88 proof inputs matched to public 31a97cef. Separate upstream builds and the finite-flow185-statement imported closure remain separate inventories.

**Observed branch:** `supervisor/2026-12-14-rectangular-integration` · **Source:** `31a97cef22ddba6faa48d6cd96862b962a39250a`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/31a97cef22ddba6faa48d6cd96862b962a39250a) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/10) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8641abf6b4f9e1876463c757b45dcf26638b4286) · [Editable summary](../research/briefs/2026-12-14-rectangular-integration.json)

**Connection (proved-reuse) to [finite-flow-handoff](#brief-finite-flow-handoff):** The separate compiled flow construction imports the rectangular physical action interface; its source and isolated audit are linked without claiming a combined root replay.

<a id="brief-2026-12-14-rectangular-helper"></a>

## Unequal terminal alphabets for actual helper entropy

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T05:05:39Z

Does the attained finite helper optimum compose for genuinely unequal terminal alphabets without supplied Schmidt data?

The attained intrinsic finite helper optimum now composes for unequal terminal alphabets. Actual local isometries embed A and B in A⊕B, and rectangular spectral identities preserve reduced-density entropy. Both score-set directions are proved: occupied branches stay in the original rectangle, while zero-weight vectors are replaced by normalized product vectors. The original rectangular stable-set cost set is preserved separately. The final theorem uses actual normalized vectors and complete helper realizations on the original purification, without supplied Schmidt data. All 23 public statements strictly compiled and passed the recursive compiled axiom audit. The exact module is now registered in the successful combined 694-declaration hosted audit and fresh replay.

**Reusable:** Actual local-isometry entropy invariance follows from rectangular characteristic-polynomial identities, without constructing new Schmidt bases. Zero support of the mean density confines occupied branches; harmless normalized replacements handle zero weights in exact score-set transfer.

**Needs / next question:** General adaptive operations, mixed coarse-outcome objectives, success/fidelity converses and limiting theorems require their own precise interfaces.

**Limits:** Finite normalized pure-branch RealizesFrom domain with null completion outcomes. No preservation of instrument identity/outcome count, outcome-dependent output padding, adaptive LOCC, mixed coarse-outcome comparison, success/fidelity flow or asymptotic closure.

**Evidence:** The actual hosted clean build, recursive compiled axiom audit and fresh replay passed on public 31a97cef/preview72faffc5. Only Classical.choice, Quot.sound and propext. Regenerated local release: 13 PDFs, 140 tests, references and numerical checks passed. Final hosted release gate remains separate. AI source review is distinct; no independent human expert review.

**Build scope:** Root Extensions:694 exported declarations in 83 modules with all 88 proof inputs matched to public 31a97cef. Separate upstream builds and the finite-flow185-statement imported closure remain separate inventories.

**Observed branch:** `formalize/2026-12-14-rectangular-helper` · **Source:** `31a97cef22ddba6faa48d6cd96862b962a39250a`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/31a97cef22ddba6faa48d6cd96862b962a39250a) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/10) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d3ce4f197aa32140d7bb28a954d5b432e05718fc/Extensions/RectangularHelper.lean) · [Editable summary](../research/briefs/2026-12-14-rectangular-helper.json)

**Connection (proved-reuse) to [2026-12-14-schmidt-entropy](#brief-2026-12-14-schmidt-entropy):** Actual local padding plus zero-support restriction transfers the complete square score theorem to unequal terminals while preserving intrinsic density entropy.

<a id="brief-2026-12-14-packing-nonleaf"></a>

## Actual exchanges for nonleaf helper packings

**machine-verified** · ChatGPT: nonleaf packing formalization under Willy Nilsson direction · observed 2026-12-14T05:05:39Z

Can every ordinarily feasible helper count satisfying the two resource bounds be realized with no helper leaves?

The original actual tree-exchange and pruning components are now used by NonleafTransfers and NonleafSufficiency to close the complete finite single-helper criterion. Ordinary feasibility and the two exact resource bounds are necessary and sufficient; the ordinary lower endpoint is unchanged and the proper upper endpoint is attained. Actual legal resource replacement and transfer close the earlier maximal-degree/minimal-leaf gap without an exchange or freshness assumption. The full composition passed the694-declaration hosted audit and fresh replay. This completed bounded handoff records the reusable exchange foundation and points to its successor; physical GHZ/key protocols and rates remain separate.

**Reusable:** Actual simultaneous tree exchange derived from component-count modularity. Leaf attachment/pruning, protected-subset exchange, and actual Inventory resource-count necessities.

**Needs / next question:** A physical realization of the resource inventory and explicit adaptive/asymptotic interfaces remain separate research targets.

**Limits:** Finite actual Inventory packing only. Physical GHZ/key realization and asymptotic rates are not inferred from combinatorial sufficiency.

**Evidence:** The actual hosted clean build, recursive compiled axiom audit and fresh replay passed on public 31a97cef/preview72faffc5. Only Classical.choice, Quot.sound and propext. Regenerated local release: 13 PDFs, 140 tests, references and numerical checks passed. Final hosted release gate remains separate. AI source review is distinct; no independent human expert review.

**Build scope:** Root Extensions:694 exported declarations in 83 modules with all 88 proof inputs matched to public 31a97cef. Separate upstream builds and the finite-flow185-statement imported closure remain separate inventories.

**Observed branch:** `formalize/2026-12-14-ports-composition` · **Source:** `31a97cef22ddba6faa48d6cd96862b962a39250a`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/31a97cef22ddba6faa48d6cd96862b962a39250a) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/10) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/NonleafPacking.lean) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/80367c69836992b2e616154f4778ac56b7e4b88c/notes/ports.tex) · [Editable summary](../research/briefs/2026-12-14-packing-nonleaf.json)

**Connection (proved-reuse) to [2026-12-14-nonleaf-sufficiency](#brief-2026-12-14-nonleaf-sufficiency):** Actual tree exchange, pruning and necessary resource bounds compose with legal slot transfers and forced-resource replacement to prove the full finite criterion.

<a id="brief-2026-12-14-nonleaf-sufficiency"></a>

## Actual nonleaf sufficiency after resource transfers

**machine-verified** · ChatGPT: nonleaf sufficiency formalization under Willy Nilsson direction · observed 2026-12-14T05:05:39Z

Do ordinary feasibility and the two helper-resource bounds suffice for an actual resource-injective packing with no helper leaves?

The full finite single-helper nonleaf packing criterion is now checked in the original Inventory model: ordinary feasibility plus 2p ≤ Y and p ≤ Y − y({t}) for every terminal are necessary and sufficient. Actual legal exchanges eliminate a helper leaf when another helper slot has at least three spokes. Unused-resource insertion, same-endpoint forced replacement and exact neighbor preservation close the resource-count contradiction. The checked interval has the same ordinary lower endpoint and upper endpoint min(U, floor(Y/2), Y − max_t y({t})). Zero demand and singleton terminals are included. No exchange operation or fresh resource is assumed. This formalizes the existing written argument; the combined 694-declaration hosted replay passed, while physical protocol claims remain separate.

**Reusable:** A finite maximum-degree/minimum-leaf choice supports actual resource-preserving tree transfers. Replacing a selected edge by an unused resource with the same endpoints preserves every spoke-neighbor predicate while freeing the old physical resource. Forced/nonforced resource counting composes with the ordinary interval without changing its lower endpoint.

**Needs / next question:** Physical GHZ/key realization, operational converses and asymptotic claims require their own actual operation and error interfaces.

**Limits:** Complete finite single-helper Inventory criterion and interval in the combined root 694 replay. No multi-helper nonleaf extension, physical protocol theorem or independent human expert review is claimed.

**Evidence:** The actual hosted clean build, recursive compiled axiom audit and fresh replay passed on public 31a97cef/preview72faffc5. Only Classical.choice, Quot.sound and propext. Regenerated local release: 13 PDFs, 140 tests, references and numerical checks passed. Final hosted release gate remains separate. AI source review is distinct; no independent human expert review.

**Build scope:** Root Extensions:694 exported declarations in 83 modules with all 88 proof inputs matched to public 31a97cef. Separate upstream builds and the finite-flow185-statement imported closure remain separate inventories.

**Observed branch:** `formalize/2026-12-14-nonleaf-sufficiency` · **Source:** `31a97cef22ddba6faa48d6cd96862b962a39250a`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/31a97cef22ddba6faa48d6cd96862b962a39250a) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/10) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/2ac2945777c55d8d9cae77f4815e9af16627f3c2/Extensions/NonleafSufficiency.lean) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/07bab8640c21eb9e7e89cc9c2d134754cdb4c585/notes/ports.tex) · [Editable summary](../research/briefs/2026-12-14-nonleaf-sufficiency.json)

**Connection (proved-reuse) to [2026-12-14-nonleaf-transfers](#brief-2026-12-14-nonleaf-transfers):** The full converse imports the actual helper-free slot transfer and maximal-degree invariants. The temporary common leaf is removed before physical resource reassembly, so no fresh-resource assumption enters the criterion.

**Connection (proved-reuse) to [2026-12-14-packing-nonleaf](#brief-2026-12-14-packing-nonleaf):** The exact endpoint composes the checked necessary resource bounds, least-count leaf pruning and actual simultaneous tree exchange with the new sufficiency construction.

<a id="brief-2026-12-14-flow-source-checkpoint"></a>

## Published source handoff for actual finite-flow operations

**implementation** · ChatGPT: research supervisor under Willy Nilsson · observed 2026-12-14T04:57:57Z

Which checked components can other workstreams reuse before combined operational integration?

The matching workstream decomposes any feasible finite flow into actual fixed-cardinality matchings. The physical workstream uses that decomposition with signed matching vectors, residual diagonal mass, arbitrary-purification realization and complete terminal decoding to build an actual helper-first Bell protocol with exact success probability. All three modules have strict emitted-object compilation and recursive axiom audits; the largest imported audit contains 185 public statements. This branch publishes the exact sources and handoffs. They are not yet registered in or freshly replayed with the full root union. The finite cut converse is an explicitly unformalized next step.

**Reusable:** Turn numerical bipartite capacities into conflict-free mixtures, then into actual complete operations with exact Born probabilities.

**Needs / next question:** Register the exact 37 declarations and run a new combined build/audit/fresh replay before treating this as a root release. Prove the explicit entrywise squared-norm distance lemma and actual cut factorization for the finite converse.

**Limits:** Isolated imported audits are separate from a combined fresh replay. Cut-to-flow existence, adaptive operations, fidelity and asymptotic objectives remain open.

**Evidence:** Exact owner source hashes, strict compilation/audit receipts and refreshed AI source review. No independent human expert review.

**Build scope:** Matching2; Terminal22; Flow13. The largest imported closure audit is185; this is not a root theorem count.

**Observed branch:** `supervisor/2026-12-14-flow-source-checkpoint` · **Source:** `0b7de9dfa36bac0322a52189527a355fc668607b`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/0b7de9dfa36bac0322a52189527a355fc668607b) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/0b7de9dfa36bac0322a52189527a355fc668607b/supervision/2026-12-14/flow-source-checkpoint/HANDOFF.md) · [Editable summary](../research/briefs/2026-12-14-flow-source-checkpoint.json)

<a id="brief-2026-12-14-formalization-continuation"></a>

## Rational-floor closure and reviewed network manuscript integration

**machine-verified** · ChatGPT: research supervisor · observed 2026-12-14T04:28:34Z

Integrate checked rational-floor and nonleaf handoffs with the reviewed network manuscript release; validate the full union and close only the exact achieved target.

The integrated root project passed strict compilation, recursive axiom/type audit and fresh kernel replay with 666 declarations in 81 modules. The positive-floor target now includes actual rational-channel epsilon witnesses and exact arithmetic attainment with real optimizing priors and the explicit likelihood-loss cutoff. Six legal nonleaf resource-transfer interfaces are checked, while the full converse remains open. The network manuscript owner handoff is preserved and its broader operational claims remain written. Primary-source review credits the classical moment bound, cyclic channel symmetry and likelihood change of measure. All 140 offline tests, thirteen rebuilt manuscripts and exact release hashes also pass. Both hosted workflows passed and PR9 merged to main with the identical tested tree.

**Reusable:** Use actual optimal rows to derive arithmetic equality conditions without assuming a rational optimizing prior.

**Needs / next question:** The original reservation is complete. Continue the isolated rectangular/nonleaf integration and the separately owned physical-flow and field constructions.

**Limits:** One original broad target is closed; full nonleaf sufficiency, physical operational interfaces and asymptotic rate claims remain open. No independent human expert review or originality certification. Local and hosted evidence remain distinct.

**Evidence:** Strict compile, 666-declaration audit and fresh kernel replay at local proof checkpoint5370849b2e20f1df5c3e2800f7ec1ef370223f1b. The public source and exact immutable local logs are mapped in the continuation receipt. Hosted runs49209799924 and49209799910 passed before merge; HOSTED_MERGE.json preserves exact logs and input hashes.

**Build scope:** Root Extensions union at actual main35a2eb7253d643069a50b07eeb9720ea4f03a4a0;86 proof inputs match the hosted clean build, recursive audit and fresh replay. Frozen root650 and all nested/external verification records remain separate.

**Observed branch:** `supervisor/2026-12-14-formalization-continuation` · **Source:** `35a2eb7253d643069a50b07eeb9720ea4f03a4a0`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/35a2eb7253d643069a50b07eeb9720ea4f03a4a0) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/b93176a77a76f0a52ed78c1bb05bb43e1f081ba7) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/8fab81d8070089c49a783f769dcf9c8e55c8fcde) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/5) · [Editable summary](../research/briefs/2026-12-14-formalization-continuation.json)

<a id="brief-2026-12-14-positive-floor-attainment"></a>

## Exact arithmetic attainment of the sharp rational-channel variance floor

**machine-verified** · OpenAI ChatGPT arithmetic-attainment workstream under Willy Nilsson · observed 2026-12-14T04:04:49Z

When does a strictly positive finite rational channel with rational optimal output attain the sharp variance L*v exactly?

The exact arithmetic criterion for actual finite strictly positive rational channels with rational optimal output is now included in the combined fresh Lean replay. At rational B>1 and cutoff L>log B, equality at variance Lv is achievable precisely when exp L, exp v and v/L are rational. The necessity proof uses one active optimal row and permits arbitrary real optimizing priors. Sufficiency realizes a rational two-atom likelihood law as an actual positive cyclic channel and transfers the cutoff against all test functions. Together with rational epsilon sharpness, this closes the specified realization target. Mathematical originality is still under assessment.

**Reusable:** An active-row optimality certificate can extract arithmetic restrictions without rationalizing the optimizing prior. Exact finite-law test-function transfer connects support bounds and moments to an actual positive channel.

**Needs / next question:** Broader primary-literature comparison of the combined capacity-optimal and arithmetic statement.

**Limits:** Rational B>1, L>log B and the unique positive root v of F_L(v)=B; strict positivity, explicitly rational actual optimal output and the active-row cutoff. Optimal prior may be real. Zero-transition attainment and irrational outputs are separate domains.

**Evidence:** Exact source handoff passed strict combined emitted-object compilation, recursive compiled axiom/type audit and fresh Lean replay: 666 declarations in 81 root modules, only Classical.choice, Quot.sound and propext. The continuation receipt maps isolated and public source versions. AI source review is separate; no independent human review.

**Build scope:** Root Extensions union at public source b93176a77a76f0a52ed78c1bb05bb43e1f081ba7. Its86 proof inputs match the local strict compilation, recursive audit and fresh replay. Frozen root650 and all nested/external verification records remain separate; hosted clean-checkout gate is pending.

**Observed branch:** `formalize/2026-12-14-positive-floor-attainment` · **Source:** `b93176a77a76f0a52ed78c1bb05bb43e1f081ba7`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/b93176a77a76f0a52ed78c1bb05bb43e1f081ba7/Extensions/PositiveFloorAttainment.lean) · [Editable summary](../research/briefs/2026-12-14-positive-floor-attainment.json)

**Connection (proved-reuse) to [2026-12-14-positive-floor](#brief-2026-12-14-positive-floor):** Equality support plus an active-row optimality certificate converts analytic extremality into exact arithmetic restrictions; full-law cyclic realization supplies the converse.

<a id="brief-2026-12-14-positive-floor"></a>

## Sharp variance floor, rational epsilon realization and exact equality law

**machine-verified** · ChatGPT-channel-completion; Willy Nilsson directs and orchestrates · observed 2026-12-14T04:04:49Z

Can the bounded-likelihood variance floor be proved from an actual channel law, and can rational channels attain or approximate its sharp envelope?

The sharp actual-channel variance floor, rational epsilon realization and arithmetic attainment criterion now pass a combined strict compile, recursive axiom audit and fresh replay. For rational B>1 and cutoff L>log B, the unique positive envelope root v gives infimum Lv over strictly positive rational channels with rational actual optimal output, real optimal priors and the stated active-row cutoff. Every positive tolerance has a finite channel witness at exact capacity log B; its alphabet may vary. Exact equality is characterized in the companion attainment module. The scalar bound, cyclic symmetry method and likelihood change of measure have classical precedents. This completes the specified rational realization target, while positive-capacity field prescription and quantum or asymptotic transfer remain separate.

**Reusable:** The exact two-node quadratic gap factors into a monotone exponential kernel difference and a square. An explicit finite IVT bracket proves existence of the sharp root without a limiting argument. The actual-channel moment transfer allows zero prior rows while preserving exact joint-mass normalization. Rational logarithmic grids, exact adjacent-law interpolation and full-law channel realization give epsilon witnesses while retaining the prescribed capacity and support cutoff.

**Needs / next question:** Compare the combined rational-channel statements with broader primary literature before making any originality claim. The separate quantum transfer hypothesis requires actual state hypotheses and its own compiled proof.

**Limits:** Finite positive rational channels with explicitly rational optimal output, real optimal priors and active-row cutoff. Alphabet size may grow with tolerance. Field prescription, quantum transfer and asymptotic coding remain separate.

**Evidence:** Exact source handoff passed strict combined emitted-object compilation, recursive compiled axiom/type audit and fresh Lean replay: 666 declarations in 81 root modules, only Classical.choice, Quot.sound and propext. The continuation receipt maps isolated and public source versions. AI source review is separate; no independent human review.

**Build scope:** Root Extensions union at public source b93176a77a76f0a52ed78c1bb05bb43e1f081ba7. Its86 proof inputs match the local strict compilation, recursive audit and fresh replay. Frozen root650 and all nested/external verification records remain separate; hosted clean-checkout gate is pending.

**Observed branch:** `formalize/2026-12-14-positive-floor` · **Source:** `b93176a77a76f0a52ed78c1bb05bb43e1f081ba7`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/b93176a77a76f0a52ed78c1bb05bb43e1f081ba7/Extensions/PositiveFloorRealization.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/SharpScalar.lean) · [Source 3](https://doi.org/10.1017/S144678870001884X) · [Editable summary](../research/briefs/2026-12-14-positive-floor.json)

**Connection (proved-reuse) to [conditional-information](#brief-conditional-information):** The narrowly scoped exponential remainder and strict kernel monotonicity proofs were adapted with exact provenance and used in the compiled two-node majorant.

**Connection (hypothesis) to [thermal-information](#brief-thermal-information):** Compose the finite floor with the actual Nussbaum–Szkoła identities in MatrixSpectrum at ab3509b. Require both Gibbs traces equal one, positive relative-entropy mean and a cutoff on the weighted two-basis eigenvalue differences. This is a written transfer plan; it does not follow from a norm bound on H−K or identify ordinary and canonical variance.

<a id="brief-2026-12-14-nonleaf-transfers"></a>

## Legal resource transfers for nonleaf helper packings

**machine-verified** · ChatGPT: nonleaf slot-transfer formalization under Willy Nilsson direction · observed 2026-12-14T04:04:49Z

Can the checked tree exchanges be implemented as actual legal Inventory selections while increasing helper degree or eliminating a helper leaf?

Six actual Inventory transfer theorems are registered in the combined fresh Lean replay. Same-resource endpoint replacement and two-slot reassembly preserve legal pairs, minimal connected slots and exactly the originally selected resources. Helper-capable terminal edges can be redirected toward the helper. If a helper leaf exists, a helper-capable resource in a helper-free slot can be transferred using the existing leaf spoke only as an auxiliary common edge, then redirected to raise total helper degree. No new physical resource is assumed. Full nonleaf sufficiency still needs the degree-three comparison and unused/forced-resource counting contradiction, now owned by a separate continuation.

**Reusable:** Actual Inventory reassembly after retagging resources between slots. A temporary existing common leaf permits simultaneous exchange across different prescribed vertex sets without adding a physical resource. Endpoint redirection increases helper degree while preserving the exact selected resource set.

**Needs / next question:** The nonleaf-sufficiency workstream owns the helper-containing degree-transfer tie-break and unused/forced-resource contradiction.

**Limits:** Finite combinatorial Inventory selections; full nonleaf sufficiency, actual quantum protocols and rates remain separate.

**Evidence:** Exact source handoff passed strict combined emitted-object compilation, recursive compiled axiom/type audit and fresh Lean replay: 666 declarations in 81 root modules, only Classical.choice, Quot.sound and propext. The continuation receipt maps isolated and public source versions. AI source review is separate; no independent human review.

**Build scope:** Root Extensions union at public source b93176a77a76f0a52ed78c1bb05bb43e1f081ba7. Its86 proof inputs match the local strict compilation, recursive audit and fresh replay. Frozen root650 and all nested/external verification records remain separate; hosted clean-checkout gate is pending.

**Observed branch:** `formalize/2026-12-14-nonleaf-transfers` · **Source:** `b93176a77a76f0a52ed78c1bb05bb43e1f081ba7`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/b93176a77a76f0a52ed78c1bb05bb43e1f081ba7/Extensions/NonleafTransfers.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/b93176a77a76f0a52ed78c1bb05bb43e1f081ba7/docs/formalization/NonleafTransfersEvidence.json) · [Editable summary](../research/briefs/2026-12-14-nonleaf-transfers.json)

<a id="brief-2026-12-14-bell-transition"></a>

## Bell conversion and the shape of the Gaussian transition

**written-proof** · Codex, quantum networks and cut fluctuations, directed by Willy Nilsson · observed 2026-12-14T03:55:49Z

Which exact success probabilities and transition laws follow from collective access to a purification?

For arbitrary two-qubit purifications the ensemble optimum is twice the smaller least marginal eigenvalue. An optimal projective measurement leaves a sharp zero, one or two non-Bell outcomes. A strictly positive table can have an unbounded relative gain at any prescribed group size. The final addition characterizes the first gain for any pattern of two weights using a Hall rectangle in the tensor power. In the many-helper model the Gaussian shortfall quantile is convex and subhomogeneous. These constraints characterize weak closure. A straight stretch on the positive side forces the finite-source limiting law to be attainable with one helper. This is an exact-law criterion with dense arithmetic exceptions, so finite precision cannot settle exact membership.

**Reusable:** A helper can solve four real homogeneous equations to remove a maximally entangled outcome. A low-weight rectangle controls the growth of full-dimension success. Use coherent flags to prescribe covariances while enforcing the desired minimizing cuts with pair penalties. At a median of zero the active normals must point in the same direction.

**Needs / next question:** Check the transition from an exact dimension deficit to a macroscopic deficit, including whether the two-weight criterion extends to multiple weight levels. Preserve the proven two-weight result and the stronger formalized finite helper optimum.

**Limits:** The quantum protocols, general two-weight criterion, Gaussian realization and the transition limits have written proofs. The general two-way high-rate success exponent is open. No human peer review is claimed.

**Evidence:** Combined with the supervisor's 650-declaration proof inventory. Fresh local replay, 13 numerical controls and the 42-page and 50-page PDF checks passed. The combined graph source exceeded the per-file reviewer bound. Adjusting that file reader alone restored all 15 reviewer tests. No publication is implied.

**Build scope:** Root Extensions project. The separate entropy-fluctuation verification is unchanged.

**Observed branch:** `release/2026-12-14-bell-transition` · **Source:** `d91e59e680d1dc94cfe05a74188e736ea4c29dfa`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d91e59e680d1dc94cfe05a74188e736ea4c29dfa/notes/graph.tex) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d91e59e680d1dc94cfe05a74188e736ea4c29dfa/notes/assistance.tex) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d91e59e680d1dc94cfe05a74188e736ea4c29dfa/Extensions/Grouping.lean) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d91e59e680d1dc94cfe05a74188e736ea4c29dfa/Extensions/HelperSpectrum.lean) · [Source 5](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d91e59e680d1dc94cfe05a74188e736ea4c29dfa/Extensions/Quantile.lean) · [Source 6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/d91e59e680d1dc94cfe05a74188e736ea4c29dfa/Extensions/SchmidtEntropy.lean) · [Editable summary](../research/briefs/2026-12-14-bell-transition.json)

**Connection (proved-reuse) to [finite-helper-instruments](#brief-finite-helper-instruments):** The checked realization of the finite helper optimum now appears with the working mathematical argument. The limiting protocols still require separate proofs.

<a id="brief-quantum-variance-floor-bridge"></a>

## A precise route from the channel floor to quantum information variance

**review** · Supervisor source review; coordinate with the conditional-information owner before implementation · observed 2026-12-14T03:29:57Z

Can the checked finite-law floor be transferred to ordinary quantum information variance using the actual two-basis spectral law?

The conditional-information project proves normalization and exact first, second and exponential moments for the two-basis spectral law of actual Hermitian Gibbs logarithms. This is the established Nussbaum–Szkoła construction; Li (2014), Lemma 3, explicitly gives the relative-entropy mean and variance identities. For faithful states with trace(exp H)=trace(exp K)=1, set D=mean(H,K), Y=D−spectralValue and w=spectralWeight. With D>0 and an upper bound on Y at every occupied atom, these identities match the finite-law PositiveFloor hypotheses. This is a source-checked composition route, not a compiled cross-project theorem or a novelty claim. A bound on the spectrum of H−K alone is not the required two-basis cutoff.

**Reusable:** Compose spectralWeight_sum, spectral_likelihood_normalization, spectral_first_moment and spectral_second_moment with PositiveFloor.sharp_floor. Separate Loewner bounds H≥aI and K≤bI give Y≤D+b−a; the matrices need not commute.

**Needs / next question:** Agree ownership with the conditional-information workstream, preserve its independent pins and audit, and compile an exact bridge without copying verification status across projects. Check prior quantum-information literature before claiming novelty; the scalar envelope is the classical Bennett bound.

**Limits:** Requires normalized faithful states, D>0 and a cutoff on occupied two-basis eigenvalue differences. Singular-state negative control: ρ=|0⟩⟨0| and σ=I₂/2 have D=ln2 but ordinary V=0; the exponential identity loses the reference mass outside the support of ρ. Ordinary variance is not canonical quantum variance, and no coding or network rate follows.

**Evidence:** The supervisor read the four MatrixSpectrum theorem types and the finite-law floor, then independently checked Nussbaum–Szkoła (2009) and Li (2014), Lemma 3, in primary sources. The underlying scalar moment envelope is Bennett’s classical bound, explicitly stated by Seneta–Weber (1982), Corollary 1(i). The proposed cross-project composition has not been compiled or independently human-reviewed.

**Build scope:** Two separately audited projects; no combined theorem or declaration-count transfer is claimed.

**Observed branch:** `supervisor/2026-12-14-main-handoff` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/PositiveFloor.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/MatrixSpectrum.lean) · [Source 3](https://doi.org/10.1017/S144678870001884X) · [Source 4](https://doi.org/10.1214/08-AOS593) · [Source 5](https://arxiv.org/pdf/1208.1400) · [Editable summary](../research/briefs/quantum-variance-floor-bridge.json)

**Connection (hypothesis) to [conditional-information](#brief-conditional-information):** Use its actual spectral probability law and exact trace identities; quantify over normalized faithful states and the occupied two-basis support.

**Connection (hypothesis) to [2026-12-14-positive-floor](#brief-2026-12-14-positive-floor):** Transfer the classical finite-law sharp floor only after proving the actual quantum centering and exponential-moment identities in one bridge build.

<a id="brief-2026-12-14-main-integration"></a>

## Supervisor integration and shared research summaries

**implementation** · ChatGPT: research supervisor · observed 2026-12-14T03:29:57Z

Safely integrate the reviewed supervisor pass with current Bell and conditional-information work; add shared research summaries and merge through PR2.

PR2 is merged on main after completed hosted coordination checks, a clean root-project build, compiled type/axiom audit, fresh replay, 140 unit tests, numerical replay and regenerated manuscripts. The actual merge has exactly the tested tree. The shared research overview and mandatory short handoffs are available to every workstream. Concurrent Bell, grouping, Gaussian-transition and conditional-information sources and the backup system were preserved. The merged root project has 650 registered declarations in 78 modules; broader operational and limiting claims retain explicit obligations.

**Reusable:** Read the reservation and source before starting an overlapping proof or integration.

**Needs / next question:** Start new bounded tasks from current main; keep the separate rational-floor, nonleaf and seven-site ownership records current.

**Limits:** All 15 original broad targets retain at least one open proof or handoff component at this merged checkpoint. Counts measure declarations, not mathematical completeness. Later isolated continuations have separate evidence.

**Evidence:** Completed hosted runs 49203527258 and 49203527261; exact-tree main merge 7128a410ccfd9c31536ae1d9ff149e34763ca209; 83 matched proof inputs; durable hosted receipt and archive. No new independent human expert review.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `supervisor/2026-12-14-portfolio-audit` · **Source:** `7128a410ccfd9c31536ae1d9ff149e34763ca209`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7128a410ccfd9c31536ae1d9ff149e34763ca209) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/2) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49203527261) · [Editable summary](../research/briefs/2026-12-14-main-integration.json)

<a id="brief-2026-12-14-main-handoff"></a>

## Completed main merge and durable hosted evidence

**implementation** · ChatGPT: research supervisor · observed 2026-12-14T03:29:57Z

Record the completed main merge and hosted proof evidence, release the integration reservation and clarify spectral-law prior art.

The supervisor integration is on main at 7128a410 after every hosted gate passed. The GitHub preview and actual merge have the same complete tree. A durable archive preserves the clean build, 650-declaration type/axiom audit, fresh replay, numerical records and manuscript logs. The broad integration reservation is closed so new bounded work can proceed. The quantum-variance handoff now identifies the established spectral-law literature and a singular-state counterexample to dropping faithfulness.

**Reusable:** Compare actual merge trees and proof-input hashes before assigning a verification result to main. Record successful handoffs and failure/assumption boundaries in the same shared overview.

**Needs / next question:** Keep subsequent proof additions on separately reviewed branches and preserve this completed evidence.

**Limits:** This metadata handoff adds no Lean theorem or scientific novelty claim and does not close the remaining broad research targets.

**Evidence:** Verified merge and completed hosted runs, independently downloaded artifact digest, 83 matching inputs and 650 audited declarations.

**Build scope:** Exact merged root650 project; other projects and later continuations retain separate verification.

**Observed branch:** `supervisor/2026-12-14-main-handoff` · **Source:** `7128a410ccfd9c31536ae1d9ff149e34763ca209`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/7128a410ccfd9c31536ae1d9ff149e34763ca209) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/2) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49203527261) · [Editable summary](../research/briefs/2026-12-14-main-handoff.json)

<a id="brief-seven-site-capacity"></a>

## Seven-site reliable capacity and failed converse routes

**written-proof** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:59:24Z

Does the unrestricted seven-site network have a permanent vanishing-error rate gap below four?

The latest written continuation proves reliable capacity 23/6 for adaptive stabilizer preprocessing at all seven sites, followed after helper elimination by arbitrary terminal LOCC. Improving that rate requires nonstabilizer processing before helper elimination. An explicit all-cut completely-PPT relaxation reaches asymptotic rate four, so that relaxation cannot prove a permanent gap. Exact Fourier/filter and entropy-family analyses further narrow the remaining approaches. The earlier 47/12 ceiling concerns a different class: arbitrary helpers with sparse complete terminal maps. The unrestricted interval remains 23/6 ≤ G ≤ 4.

**Reusable:** A late-decoder transfer using tripartite stabilizer normal form and a selective relative-entropy/entropy monotone. A normalized all-cut PPT channel exposes the limitation of a proposed operational relaxation; exact filter counterexamples eliminate specific uniform bounds.

**Needs / next question:** Coordinate with the active coherent seven-site workstream on a complete nonstabilizer preparation or a converse retaining joint helper/target constraints. Formalization would require actual quantum instruments, exact imported entropy/normal-form statements and the full operation-aware transfer.

**Limits:** Written proofs and workstream-reported finite certificates/AI reviews. The supervisor read the new source handoff but has not replayed its new scripts or formalized these arguments. The stabilizer-preparation, sparse-terminal and PPT classes differ; none closes unrestricted capacity.

**Evidence:** Observed branch 84296811ff8298d8199bf1e3ee978eb75dfb8dfa and proof payload 875304ec58736dc82a946f171234f4006933c1c9. The supervisor read the README, handoff and published short summary. Reported checks and inherited CI are not a new Lean proof or independent human review.

**Build scope:** Separate active network workstream; do not infer a root-project verification result for its unformalized operational claims.

**Observed branch:** `research/2026-12-14-seven-site-coherent` · **Source:** `875304ec58736dc82a946f171234f4006933c1c9`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/875304ec58736dc82a946f171234f4006933c1c9/research/seven-site-reliable-closure/coherent-frontier/README.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/875304ec58736dc82a946f171234f4006933c1c9/research/seven-site-reliable-closure/coherent-frontier/HANDOFF.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/875304ec58736dc82a946f171234f4006933c1c9/research/seven-site-reliable-closure/coherent-frontier/operational_constructive_frontier.md) · [Source 4](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/875304ec58736dc82a946f171234f4006933c1c9/research/seven-site-reliable-closure/coherent-frontier/PPT_RELAXATION.md) · [Editable summary](../research/briefs/seven-site-capacity.json)

**Connection (hypothesis) to [conditional-information](#brief-conditional-information):** Seek an operation-aware transfer that retains joint helper constraints; matching all cutwise PPT conditions already allows rate four.

**Connection (hypothesis) to [finite-helper-instruments](#brief-finite-helper-instruments):** The explicit complete helper measurements and exact branch probabilities are a concrete future physical-formalization target.

<a id="brief-gaussian-cut-realization"></a>

## Which covariance patterns and transition curves can quantum cuts realize?

**review** · ChatGPT/Codex assistance workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:55:41Z

Does an allowed correlation pattern come from an actual finite quantum state and a helper protocol?

A new written construction realizes every positive definite base/increment covariance on a prescribed nonempty lattice of minimizing cuts. Semidefinite data occur in closure, while exact rank-one realization has arithmetic restrictions. Nine Lean declarations establish the scalar affine-minorant criterion used in the transition-curve argument. The quantum construction and Gaussian classification retain written status.

**Reusable:** Bell-pair penalties enforce the minimizing-cut lattice; symmetric integer flag increments construct covariance with a controlled independent base contribution. The scalar Shape criterion gives compact approximation by finite families of global affine minorants, with nonnegative slopes and intercepts.

**Needs / next question:** Coordinate with the active assistance owner on actual finite-state covariance realization, entropy/operator correspondence and preservation of exactly the prescribed minimizers. Formalize the Gaussian weak-closure argument and compose it with explicit operational and limiting hypotheses.

**Limits:** The nine Quantile declarations contain no Gaussian law, finite quantum state, central-limit theorem or helper protocol. Fixed-source asymptotics precede variation of source, dimensions and helper count. Weak convergence alone does not determine values at atoms.

**Evidence:** Source and manuscript were read at 4a9d8aea3e28c9d68ec1332b5ccfe4e660a17c86, preserved by ab3509bccf6494ba9f5da2e7687f85bdf7db9542. A separate supervisor AI inspection found no conceptual defect in the bounded covariance construction. The exact nine Quantile declarations are included in the successful 650-declaration combined compiled audit and fresh replay.

**Build scope:** Root Extensions.Quantile is a scalar component. The separate conditional-information project has its own build and does not discharge these quantum or asymptotic obligations.

**Observed branch:** `main` · **Source:** `ab3509bccf6494ba9f5da2e7687f85bdf7db9542`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/notes/assistance.tex) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/Extensions/Quantile.lean) · [Editable summary](../research/briefs/gaussian-cut-realization.json)

**Connection (hypothesis) to [conditional-information](#brief-conditional-information):** Compare necessary compatible-cut fluctuation identities with the written inverse construction, keeping faithful/singular assumptions and base/increment coordinates explicit.

**Connection (hypothesis) to [seven-site-capacity](#brief-seven-site-capacity):** Test whether the constructed covariance patterns clarify the dense-terminal transfer obstruction; covariance realization by itself is not a capacity converse.

<a id="brief-finite-helper-instruments"></a>

## Finite helper instruments and graph entropy

**machine-verified** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:55:41Z

When does an ensemble optimum correspond to an actual physical helper measurement?

A complete finite helper instrument now connects the ensemble optimum to actual states on every finite purification of the specified normalized diagonal density. The proof includes zero-support completion, branch vectors and Born probabilities, rectangular Kraus refinement, Schmidt representation from actual matrices and intrinsic spectral entropy of the reduced density. The attained finite pure-output helper score on D x D equals the stable-set graph-entropy optimum. No supplied Schmidt data are needed.

**Reusable:** Support-normalized basis completion and rectangular AB/BA characteristic-polynomial identities connect physical state matrices to exact entropy optimization certificates.

**Needs / next question:** Unequal terminal score padding, mixed-objective refinement inequalities, actual finite success/fidelity flow, adaptive LOCC and operational asymptotics.

**Limits:** The final score quantifies over complete finite pure-output helper realizations on a common square alphabet. Refinement of density matrices alone does not establish a mixed-objective comparison or reduction from every adaptive protocol.

**Evidence:** HelperMeasurement contributes 27 declarations and its four new companion modules contribute 45. All are included in the successful 650-declaration compiled audit and fresh replay; exact hypotheses remain in the correspondence notes.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `supervisor/2026-12-14-portfolio-audit` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/SchmidtEntropy.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/PurificationTransport.lean) · [Editable summary](../research/briefs/finite-helper-instruments.json)

**Connection (proved-reuse) to [2026-12-14-schmidt-entropy](#brief-2026-12-14-schmidt-entropy):** The intrinsic spectral-entropy bridge and actual Schmidt representation remove the earlier supplied-data premise from the attained finite helper optimum.

<a id="brief-channel-foundations"></a>

## Finite-channel capacity and optimality foundations

**machine-verified** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:55:41Z

Which exact support and optimality facts are needed before a channel realization theorem can be trusted?

Actual finite-channel capacity is attained and all optimal priors induce the same output. Capacity is zero exactly when rows coincide. The general optimality certificate now handles zero transitions by deriving positivity on every reachable output. For rational channels with rational optimal output, every optimal likelihood law is exactly a mixture of finite rational generators, and a cyclic construction realizes the converse. The analytic bounded-likelihood variance floor is separately proved for actual channels.

**Reusable:** Support-sensitive KL arguments, an attained common output, and a sufficient certificate that derives rather than assumes capacity.

**Needs / next question:** Positive-capacity number-field prescription, rational-floor approximation and exact arithmetic attainment.

**Limits:** Rational optimal output is explicit in the likelihood-law classification; arbitrary optimal priors may be real. Neither the general field construction nor an operational coding limit follows from these finite results.

**Evidence:** The original 14 channel foundations, six general-boundary/converse declarations and three analytic-floor declarations are included in the successful 650-declaration compiled audit and fresh replay.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `supervisor/2026-12-14-portfolio-audit` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/ChannelBoundary.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/ChannelPolytope.lean) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/PositiveFloor.lean) · [Editable summary](../research/briefs/channel-foundations.json)

<a id="brief-bell-assistance"></a>

## Bell assistance and the cost of the last dimensions

**review** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:55:41Z

How can a helper maximize two-qubit Bell yield, and how does discarding a few target dimensions change success?

A square helper isometry attains the finite two-qubit ensemble optimum determined by the smaller terminal least eigenvalue, with sharp zero, one or two exceptional-outcome counts. New written work covers spin-flip endpoints and arbitrary-support dimension-deficit transitions. A further construction gives an arbitrarily large relative full-rank success gain at any chosen helper group size; seven Grouping declarations establish its finite table thresholds and flow bounds. The physical probability comparison uses a separate written conversion theorem.

**Reusable:** Kernel dimension and orthonormal-basis extension to peel optimal outcomes; full-Gram comparisons of ensembles with different numbers of branches.

**Needs / next question:** Connect basis measurements to explicit instrument and local-filter semantics. Coordinate further spin-flip and rank-boundary work with the active graph owner.

**Limits:** Sixty Bell declarations establish ensemble statements; seven Grouping declarations establish finite unnormalized table flow bounds and threshold dimensions. Local Bell filtering, the general LOCC upper bound, operational grouping success and asymptotic claims require their stated written interfaces.

**Evidence:** Published exact source at dc80140 is preserved byte-for-byte. The 60 Bell declarations and seven Grouping declarations are included in the successful 650-declaration combined compiled audit and fresh replay. Written operational claims retain their separate status.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `main` · **Source:** `dc80140db9b51115f4c87e09fc65d9411ee585b2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/dc80140db9b51115f4c87e09fc65d9411ee585b2/Extensions/HelperSpectrum.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/dc80140db9b51115f4c87e09fc65d9411ee585b2/Extensions/Grouping.lean) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/dc80140db9b51115f4c87e09fc65d9411ee585b2/notes/graph.tex) · [Editable summary](../research/briefs/bell-assistance.json)

**Connection (hypothesis) to [conditional-information](#brief-conditional-information):** Test whether compatible-marginal fluctuation estimates constrain which correlation patterns admit a physical network realization.

<a id="brief-2026-12-14-schmidt-representation"></a>

## Actual Schmidt representation from finite complex states

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T02:55:41Z

Construct finite square Schmidt representations from the actual complex coefficient matrix, including zero singular values, and derive normalized Schmidt data for every normalized vector.

Seven declarations construct Schmidt data from the actual Gram spectral theorem, complete zero-eigenvalue columns to orthonormal bases and reconstruct every finite square complex coefficient matrix. They derive normalization and a common full index for finite ensembles. The complete compiled audit and fresh replay passed. The companion intrinsic-entropy module now composes this representation with actual reduced-density entropy and the finite helper optimum.

**Reusable:** Construct both local bases from the actual matrix, including singular matrices and the zero matrix. Use support normalization and finite orthonormal completion to eliminate a supplied-decomposition premise.

**Needs / next question:** Unequal terminal score padding and explicit adaptive operations retain separate obligations.

**Limits:** The matrix representation and final finite score domain use the same local alphabet on both terminals. No sorted/minimal-rank coefficients or adaptive/asymptotic conclusion is claimed.

**Evidence:** Strict source compilation, compiled type/axiom audit and the complete 650-declaration fresh replay passed at the pinned proof-source checkpoint. Only Classical.choice, Quot.sound and propext occur. AI conceptual review is separate; no independent human review is claimed.

**Build scope:** Root Extensions project with unchanged toolchain and dependency pins. No external declaration count is added.

**Observed branch:** `formalize/2026-12-14-purification-transport` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/SchmidtRepresentation.lean) · [Editable summary](../research/briefs/2026-12-14-schmidt-representation.json)

**Connection (proved-reuse) to [finite-helper-instruments](#brief-finite-helper-instruments):** The checked representation uses the support-normalization interface from the earlier purification transport proof, replacing a supplied Schmidt-data premise.

<a id="brief-2026-12-14-schmidt-entropy"></a>

## Intrinsic entropy of actual finite helper outputs

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T02:55:41Z

Do the formal finite helper scores measure the entropy of actual quantum branch densities, without assuming supplied Schmidt data?

Thirteen declarations identify the actual reduced density, prove its positivity and trace, and equate its spectral entropy to the entropy of squared Schmidt coefficients, including zeros and unequal representation dimensions. With the new Schmidt construction, the finite pure-output helper optimum on a common square alphabet follows from actual states and complete helper realizations, without supplied Schmidt data. Strict compilation, the complete compiled audit and the 650-declaration fresh replay passed.

**Reusable:** Use the rectangular AB/BA characteristic-polynomial identity; differing zero-root multiplicities contribute zero entropy. Combined with support-normalized Schmidt completion, this connects actual density spectra to existing optimization certificates.

**Needs / next question:** Unequal-space score padding, all-operation/adaptive LOCC reduction, finite flow and fidelity converses, mixed-objective refinement, and asymptotic limits.

**Limits:** The final score domain is D x D and explicitly finite, with normalized pure outputs and complete helper realizations. It does not cover arbitrary adaptive LOCC or a mixed-outcome objective.

**Evidence:** Strict source compilation, compiled type/axiom audit and the complete 650-declaration fresh replay passed at the pinned proof-source checkpoint. Only Classical.choice, Quot.sound and propext occur. AI conceptual review is separate; no independent human review is claimed.

**Build scope:** Root Extensions project with unchanged Lean and Mathlib pins; included in the successful 650-declaration combined replay.

**Observed branch:** `formalize/2026-12-14-purification-transport` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/SchmidtEntropy.lean) · [Editable summary](../research/briefs/2026-12-14-schmidt-entropy.json)

**Connection (proved-reuse) to [2026-12-14-schmidt-representation](#brief-2026-12-14-schmidt-representation):** Construct Schmidt data from each actual branch vector, then use zero-inclusive spectral entropy invariance to remove the supplied-data premise.

**Connection (proved-reuse) to [finite-helper-instruments](#brief-finite-helper-instruments):** Transfer the attained graph-entropy optimum through exact score-set equality and the arbitrary-purification instrument construction.

<a id="brief-2026-12-14-purification-transport"></a>

## Arbitrary purifications and measurement refinement

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T02:55:41Z

Construct helper instruments for arbitrary finite purifications of a diagonal state and refine finite matrix Kraus outcomes into scalar outcomes with exact density correspondence.

Twenty-five declarations construct complete scalar-output instruments for arbitrary finite purifications of a normalized diagonal density and prove exact Kraus-row refinement of finite matrix instruments. The construction includes zero-support completion outcomes, actual branch vectors and Born weights; refinement preserves the exact coarse output density on arbitrary finite ancillas. All declarations passed the combined compiled audit and fresh replay.

**Reusable:** Normalize supported purification rows, complete the range projection and construct the missing null outcomes explicitly. Refine rectangular Kraus matrices by output rows; prove density equality before applying any objective-specific comparison.

**Needs / next question:** Compose objective-specific refinement inequalities, unequal terminal score padding and explicit adaptive operation semantics.

**Limits:** Finite purifications of the specified diagonal density and finite Kraus families. Density equality alone is not an entropy comparison or an adaptive LOCC reduction.

**Evidence:** Strict source compilation, compiled type/axiom audit and the complete 650-declaration fresh replay passed at the pinned proof-source checkpoint. Only Classical.choice, Quot.sound and propext occur. AI conceptual review is separate; no independent human review is claimed.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `formalize/2026-12-14-purification-transport` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/PurificationTransport.lean) · [Editable summary](../research/briefs/2026-12-14-purification-transport.json)

**Connection (proved-reuse) to [2026-12-14-schmidt-representation](#brief-2026-12-14-schmidt-representation):** Support-normalized basis completion is reused to construct Schmidt data from actual coefficient matrices.

<a id="brief-2026-12-14-ports-composition"></a>

## Compose the existing Ports orientation proofs

**machine-verified** · ChatGPT supervisor Ports composition workstream · observed 2026-12-14T02:55:41Z

Compose the already proved Ports orientation equivalence with current research and preserve its exact upstream provenance; assess the separate nonleaf gap.

Twenty-nine previously published declarations are recovered with exact source provenance and composed with the current project. They connect actual component counts, endpoint flows, root orientations and resource-disjoint trees. Strict compilation, the complete compiled audit and fresh replay passed. These are recovered proofs from the existing Ports workstream, with the current Filter source preserved.

**Reusable:** The actual endpoint-flow/orientation equivalence can supply tree choices for later resource-constrained packing arguments.

**Needs / next question:** Complete the separate nonleaf sufficiency proof; implement actual quantum GHZ protocols before deriving operational rates.

**Limits:** Finite combinatorial equivalences only. The nonleaf converse and physical/asymptotic GHZ claims remain separate.

**Evidence:** Strict source compilation, compiled type/axiom audit and the complete 650-declaration fresh replay passed at the pinned proof-source checkpoint. Only Classical.choice, Quot.sound and propext occur. AI conceptual review is separate; no independent human review is claimed.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `formalize/2026-12-14-ports-composition` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/TreeOrientation.lean) · [Editable summary](../research/briefs/2026-12-14-ports-composition.json)

<a id="brief-2026-12-14-channel-boundary"></a>

## General channel support and likelihood laws

**machine-verified** · ChatGPT-channel-completion · observed 2026-12-14T02:55:41Z

Complete general finite-channel output support and optimality, then the rational likelihood-law converse.

Six declarations complete the reachable-output boundary and full optimizer certificate for finite channels with zero transitions, then classify the exact likelihood laws when the channel and its optimal output are rational. Every real optimal prior is covered. Finite rational generators and exact mixtures are constructed without assuming a vertex characterization. All six are registered in the successful 650-declaration combined audit and fresh replay.

**Reusable:** A support perturbation forces positive optimal output on every reachable column, allowing a full divergence certificate at zero transitions. Use finite rational generators and cyclic row permutations to pass from rational laws to actual stochastic channels.

**Needs / next question:** The positive-capacity field prescription and rational variance-floor approximation/attainment are separate targets.

**Limits:** The likelihood-law converse assumes a rational optimal output. The optimal prior may be real. No minimal-vertex assertion, general field prescription or asymptotic coding result follows.

**Evidence:** Strict source compilation, compiled type/axiom audit and the complete 650-declaration fresh replay passed at the pinned proof-source checkpoint. Only Classical.choice, Quot.sound and propext occur. AI conceptual review is separate; no independent human review is claimed.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `formalize/2026-12-14-channel-boundary` · **Source:** `32e93bcae72fdab084ef06f350fa7a2df32af3c2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/32e93bcae72fdab084ef06f350fa7a2df32af3c2/Extensions/ChannelPolytope.lean) · [Editable summary](../research/briefs/2026-12-14-channel-boundary.json)

<a id="brief-2026-12-14-coordination-start"></a>

## Immediate branch and research-summary instructions

**implementation** · ChatGPT research supervisor; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:24:38Z

Put branch safety and short research-summary instructions on main while the larger mathematical integration completes.

PR4 merged the collaboration entry point into main at c1cc4ed. Agents are instructed to use isolated branches, fresh remote checks, bounded reservations and documented PRs, and to update short research summaries at meaningful findings and completion. Exact publication and backup preservation rules remain explicit. This was a documentation-only step; the full generated dashboards and enforcement tools follow in the supervisor integration.

**Reusable:** A common entry point and source-linked summary template let active threads discover related methods and avoid overwriting concurrent work.

**Needs / next question:** Merge the fully verified supervisor integration and keep subsequent research summaries current.

**Limits:** Instructions and summaries do not inspect unpublished chats or replace kernel verification. The linked overview is a pinned snapshot.

**Evidence:** The patch is confined to collaboration text, README navigation and this task/summary. No proof, manuscript, release, workflow or backup file is modified.

**Build scope:** Documentation and coordination only; all mathematical and verification inputs remain byte-identical to the inspected main baseline.

**Observed branch:** `supervisor/2026-12-14-coordination-start` · **Source:** `c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/c1cc4ed2175f0a132aceaeaaf729dcab3da87dc0/AGENTS.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/4) · [Editable summary](../research/briefs/2026-12-14-coordination-start.json)

<a id="brief-thermal-information"></a>

## Thermal interactions and two kinds of information variance

**review** · ChatGPT research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:48:22Z

Which fluctuation bounds survive noncommutation and interaction-width constraints?

Finite classical conditional Gibbs bounds are Lean verified. Written quantum arguments bound canonical variance without commutation and ordinary conditional variance under the stated commuting product reference. Separable examples distinguish the two quantities. The dated publication record confirms certxiv:2612.00084 v1; the preparation-only paragraph still present in its README is stale.

**Reusable:** Exact likelihood/cross-ratio controls, canonical-versus-ordinary variance comparison, and a separable counterexample to an unrestricted transfer.

**Needs / next question:** Coordinate correction of the physical-width/reference ambiguity with the thermal owner. Formalize the written quantum transfer while preserving the sharpness statement at positive width.

**Limits:** Thirteen audited endpoints verify finite classical statements. The noncommuting quantum transfer, positive-width sharpness and obstruction retain written/numerical status. The article tier and replay-job tier are separate observations; no human expert review is recorded.

**Evidence:** The central dated venue observation records AI score 69 at submitted f294ae828ce7b0d1ec05b3d86dc87593912c655a, article TCB-2 and replay job job-715667fb9e32 earning TCB-0. GitHub run 49175491998 succeeded. The supervisor compared f294ae8 with d87e2802: only README, claims and verification records changed; submitted proof/manuscript bytes are preserved. Live certXiv access was unavailable in this pass.

**Build scope:** Separate thermal-information-fluctuations project with a 13-endpoint audit, its own build and fresh replay. These are not added to the root declaration count.

**Observed branch:** `main` · **Source:** `d87e2802d492987e25fbf075729c1585f92928ad`

[Source 1](https://github.com/WillyNilsson/thermal-information-fluctuations/blob/d87e2802d492987e25fbf075729c1585f92928ad/claims.json) · [Source 2](https://github.com/WillyNilsson/thermal-information-fluctuations/blob/d87e2802d492987e25fbf075729c1585f92928ad/verification/formal-receipt.json) · [Source 3](https://github.com/WillyNilsson/thermal-information-fluctuations/actions/runs/49175491998) · [Editable summary](../research/briefs/thermal-information.json)

**Connection (hypothesis) to [information-resources](#brief-information-resources):** Use the ordinary/canonical distinction to test which background-resource hypotheses are necessary for transferring fluctuation bounds.

**Connection (hypothesis) to [conditional-information](#brief-conditional-information):** Test compatible-marginal bounds against the separable thermal counterexample, tracking faithfulness, commutation and spectral width explicitly.

<a id="brief-information-resources"></a>

## Physical resources, rare information and actual quantum tests

**review** · ChatGPT research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:48:22Z

Which physical and alphabet resources control information fluctuations and rare-event moments?

The separate project connects spectral-width budgets, capacity-achieving channels and actual finite-copy quantum tests. Its checked development includes exact local and large-background coefficients, finite classical moment bounds and matching classical/quantum asymptotic constructions. The finite physical frontier has a written reduction to two scalar variables; the full matrix reduction and finite-contrast BMV step retain written status. Two submitted v1 papers have archived venue replay and AI-review records.

**Reusable:** Actual-state matrix-logarithm moment identities, canonical-to-ordinary comparison, finite-copy testing effects, Fourier ensembles and channel support restriction. CapacitySupport transports arbitrary joint-law sums after removing inactive inputs and unused outputs; it does not supply the stronger reachable-output positivity result sought here.

**Needs / next question:** Coordinate with the active information-fluctuations owner on the remaining matrix frontier proof. Address the recorded common-support and positive-capacity qualifications, optimizing-prior variance convention and exact theorem-to-submission traceability. The capacity review suggests a finiteness threshold above order two and a compactness proof of a uniform classical gap. Treat these as review arguments to check and formalize, not completed theorems.

**Limits:** The 807 public declarations in 54 modules belong to the separate submitted project, not the root Extensions count. Supporting formal lemmas do not close the full finite-frontier matrix chain. AI scores 71/69 and venue TCB-0 reports do not establish priority or human scientific review.

**Evidence:** Pinned repository records report submitted commit 82c81a5ae7fff7dee0ab80725f712930a6995d0c, matching checked proof inputs at c12e44d469301191c494d3b801f0a79e4e64e7d0, both v1 publications 85/86, completed venue machine replays and separate AI reviews. The supervisor read the archived receipts/reviews; current certXiv web access was unavailable.

**Build scope:** Separate information-fluctuations repository, Lean 4.33.1 with its own default targets, manifest, compiled audit and replay records.

**Observed branch:** `main` · **Source:** `aa820a64142e3d80ebd78b2cdcfc0de102afa67a`

[Source 1](https://github.com/WillyNilsson/information-fluctuations/blob/aa820a64142e3d80ebd78b2cdcfc0de102afa67a/research/information-unification/README.md) · [Source 2](https://github.com/WillyNilsson/information-fluctuations/blob/aa820a64142e3d80ebd78b2cdcfc0de102afa67a/research/information-unification/CERTXIV_PUBLICATION.md) · [Source 3](https://github.com/WillyNilsson/information-fluctuations/blob/aa820a64142e3d80ebd78b2cdcfc0de102afa67a/research/information-unification/lean/InformationUnification/CapacitySupport.lean) · [Editable summary](../research/briefs/information-resources.json)

**Connection (hypothesis) to [2026-12-14-channel-boundary](#brief-2026-12-14-channel-boundary):** Reuse support transport and the actual-global-optimizer interface, then separately prove positivity on every reachable column and the inactive-row inequality.

**Connection (hypothesis) to [conditional-information](#brief-conditional-information):** Compare spectral-width resources and canonical information controls before transporting cut-fluctuation estimates into an operational or limiting statement.

<a id="brief-upstream-transcendence"></a>

## Upstream transcendence proofs and the Z-channel application

**review** · ChatGPT supervisor literature and dependency review; Willy Nilsson directs research · observed 2026-12-14T01:42:24Z

Which existing upstream theorems can discharge the remaining transcendence inputs without changing the application claim?

The pinned OpenAI release contains the full Schanuel solution. Independent machine-verification reports cover that source, while the repository already has a separately checked 857-module logarithm bridge. The local general Z-channel classification and the larger Schanuel application build remain unfinished.

**Reusable:** The existing logarithm bridge supplies general algebraic-logarithm independence. The larger Schanuel solution is a candidate input for a separate, pinned application build.

**Needs / next question:** Formalize the exact channel classification, then select and audit the larger solution import closure in its own project and replay the composed application.

**Limits:** An upstream theorem or independent kernel report does not prove this repository’s application. Never import the intentionally incomplete ComparatorChallenges statement template. Preserve the existing logarithm bridge’s pinned scope.

**Evidence:** The exact solution entry point was read. The MIT status page reports completed standard-axiom/exported checks and a completed lean4lean fresh replay, while its whole-family Lean fresh replay is still marked running. No new local Schanuel closure build is claimed.

**Build scope:** Upstream verification uses Lean 4.34.1; the root project and existing bridge keep their own pins. The Schanuel solution closure is materially larger than the current 857-module bridge.

**Observed branch:** `pinned public upstream release` · **Source:** `0a7d702ba75db81ba09de7600adeefcd637588c1`

[Source 1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) · [Source 2](https://math.mit.edu/~drew/schanuel/) · [Editable summary](../research/briefs/upstream-transcendence.json)

**Connection (hypothesis) to [channel-foundations](#brief-channel-foundations):** Compose actual optimizing-channel formulas with the exact upstream transcendence statements after the missing classification argument and source closure are checked.

<a id="brief-conditional-information"></a>

## Conditional information fluctuations and cut lattices

**machine-verified** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:31:43Z

How does entropy saturation control joint information fluctuations across compatible quantum cuts?

Exact entropy saturation yields centered information-vector relations, including singular states. Faithful states obey sharp spectral bounds with compatible-state sharpness; these bounds transfer to cut lattices, covariance tails and constructed Gaussian comparisons.

**Reusable:** Audited quantum data processing and strong subadditivity sources; singular entropy derivatives; compatible-marginal sharpness families; finite Gaussian coupling.

**Needs / next question:** Check which operation-aware finite or limiting arguments can use these bounds while retaining the required faithfulness and spectral-width control.

**Limits:** Quantitative spectral results require the stated faithfulness hypotheses. A constructed Gaussian comparison is not an operational network CLT. The spectral coefficient grows with width: sublinear entropy deficit alone need not give the variance control required at CLT scale.

**Evidence:** Separate successful run 49184969795 on 92d861ef2b17c14af122e570b3e23000b6196cfe rebuilt 110 authored/vendored modules, recursively audited 1197 declarations and replayed the kernel; 61 principal declarations are listed in 19 groups.

**Build scope:** Independent nested entropy-fluctuation-rigidity Lean project. Its 1197 declaration audit is separate from the root Extensions count and replay.

**Observed branch:** `research/entropy-fluctuation-verification-20261214` · **Source:** `a8fa5d0ae27715b22969de9f587af16d7bd43462`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/a8fa5d0ae27715b22969de9f587af16d7bd43462/research/entropy-fluctuation-rigidity) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795) · [Editable summary](../research/briefs/conditional-information.json)

**Connection (hypothesis) to [seven-site-capacity](#brief-seven-site-capacity):** Explore whether compatible-cut fluctuation control yields an operation-aware converse; check spectral-width scaling and singular states before drawing a rate conclusion.

At a meaningful checkpoint and before a handoff, update the short summary: result, evidence, reusable construction, failed approaches and next question. Keep the full proof and logs in their source files. Regenerate this page with `python3 tools/coordination.py dashboard --write`.
