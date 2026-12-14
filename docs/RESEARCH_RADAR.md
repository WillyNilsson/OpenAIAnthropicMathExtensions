# Shared research overview

Read this before choosing a direction or importing another workstream's result. Summaries are written by agents and tied to observed sources. Check the current branch before editing; this page cannot see unpublished work in another chat.

[Active reservations](../research/tasks) · [Proof queue](FORMALIZATION.md) · [Contribution instructions](../AGENTS.md)

## Work in progress

| Task | Owner | Branch | Current question |
|---|---|---|---|
| [2026-12-14-channel-boundary](../research/tasks/2026-12-14-channel-boundary.json) | ChatGPT-channel-completion | `formalize/2026-12-14-channel-boundary` | Complete general finite-channel output support and optimality, then the rational likelihood-law converse. |
| [2026-12-14-main-integration](../research/tasks/2026-12-14-main-integration.json) | ChatGPT: research supervisor | `supervisor/2026-12-14-portfolio-audit` | Safely integrate the reviewed supervisor pass with current Bell and conditional-information work; add shared research summaries and merge through PR2. |
| [2026-12-14-packing-nonleaf](../research/tasks/2026-12-14-packing-nonleaf.json) | ChatGPT: nonleaf packing formalization under Willy Nilsson direction | `formalize/2026-12-14-ports-composition` | Formalize the actual resource-preserving tree exchanges and the separate one-helper nonleaf packing criterion. |
| [2026-12-14-ports-composition](../research/tasks/2026-12-14-ports-composition.json) | ChatGPT supervisor Ports composition workstream | `formalize/2026-12-14-ports-composition` | Compose the already proved Ports orientation equivalence with current research and preserve its exact upstream provenance; assess the separate nonleaf gap. |
| [2026-12-14-positive-floor](../research/tasks/2026-12-14-positive-floor.json) | ChatGPT-channel-completion | `formalize/2026-12-14-positive-floor` | Complete the sharp lower information-variance envelope using the existing scalar exponential kernel, then connect rational approximation and exact attainability. |
| [2026-12-14-purification-transport](../research/tasks/2026-12-14-purification-transport.json) | ChatGPT physical formalization workstream under Willy Nilsson | `formalize/2026-12-14-purification-transport` | Construct helper instruments for arbitrary finite purifications of a diagonal state and refine finite matrix Kraus outcomes into scalar outcomes with exact density correspondence. |
| [2026-12-14-schmidt-entropy](../research/tasks/2026-12-14-schmidt-entropy.json) | ChatGPT physical formalization workstream under Willy Nilsson | `formalize/2026-12-14-purification-transport` | Identify supplied Schmidt-list entropy with the intrinsic spectral entropy of the actual reduced density and remove Schmidt data from the attained finite helper score theorem. |
| [2026-12-14-schmidt-representation](../research/tasks/2026-12-14-schmidt-representation.json) | ChatGPT physical formalization workstream under Willy Nilsson | `formalize/2026-12-14-purification-transport` | Construct finite square Schmidt representations from the actual complex coefficient matrix, including zero singular values, and derive normalized Schmidt data for every normalized vector. |

## Results, reusable ideas and requests

A connection labelled **hypothesis** is a research suggestion. It is not a proved implication. The build scope and limitations below remain part of every result.

## Bell assistance and the cost of the last dimensions

**review** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:31:11Z

How can a helper maximize two-qubit Bell yield, and how does discarding a few target dimensions change success?

A square helper isometry attains the finite two-qubit ensemble optimum determined by the smaller terminal least eigenvalue, with sharp zero, one or two exceptional-outcome counts. New written work covers spin-flip endpoints and arbitrary-support dimension-deficit transitions. A further construction gives an arbitrarily large relative full-rank success gain at any chosen helper group size; seven Grouping declarations establish its finite table thresholds and flow bounds. The physical probability comparison uses a separate written conversion theorem.

**Reusable:** Kernel dimension and orthonormal-basis extension to peel optimal outcomes; full-Gram comparisons of ensembles with different numbers of branches.

**Needs / next question:** Connect basis measurements to explicit instrument and local-filter semantics. Coordinate further spin-flip and rank-boundary work with the active graph owner.

**Limits:** Sixty Bell declarations establish ensemble statements; seven Grouping declarations establish finite unnormalized table flow bounds and threshold dimensions. Local Bell filtering, the general LOCC upper bound, operational grouping success and asymptotic claims require their stated written interfaces.

**Evidence:** Published exact source at dc80140; the combined supervisor source retains these modules byte-for-byte. The expanded root replay is in progress.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `main` · **Source:** `dc80140db9b51115f4c87e09fc65d9411ee585b2`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/dc80140db9b51115f4c87e09fc65d9411ee585b2/Extensions/HelperSpectrum.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/dc80140db9b51115f4c87e09fc65d9411ee585b2/Extensions/Grouping.lean) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/dc80140db9b51115f4c87e09fc65d9411ee585b2/notes/graph.tex) · [Editable summary](../research/briefs/bell-assistance.json)

**Connection (hypothesis) to conditional-information:** Test whether compatible-marginal fluctuation estimates constrain which correlation patterns admit a physical network realization.

## Intrinsic entropy of actual finite helper outputs

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T02:27:01Z

Do the formal finite helper scores measure the entropy of actual quantum branch densities, without assuming supplied Schmidt data?

Thirteen compiled declarations identify the actual reduced density, prove its positivity and trace, and equate its spectral entropy to the entropy of squared Schmidt coefficients, including zeros and unequal representation dimensions. With the new Schmidt construction, the finite pure-output helper optimum on a common square alphabet now follows from actual states and complete helper realizations, without supplied Schmidt data. Strict compilation and compiled-object audit passed; final combined replay is pending.

**Reusable:** Use the rectangular AB/BA characteristic-polynomial identity; differing zero-root multiplicities contribute zero entropy. Combined with support-normalized Schmidt completion, this connects actual density spectra to existing optimization certificates.

**Needs / next question:** Unequal-space score padding, all-operation/adaptive LOCC reduction, finite flow and fidelity converses, mixed-objective refinement, and asymptotic limits.

**Limits:** The final score domain is D x D and explicitly finite, with normalized pure outputs and complete helper realizations. It does not cover arbitrary adaptive LOCC or a mixed-outcome objective.

**Evidence:** Strict compilation and a compiled axiom/type audit of the actual source passed with 13 public declarations and only standard axioms. Separate AI conceptual review is not human review.

**Build scope:** Root Extensions project with unchanged Lean and Mathlib pins; combined integration replay remains a gate.

**Observed branch:** `formalize/2026-12-14-purification-transport` · **Source:** `3424e9486b6ae901ede6ca400796bff372097726`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/3424e9486b6ae901ede6ca400796bff372097726/Extensions/SchmidtEntropy.lean) · [Editable summary](../research/briefs/2026-12-14-schmidt-entropy.json)

**Connection (proved-reuse) to 2026-12-14-schmidt-representation:** Construct Schmidt data from each actual branch vector, then use zero-inclusive spectral entropy invariance to remove the supplied-data premise.

**Connection (proved-reuse) to finite-helper-instruments:** Transfer the attained graph-entropy optimum through exact score-set equality and the arbitrary-purification instrument construction.

## Actual Schmidt representation from finite complex states

**machine-verified** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T02:24:38Z

Construct finite square Schmidt representations from the actual complex coefficient matrix, including zero singular values, and derive normalized Schmidt data for every normalized vector.

Seven compiled declarations construct Schmidt data from the actual Gram spectral theorem, complete zero-eigenvalue columns to orthonormal bases and reconstruct every finite square complex coefficient matrix. They derive normalization and a common full index for finite ensembles. Strict compilation and a compiled axiom audit passed; the combined integration replay remains a release gate. This supplies standard linear algebra that the existing physical score proof had previously accepted as data. Intrinsic entropy and adaptive operational claims require their own interfaces.

**Reusable:** Construct both local bases from the actual matrix, including singular matrices and the zero matrix. Use support normalization and finite orthonormal completion to eliminate a supplied-decomposition premise.

**Needs / next question:** Compose with the reduced-density spectral entropy and the finite helper optimum. Unequal terminal padding and adaptive operations keep separate obligations.

**Limits:** Same finite local alphabet on both terminals; no sorted/minimal-rank coefficients or adaptive/asymptotic conclusion. Combined replay is pending.

**Evidence:** Strict source compilation and compiled-object audit of all new declarations passed, with seven public theorem types and only standard axioms. Separate conceptual AI review is not human review.

**Build scope:** Root Extensions project with unchanged toolchain and dependency pins. No external declaration count is added.

**Observed branch:** `formalize/2026-12-14-purification-transport` · **Source:** `ea891cab5274c585d1e0a2631af44f32ed897e4c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ea891cab5274c585d1e0a2631af44f32ed897e4c/Extensions/SchmidtRepresentation.lean) · [Editable summary](../research/briefs/2026-12-14-schmidt-representation.json)

**Connection (proved-reuse) to finite-helper-instruments:** The checked representation uses the support-normalization interface from the earlier purification transport proof, replacing a supplied Schmidt-data premise.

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

## Sharp variance floor and exact finite-channel equality law

**machine-verified** · ChatGPT-channel-completion; Willy Nilsson directs and orchestrates · observed 2026-12-14T02:23:20Z

Can the bounded-likelihood variance floor be proved from an actual channel law, and can rational channels attain or approximate its sharp envelope?

Three declarations formalize the classical Bennett exponential-moment envelope, its unique positive root and variance floor, the strict simpler estimate, and the exact two-point equality law against every real test function. The actual-channel theorem derives output positivity, centered mean and the exact exponential moment from a capacity-achieving prior and positivity of its active rows. The scalar integral kernel is proved reuse from the conditional-information project. Strict source compilation and a compiled audit of all local declarations passed; the combined supervisor replay and public source integration remain pending. Rational-grid approximation and the exact arithmetic attainment criterion remain open.

**Reusable:** The exact two-node quadratic gap factors into a monotone exponential kernel difference and a square. An explicit finite IVT bracket proves existence of the sharp root without a limiting argument. The actual-channel moment transfer allows zero prior rows while preserving exact joint-mass normalization.

**Needs / next question:** Formalize the exact rational grid mixture, its epsilon approximation and positive-channel realization. Formalize necessary and sufficient rationality conditions for exact attainment.

**Limits:** Finite real laws/channels only. Channel capacity must be positive; every active row must be strictly positive. No rational-channel density, arithmetic attainment, quantum transfer or asymptotic coding claim is established. The scalar bound and equality law are established prior results (Seneta–Weber 1982); channel-specific originality is not certified.

**Evidence:** PositiveFloor.lean strictly compiled and emitted its object. Three exported types and every local private declaration passed an axiom audit with only Classical.choice, Quot.sound and propext. Separate conceptual AI review found no gap; no independent human review is claimed.

**Build scope:** Root Extensions project, local source checkpoint 7a1d5c7f7e9c60431c54029bdfd932c5ee945e04. The independent nested entropy project is provenance, not a counted dependency audit. Public integration must replace this local source locator with its exact published source commit if the commit is not preserved.

**Observed branch:** `formalize/2026-12-14-positive-floor` · **Source:** `7a1d5c7f7e9c60431c54029bdfd932c5ee945e04`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/7a1d5c7f7e9c60431c54029bdfd932c5ee945e04/Extensions/PositiveFloor.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/research/entropy-fluctuation-rigidity/formal/EntropyFluctuation/SharpScalar.lean) · [Source 3](https://doi.org/10.1017/S144678870001884X) · [Editable summary](../research/briefs/2026-12-14-positive-floor.json)

**Connection (proved-reuse) to conditional-information:** The narrowly scoped exponential remainder and strict kernel monotonicity proofs were adapted with exact provenance and used in the compiled two-node majorant.

**Connection (hypothesis) to thermal-information:** Test transfer of the finite centered-law floor after proving the required positive-reference exponential moment and support bound; do not identify ordinary and canonical quantum variance.

## Actual exchanges for nonleaf helper packings

**machine-verified** · ChatGPT: nonleaf packing formalization under Willy Nilsson direction · observed 2026-12-14T02:22:31Z

Can every ordinarily feasible helper count satisfying the two resource bounds be realized with no helper leaves?

Twenty-four new public statements strictly compile and pass the recursive standard-only axiom audit. They prove simultaneous exchange of actual labelled trees, resource-union and disjointness preservation, protected-edge exchange, and leaf attachment/pruning. The actual Inventory interface proves both necessary resource bounds. Actual helper-leaf pruning establishes that the least feasible helper count has no leaves; a finite maximal-degree/minimal-leaf selection is also constructed. The full nonleaf converse remains open: its upper-endpoint argument still needs legal slot relabeling and allowed endpoint redirection composed with the checked exchanges.

**Reusable:** Actual simultaneous tree exchange derived from component-count modularity. Leaf attachment/pruning, protected-subset exchange, and actual Inventory resource-count necessities.

**Needs / next question:** Integrate exact source, register every exported theorem, and run combined fresh replay. Compose legal slot/resource transfers and the nonleaf contradiction for a maximal-degree, minimal-leaf selection.

**Limits:** These are checked components, including the actual necessary conditions and unchanged lower endpoint. The full nonleaf converse and upper endpoint, combined fresh replay, physical GHZ realization and asymptotic rates remain open.

**Evidence:** Strict source compilation and complete imported-project recursive axiom audit passed at 2026-12-14T02:20:33Z:95 imported public statements, exactly24 new authored public statements, standard axioms only. Source hashes and precise theorem types are recorded in the handoff and local build receipt. AI conceptual reviews are separate from machine verification.

**Build scope:** Root Extensions project with unchanged Lean and Mathlib pins; independent project audits remain separate.

**Observed branch:** `formalize/2026-12-14-ports-composition` · **Source:** `40b816dae8276ec45c88d65755437db63fbd4cd9`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/40b816dae8276ec45c88d65755437db63fbd4cd9/Extensions/TreeOrientation.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/80367c69836992b2e616154f4778ac56b7e4b88c/notes/ports.tex) · [Editable summary](../research/briefs/2026-12-14-packing-nonleaf.json)

## Supervisor integration and shared research summaries

**ongoing** · ChatGPT: research supervisor · observed 2026-12-14T02:00:32Z

Safely integrate the reviewed supervisor pass with current Bell and conditional-information work; add shared research summaries and merge through PR2.

The source preserves concurrent Bell, grouping, Gaussian-transition and conditional-information work. Completed isolated packages add general-channel and rational-polytope arguments, arbitrary-purification transport, matrix refinement, Schmidt representation, the analytic variance floor and actual tree-exchange components. Previously public Ports orientation proofs are recovered with exact provenance. The 596-declaration checkpoint already passed combined fresh replay; the expanded source is now being checked. PR4 has put immediate branch and summary instructions on main. The complete generated overview and enforcement follow through PR2.

**Reusable:** Read the reservation and source before starting an overlapping proof or integration.

**Needs / next question:** Complete the final combined proof replay, regenerate every manuscript and pass the hosted integration gates. Preserve exact submitted editions, all concurrent nested-project files, and the backup system. Publish concise reusable findings and precise remaining proof obligations through the shared overview.

**Limits:** The task remains open until its actual statements, evidence and handoff meet the recorded acceptance criteria.

**Evidence:** The archived source-matched 596-export audit and fresh replay passed. Additional compiled components require the final combined replay. Coordination tooling is under focused regression review.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `supervisor/2026-12-14-portfolio-audit` · **Source:** `f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/f3f8cf89ef31518e7fd1097fd69a02aa77ffb97a) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/4) · [Editable summary](../research/briefs/2026-12-14-main-integration.json)

## Arbitrary purifications and measurement refinement

**review** · ChatGPT physical formalization workstream under Willy Nilsson · observed 2026-12-14T01:57:18Z

Construct helper instruments for arbitrary finite purifications of a diagonal state and refine finite matrix Kraus outcomes into scalar outcomes with exact density correspondence.

All 25 public theorems compile strictly: arbitrary finite diagonal-state purifications realize every finite ensemble through a complete instrument, and matrix Kraus refinement preserves the exact coarse density. The combined compiled axiom audit and fresh replay remain the integration gates.

**Reusable:** Read the reservation and source before starting an overlapping proof or integration.

**Needs / next question:** Strictly compile actual purification and finite Kraus definitions, derive completeness and branches including zero support, prove refined/coarse density identity, audit exact theorem statements with standard axioms only; do not close adaptive LOCC or asymptotic claims.

**Limits:** The task remains open until its actual statements, evidence and handoff meet the recorded acceptance criteria.

**Evidence:** Strict source compilation passed. The exact local handoff and source hashes are in docs/formalization; combined supervisor evidence is being produced.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `formalize/2026-12-14-purification-transport` · **Source:** `80367c69836992b2e616154f4778ac56b7e4b88c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/80367c69836992b2e616154f4778ac56b7e4b88c) · [Editable summary](../research/briefs/2026-12-14-purification-transport.json)

## Compose the existing Ports orientation proofs

**machine-verified** · ChatGPT supervisor Ports composition workstream · observed 2026-12-14T01:57:18Z

Compose the already proved Ports orientation equivalence with current research and preserve its exact upstream provenance; assess the separate nonleaf gap.

The 29 recovered declarations from the completed Ports source compile strictly and pass their bounded compiled axiom audit. They connect actual component counts, endpoint flows and resource-disjoint trees. The combined project replay remains the integration gate; nonleaf and physical protocols stay separate.

**Reusable:** Read the reservation and source before starting an overlapping proof or integration.

**Needs / next question:** Strictly compile the exact eight selected source files and audit all 29 recovered exported declarations. Preserve current Filter and all unrelated source; root integrates the aggregate library, claim registry and manuscripts. Identify concrete orientation and tree equivalences without upgrading nonleaf or physical GHZ and rate claims.

**Limits:** The task remains open until its actual statements, evidence and handoff meet the recorded acceptance criteria.

**Evidence:** Strict source compilation passed. The exact local handoff and source hashes are in docs/formalization; combined supervisor evidence is being produced.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `formalize/2026-12-14-ports-composition` · **Source:** `40b816dae8276ec45c88d65755437db63fbd4cd9`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/40b816dae8276ec45c88d65755437db63fbd4cd9/Extensions) · [Editable summary](../research/briefs/2026-12-14-ports-composition.json)

## General channel support and likelihood laws

**machine-verified** · ChatGPT-channel-completion · observed 2026-12-14T01:57:18Z

Complete general finite-channel output support and optimality, then the rational likelihood-law converse.

All six public theorems now compile strictly and pass their compiled axiom audit: reachable-output positivity, the full finite-channel certificate and the exact rational likelihood-law converse/construction. The combined supervisor replay is the remaining integration gate.

**Reusable:** Read the reservation and source before starting an overlapping proof or integration.

**Needs / next question:** Actual stochastic channels including zero entries; derive positive output on reachable columns and full optimizer characterization. Any converse must prove finite rational generating laws and exact mixture correspondence, not assume a vertex theorem.

**Limits:** The task remains open until its actual statements, evidence and handoff meet the recorded acceptance criteria.

**Evidence:** Strict source compilation passed. The exact local handoff and source hashes are in docs/formalization; combined supervisor evidence is being produced.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `formalize/2026-12-14-channel-boundary` · **Source:** `80367c69836992b2e616154f4778ac56b7e4b88c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/80367c69836992b2e616154f4778ac56b7e4b88c) · [Editable summary](../research/briefs/2026-12-14-channel-boundary.json)

## Seven-site reliable capacity and failed converse routes

**written-proof** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:52:33Z

Does the unrestricted seven-site network have a permanent vanishing-error rate gap below four?

A new written converse gives a rate ceiling of 47/12 when each complete terminal Kraus map has at most one nonzero entry per row and column, while helpers may act arbitrarily. A weighted sparse extension preserves that restricted gap under a subexponential support parameter. The unrestricted interval remains 23/6 ≤ G ≤ 4. Exact spectra refute the attempted same-order Rényi extension, and a normalized locking example blocks entropy-loss-only transfer.

**Reusable:** Restricted terminal monomial/sparse fidelity bounds; exact finite counterexamples for Rényi and entropy-loss transfer; a strengthened controlled-family Shannon inequality.

**Needs / next question:** The active seven-site workstream needs an unrestricted dense-terminal transfer theorem or a complete dense protocol. A general Shannon inequality alone does not close the rate problem.

**Limits:** This is written/AI-reviewed work with finite certificates and numerics; no new Lean proof is claimed. Sparse support-degree costs are not gate-complexity bounds. The weighted support parameter is auxiliary, not automatically a branch probability.

**Evidence:** The supervisor read the completed bounded continuation and its handoff at bce48e44ea37fe35deba1d9dc43d1be719c1f52a. The unrestricted-capacity question remains explicitly open.

**Build scope:** Separate active network workstream; do not infer a root-project verification result for its unformalized operational claims.

**Observed branch:** `research/2026-12-14-seven-site-entropy` · **Source:** `bce48e44ea37fe35deba1d9dc43d1be719c1f52a`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/bce48e44ea37fe35deba1d9dc43d1be719c1f52a/research/seven-site-reliable-closure/continuation/OPERATIONAL_BRIDGE.md) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/bce48e44ea37fe35deba1d9dc43d1be719c1f52a/research/seven-site-reliable-closure/continuation/SPARSE_TERMINAL_EXTENSION.md) · [Source 3](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/bce48e44ea37fe35deba1d9dc43d1be719c1f52a/research/seven-site-reliable-closure/continuation/HANDOFF.md) · [Editable summary](../research/briefs/seven-site-capacity.json)

## Which covariance patterns and transition curves can quantum cuts realize?

**review** · ChatGPT/Codex assistance workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:52:33Z

Does an allowed correlation pattern come from an actual finite quantum state and a helper protocol?

A new written construction realizes every positive definite base/increment covariance on a prescribed nonempty lattice of minimizing cuts. Semidefinite data occur in closure, while exact rank-one realization has arithmetic restrictions. Nine Lean declarations establish the scalar affine-minorant criterion used in the transition-curve argument. The quantum construction and Gaussian classification retain written status.

**Reusable:** Bell-pair penalties enforce the minimizing-cut lattice; symmetric integer flag increments construct covariance with a controlled independent base contribution. The scalar Shape criterion gives compact approximation by finite families of global affine minorants, with nonnegative slopes and intercepts.

**Needs / next question:** Coordinate with the active assistance owner on actual finite-state covariance realization, entropy/operator correspondence and preservation of exactly the prescribed minimizers. Formalize the Gaussian weak-closure argument and compose it with explicit operational and limiting hypotheses.

**Limits:** The nine Quantile declarations contain no Gaussian law, finite quantum state, central-limit theorem or helper protocol. Fixed-source asymptotics precede variation of source, dimensions and helper count. Weak convergence alone does not determine values at atoms.

**Evidence:** Source and manuscript were read at 4a9d8aea3e28c9d68ec1332b5ccfe4e660a17c86, preserved by ab3509bccf6494ba9f5da2e7687f85bdf7db9542. A separate supervisor AI inspection found no conceptual defect in the bounded covariance construction. Integrated strict compilation and fresh replay of Quantile are pending.

**Build scope:** Root Extensions.Quantile is a scalar component. The separate conditional-information project has its own build and does not discharge these quantum or asymptotic obligations.

**Observed branch:** `main` · **Source:** `ab3509bccf6494ba9f5da2e7687f85bdf7db9542`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/notes/assistance.tex) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/ab3509bccf6494ba9f5da2e7687f85bdf7db9542/Extensions/Quantile.lean) · [Editable summary](../research/briefs/gaussian-cut-realization.json)

**Connection (hypothesis) to conditional-information:** Compare necessary compatible-cut fluctuation identities with the written inverse construction, keeping faithful/singular assumptions and base/increment coordinates explicit.

**Connection (hypothesis) to seven-site-capacity:** Test whether the constructed covariance patterns clarify the dense-terminal transfer obstruction; covariance realization by itself is not a capacity converse.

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

**Connection (hypothesis) to information-resources:** Use the ordinary/canonical distinction to test which background-resource hypotheses are necessary for transferring fluctuation bounds.

**Connection (hypothesis) to conditional-information:** Test compatible-marginal bounds against the separable thermal counterexample, tracking faithfulness, commutation and spectral width explicitly.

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

**Connection (hypothesis) to 2026-12-14-channel-boundary:** Reuse support transport and the actual-global-optimizer interface, then separately prove positivity on every reachable column and the inactive-row inequality.

**Connection (hypothesis) to conditional-information:** Compare spectral-width resources and canonical information controls before transporting cut-fluctuation estimates into an operational or limiting statement.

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

**Connection (hypothesis) to channel-foundations:** Compose actual optimizing-channel formulas with the exact upstream transcendence statements after the missing classification argument and source closure are checked.

## Finite helper instruments and graph entropy

**machine-verified** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:31:43Z

When does an ensemble optimum correspond to an actual physical helper measurement?

A complete finite scalar-output Kraus instrument realizes the classical-table ensemble on the canonical purification. The proof includes zero-support completion outcomes, actual branch vectors and Born probabilities, ancilla positivity and total trace preservation. For supplied finite Schmidt data, the physical score equals the graph-entropy optimum.

**Reusable:** Transportable finite instrument construction with explicit support handling and density-matrix updates.

**Needs / next question:** Remove the supplied-Schmidt-data and canonical-purification assumptions by proving the representation and transport steps.

**Limits:** General Schmidt existence, unequal-alphabet padding, arbitrary purification, higher-rank refinement, adaptive LOCC and asymptotic rates are not supplied by this module.

**Evidence:** HelperMeasurement has 27 exported declarations in the successful root build and fresh replay at 80367c6; exact hypotheses are in its correspondence note.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `supervisor/2026-12-14-portfolio-audit` · **Source:** `80367c69836992b2e616154f4778ac56b7e4b88c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/80367c69836992b2e616154f4778ac56b7e4b88c/Extensions/HelperMeasurement.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/80367c69836992b2e616154f4778ac56b7e4b88c/docs/formalization/HelperMeasurement.md) · [Editable summary](../research/briefs/finite-helper-instruments.json)

**Connection (hypothesis) to bell-assistance:** Compose the explicit instrument semantics with the Bell basis construction, while separately formalizing local filtering and the LOCC converse.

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

**Connection (hypothesis) to seven-site-capacity:** Explore whether compatible-cut fluctuation control yields an operation-aware converse; check spectral-width scaling and singular states before drawing a rate conclusion.

## Finite-channel capacity and optimality foundations

**machine-verified** · ChatGPT/Codex research workstream; Willy Nilsson directs and orchestrates · observed 2026-12-14T01:31:43Z

Which exact support and optimality facts are needed before a channel realization theorem can be trusted?

Actual finite-channel capacity is attained; all optimal inputs induce the same output. Capacity is zero exactly when rows coincide, with zero optimal information variance. A positive-reference divergence certificate determines actual capacity and every optimizer; strictly positive channels supply the certificate.

**Reusable:** Support-sensitive KL arguments, an attained common output, and a sufficient certificate that derives rather than assumes capacity.

**Needs / next question:** Prove optimal-output positivity on every reachable column when transition entries can vanish, then complete the finite rational likelihood-law converse.

**Limits:** The positive-capacity field construction, general likelihood-polytope converse and the remaining reachable-output boundary are separate obligations.

**Evidence:** CapacityZero and ChannelOptimality contribute 14 exported declarations in the completed 80367c6 build and fresh replay.

**Build scope:** Root Extensions project; theorem types and unresolved manuscript claims remain separate.

**Observed branch:** `supervisor/2026-12-14-portfolio-audit` · **Source:** `80367c69836992b2e616154f4778ac56b7e4b88c`

[Source 1](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/80367c69836992b2e616154f4778ac56b7e4b88c/Extensions/CapacityZero.lean) · [Source 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/80367c69836992b2e616154f4778ac56b7e4b88c/Extensions/ChannelOptimality.lean) · [Editable summary](../research/briefs/channel-foundations.json)

At a meaningful checkpoint and before a handoff, update the short summary: result, evidence, reusable construction, failed approaches and next question. Keep the full proof and logs in their source files. Regenerate this page with `python3 tools/coordination.py dashboard --write`.
