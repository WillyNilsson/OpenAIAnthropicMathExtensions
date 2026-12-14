# Verified four-laboratory polynomial-dimension handoff

## Outcome and exact source

The real-label upper construction and its actual quantum-state composition
are complete for the stated scope. The final theorem
`Extensions.ObservationFourLabPolynomial.exists_fourLab_polynomial_separation`
has only n >= 1 and k >= 3 as mathematical premises. It selects the actual
full-rank code and positive normalized finite real labels internally.

- Proof source: `e215e5e7b592105079254634c57e9bf46d420b02`.
- Proof tree: `3c2e17985727a9b439cad62596484ad2f5a73d3e`.
- Base evidence head: `08f9402f9e7ddcdc691978c0353fa164b61276c7` (PR24).
- Branch: `formalize/2026-12-14-four-lab-labelsize`.
- Review: [PR26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26), stacked on PR24.

An evidence-only child registers these completed checks without changing
any mathematical source or verification input. Use the proof-source hash
above for the scientific claim; the evidence child is a separate record.

## Verified mathematical scope

Uniformly for k >= 3 and 0 < delta <= 1/4, the exact labels have negative
mass <= delta, signed moments zero from 2 through k, nonzero next moment,
and k <= card(L) <= 131072*k^3/delta^2. The coefficient estimates, Picard
existence, strict next-moment sign, integer multiplicities, normalization,
mass and cardinality are all proved inside the construction.

For d = 2^n, the same actual source pair has PSD/trace-one states, global
unitary equivalence and equal spectra, every proper reduction in common,
C-only persistent-Haar equality through k, and four-frame inequality at k+1
with an invariant Hermitian witness. The actual high finite local protocol
achieves at least 1-d^-2; an actual low reset protocol achieves exactly 1/d;
every CP/TP/completely-PPT-preserving channel on BD | A(label,C) has low
fidelity at most (1+(81/128)^n)/d+d^-2. The helper dimensions satisfy
**dim(D)=d^8** and **dim(C)<=131072*k^3*d^12** as natural-number statements.

These inequalities are the manuscript's original statements for n >= 1.
They imply a strict numerical fidelity gap for n >= 2. At n = 1 their coarse
upper bound alone is insufficient for a strict-gap conclusion. The observer's
unknown basis is held fixed across preparations; known-source conversion
is a separate experiment. See `CLAIM_MAP.md` for the exact type/claim mapping.

## Actual checking evidence

| Check | Local result | Separate GitHub result |
| --- | --- | --- |
| Strict source rebuild and declaration audit | 71 stages, all exit 0; 262.594 s total | 71 stages, all exit 0; 228.747 s total |
| Fresh imported-proof kernel replay | Exit 0; 803.442 s | Exit 0; 620.477 s |
| Direct ConstantInfo-body audit | Exit 0; 155.842 s | Exit 0; 126.922 s |
| Exact source-input inventory | 75 recorded inputs bound to the proof commit | All 75 identical to local/frozen source |
| Public theorem inventory | 997 records in the combined inherited/new closure | Records and JSON bytes identical |
| Raw reachable proof graph | 61,264 declarations; three standard axioms | Identical summary |

The environment audit inspects 2,299 module-declaration records. There are
2,297 distinct raw roots: `ObservationLabelGrid.coefficient.eq_1` and
`ObservationRealLabelConditions.signedMoment.eq_1` each appear in two module
metadata lists. The raw scanner deduplicates them by name. No reachable
declaration is unsafe or partial. The permitted axiom set is exactly
`propext`, `Classical.choice`, `Quot.sound`.

Hosted run: [49368162224](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49368162224).
Job: `151933430424`. Artifact: `16799672077`.
The downloaded ZIP has SHA-256
`52f2371bccf8b5baad96155d76017f6be0dc7820d6ea8bf37d447795fe6b27ed`;
all 79 files were preserved verbatim. GitHub checked synthetic merge commit
`eaf48284841ec1610102e0a0a073e9c1c6b25f9f`, whose tree is exactly the
proof-source tree. The raw hosted runner is bound to that checked merge;
`verification/hosted-check.json` connects it to the published proof source.

All three repository workflows on the proof-source commit completed
successfully. Local repository tests passed (153 tests), and coordination,
publication-history and generated-dashboard checks passed. The exact source
segments `allorders`, `labelsize`, `movelabels` and the entire upper proof
were compared to discovery commit `0ea48977eb5831fd03b8fa08d5ce628e680fb21a`
and found byte-identical despite unrelated manuscript changes elsewhere.

The three source reviews and the final independent evidence review record
who reviewed which authors' work, the actual hashes and the trust boundary.
An optional extra review compilation and one environment-interrupted clean
attempt are separately preserved as interrupted/not completed. Neither is
counted as a passed proof check.

## Trust and remaining work

All project sources were recompiled in isolated output directories. The nine
dependency revisions and tracked-source cleanliness were checked. Compiled
dependency imports were reused rather than rebuilding every dependency from
source. The same Lean kernel performs the fresh replays; this is not an
independently implemented proof checker or independent human peer review.
The raw scanner reads actual stored types/bodies and avoids exported axiom
metadata, while still trusting its implementation, Lean runtime and imported
representation. Executable entry-point hashes matched during and after local
replay; this does not authenticate the entire distribution supply chain.

The matching label-count lower bound, unrestricted jointly measurable
adaptive-policy representation, exact type-one erasure attainment and later
estimation consequences remain outside this packet. A first nonzero
invariant does not establish fixed-error discrimination at that copy count.
The next natural bounded mathematical target is the full uniform label-count
lower bound, including its Chebyshev-polynomial estimates, rather than an
assumed polynomial witness or isolated Cauchy--Schwarz lemma. No new task is
reserved by this suggestion.

## Integration and coordination

The supervisor retains integration, scientific assessment and external
publication. Preserve the separate PR26/PR24/PR19/PR14 source/evidence
boundaries and the immutable Bell/repetition dependencies in `UPSTREAM.json`.
No publication-readiness claim follows merely from these formal checks.
The latest other-chat work and remote reservations were reviewed before
starting and publishing. Their active workstreams remain untouched.

The central proof queue stays unchanged because this target is coordinated
through P1 issue 12, its bounded task, brief and explicit claim map. The
completed result is registered there with the exact source and checking
records. Willy Nilsson directs and orchestrates; ChatGPT performs the
mathematics, formalization, verification and internal review.
