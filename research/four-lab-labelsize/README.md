# Four laboratories with polynomial helper dimension

The missing real-label upper construction is now formalized and joined to
the actual quantum-state theorem. The final existence theorem chooses both
the binary code and every label condition internally. Its mathematical
premises are only **n >= 1** and **k >= 3**.

## Result

For every k >= 3 and real 0 < delta <= 1/4, the proof constructs a finite set
of strictly positive normalized real weights, with negative mass at most
delta, exact signed moments zero from 2 through k, a nonzero next moment,
and a label count between k and 131072*k^3/delta^2.

With d = 2^n and delta = d^-2, the same actual four-laboratory source pair has
positive semidefinite density matrices of trace one, an explicit global
unitary conjugation, common spectra, and every proper reduction in common.
The C-only persistent-Haar experiments agree through k copies; the
four-frame experiments differ at k+1. An invariant Hermitian witness is
included in the certificate.

The actual high finite local protocol has squared full-Bell fidelity at least
1-d^-2. An actual reset protocol on the low source achieves exactly 1/d.
Every CP/TP/completely-PPT-preserving channel across BD | A(label,C) obeys
the low-source upper bound (1+(81/128)^n)/d+d^-2. The actual natural-number
helper dimensions satisfy

```
dim(D) = d^8
dim(C) <= 131072 * k^3 * d^12.
```

The bounds hold for every n >= 1. Their numerical intervals guarantee a
strict operational gap from n >= 2; the displayed bounds alone do not give
that conclusion at n = 1. A nonzero first signal is not a fixed-error
statistical discrimination guarantee.

Main endpoints:

- `ObservationRealLabelExistence.exists_real_labels`
- `ObservationRealLabelExistence.exists_fin_real_labels`
- `ObservationFourLabPolynomial.exists_fourLab_polynomial_separation`

See [CLAIM_MAP.md](CLAIM_MAP.md) for the exact manuscript-to-theorem mapping
and [HANDOFF.md](HANDOFF.md) for source and checking evidence.

## Verification

Frozen proof source: `e215e5e7b592105079254634c57e9bf46d420b02`.

The clean 71-module closure rebuild, actual declaration/type audit and fresh
imported-proof kernel replay passed locally and on a separate GitHub runner.
The local fresh replay exited zero in 803.442 seconds; the hosted replay
exited zero in 620.477 seconds. The two theorem inventories and all 75
recorded input hashes agree exactly.

The separate direct-body audits also passed. They traverse 61,264 reachable
declarations from 2,297 distinct project roots, including private and
generated declarations. Only `propext`, `Classical.choice`, and `Quot.sound`
are reachable axioms; no reachable declaration is unsafe or partial. The
ordinary environment audit has 2,299 records because two generated equation
names appear in two module metadata lists. The evidence explains that
bookkeeping distinction.

The [source workflow](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49368162224)
and all other source-commit repository workflows passed. Full local and
hosted receipts, commands, theorem types, source bindings and logs are
preserved under [verification/](verification/). Interrupted preliminary
attempts are separately marked and are not counted as successful checks.

## Reproduce

Use the exact source commit and pinned Lean 4.33.1/Mathlib inputs. The full
setup is recorded in the [workflow](../../.github/workflows/four-lab-labelsize.yml).
With the locked dependency sources and their compiled imports available:

```sh
python3 research/four-lab-labelsize/verify.py --deps-root /path/to/locked/packages
python3 research/four-lab-labelsize/verification-extra/run_raw_audit.py \
  --proof-source-commit e215e5e7b592105079254634c57e9bf46d420b02
```

Both runners require new or empty output directories. If a custom main
output is used, pass its `verification.json` to the raw runner with
`--receipt`. The fresh replay uses the same Lean kernel in a separate
process. It is not a second independently implemented verifier. All project
sources are rebuilt; all dependency sources are not rebuilt, and the
compiled dependency cache is not authenticated from source by these scripts.
The direct-body scanner separately checks actual expressions without relying
on exported axiom metadata. These trust boundaries are explicit in the receipts.

## Scope and coordination

The matching label-count lower bound, arbitrary jointly measurable adaptive
policy representation, exact type-one erasure attainment and later estimation
corollaries remain separate. The real labels are existence witnesses from an
exact differential equation, not outputs of a numerical integration scheme.

The latest Lean Machine Big Papers v1 and Publication Package Review work,
live PRs and remote reservations were checked before implementation and
publication. Repetition assembly remains with Specialist II; Bell tensor,
filtering and mean-cost work remains with the Bell continuation. All 56
inherited modules remain byte-for-byte pinned in [UPSTREAM.json](UPSTREAM.json).
This work is isolated in [PR26](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/26),
stacked on PR24. The supervisor retains integration, scientific assessment
and external publication.

Willy Nilsson directs and orchestrates the work. ChatGPT performs the
mathematics, Lean formalization, verification and internal review.
