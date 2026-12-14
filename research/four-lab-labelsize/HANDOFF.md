# Four-laboratory polynomial-dimension handoff

## Source checkpoint

This task is isolated on `formalize/2026-12-14-four-lab-labelsize`, based on
the frozen PR24 evidence head `08f9402f9e7ddcdc691978c0353fa164b61276c7`.
It extends PR24's actual quantum-state theorem with the complete real-label
construction and explicit helper-C bound. It does not merge or alter the
other specialists' repetition or Bell work.

The source endpoint is
`Extensions.ObservationFourLabPolynomial.exists_fourLab_polynomial_separation`.
For every n>=1 and k>=3 it selects an actual full-rank n by 4n binary code,
an actual finite label set, positive normalized real weights and assignment.
The same source matrices satisfy every field of
`OptimizedFourLabCertificate`, including dim(C)<=131072*k^3*d^12,
dim(D)=d^8 and the actual universal low-source PPT bound, d=2^n.

## Verification checkpoint

All mathematical modules, including the final unconditional aggregation,
passed strict development compilation. The clean 71-module closure rebuild,
declaration/type audit and fresh imported-closure replay are separate
required gates. At this source checkpoint they are running; no successful
full replay is inferred from individual development compiles.

The immutable proof-source commit and completed local/hosted evidence will
be bound in an evidence-only child of the source snapshot. The final
handoff must state actual exits, source hashes and run identifiers. The
source inputs to `verify.py` must remain unchanged after its recorded
freeze. The supplemental raw-body runner requires an explicit
`--proof-source-commit` and checks each compiled project's original and
snapshot hashes against that commit.

## Independent reviews and exact limits

The three files in `reviews/` independently review the analytic semantics,
the flow/quantum composition and the verification infrastructure, with
author independence and checking limits stated explicitly. They found no
substantive mathematical or interpretation defect. An optional extra
review compilation was interrupted and is expressly not counted as passed;
the clean full-closure and fresh replays determine the final checking claim.

The new proof covers the manuscript's real-label upper construction and
its polynomial quantum-dimension conclusion. The matching label lower
bound, unrestricted jointly measurable adaptive-policy representation,
exact type-one erasure attainment and later estimation consequences remain
separate. A first nonzero invariant does not imply a fixed-error
distinguishing advantage at that copy count. See `CLAIM_MAP.md` for the
literal source-to-theorem mapping.

## Integration boundary

The supervisor retains integration, scientific assessment and external
publication. Review this branch stacked on PR24, preserving PR24/PR19/PR14
source and evidence boundaries and the immutable Bell/repetition inputs
listed in `UPSTREAM.json`. No publication-readiness claim follows merely
from this formalization. The central claim queue remains unchanged because
this manuscript's target uses the separately registered P1 task and claim map.

Willy Nilsson directs and orchestrates the work. ChatGPT performs the
mathematics, Lean formalization, verification and internal review.
