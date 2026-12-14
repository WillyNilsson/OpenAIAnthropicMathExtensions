# Optimized real labels for four laboratories

This bounded task continues the verified rational-family packet at
`08f9402f9e7ddcdc691978c0353fa164b61276c7` (PR24). Its target is the missing
real-label existence theorem and the resulting helper-C bound in manuscript
`allorders`, using the actual quantum sources already constructed.

## Nonduplication and source boundary

The latest messages from **Lean Machine Big Papers v1** and **Publication
Package Review**, current PRs and fetched remote reservations were reviewed
before implementation. Specialist II owns repetition/covariance/selection
assembly. The Bell continuation owns tensor identification, filtering and
mean-cost work. No active reservation covers the present label-size target.
All prior proof and evidence packets remain unchanged. The new files live in
this isolated task directory and branch.

## Formal endpoint

For every integer k>=3 and real 0<delta<=1/4, construct a finite label set,
strictly positive normalized real weights and a Boolean assignment with
negative mass <=delta, exact signed moments zero from 2 through k, a nonzero
(k+1)-st moment, and label cardinality between k and C*k^3/delta^2 for one
absolute constant C. The final quantum theorem must select both these labels
and the actual good binary code, with all conditions discharged internally.
It must use the same source matrices for spectra, every proper marginal,
persistent-frame observation threshold, explicit high/reset protocols, the
universal PPT low bound and both helper dimensions.

`ObservationRealLabelExistence.exists_fin_real_labels` proves this endpoint
with the explicit absolute constant 131072. The literal finite weights come
from a bounded moving-node differential equation, exact Lagrange
interpolation, and a strictly signed next-moment residual.

`ObservationFourLabPolynomial.exists_fourLab_polynomial_separation` selects
both the real labels and the good full-rank binary code internally. Its
only premises are n>=1 and k>=3. The same source pair satisfies the state,
spectrum, proper-reduction, Haar-threshold, finite-protocol and universal
PPT-converse claims, with dim(D)=d^8 and dim(C)<=131072*k^3*d^12, d=2^n.
See [CLAIM_MAP.md](CLAIM_MAP.md) for precise theorem names and scope.

## Verification and scope

The final mathematical source has passed strict development compilation.
The full clean closure rebuild, declaration/type audit and fresh kernel
replay run through `verify.py`; completed, source-bound receipts determine
the final verification status. The publication of a source snapshot alone
is not a claim that those subsequent checks passed.

```sh
python3 research/four-lab-labelsize/verify.py --deps-root /path/to/locked/packages
python3 research/four-lab-labelsize/verification-extra/run_raw_audit.py \
  --proof-source-commit EXACT_PROOF_SOURCE_COMMIT
```

A supplied dependency directory must contain the nine exact locked source
revisions and their required compiled imports. The verifier checks revisions
and tracked-source cleanliness and uses an isolated project output path.
Its replay rechecks imported and local safe proofs with the same Lean
kernel in a separate process. It is not a second independently implemented
verifier and does not authenticate every compiled dependency artifact by
rebuilding all dependencies from source. The direct-body scanner separately
checks reachable expressions without relying on exported axiom metadata.

[HANDOFF.md](HANDOFF.md) records the exact source commit and actual evidence.
The matching lower bound and operational representation gaps retain their
separate scope. The optimized label
construction does not by itself prove a representation theorem for arbitrary
continuous adaptive policies, exact type-one erasure attainment, the matching
label-size lower bound, or other manuscript consequences.

The supervisor retains integration, scientific assessment and external
publication. Willy Nilsson directs and orchestrates the work; ChatGPT performs
the mathematics, formalization, verification and internal review.
