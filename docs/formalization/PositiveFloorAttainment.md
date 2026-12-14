# Exact arithmetic attainment of the positive-capacity floor

This isolated task extends the checked analytic floor and full rational-law
realization. It is separate from the root650 release. The target is exact
attainment for finite strictly positive rational channels with a rational
optimal output; the optimizing prior may be real.

For rational `B > 1`, `L > log B`, and the positive root `v` of
`(v exp L + L exp(-v))/(L+v) = B`, the proved criterion is that `exp L`,
`exp v`, and `v/L` are rational. Necessity uses the zero centered mean of one
active capacity-achieving row. Sufficiency constructs the exact rational
two-atom likelihood law and invokes the already checked cyclic-channel
realization, preserving every likelihood statistic.

## Exact result and manuscript correspondence

`PositiveFloorAttainment.attained_iff` proves the criterion as an equivalence.
Its `Attained` predicate existentially quantifies finite input and output
alphabets, a rational matrix `W`, a real prior `p`, and a rational output `q`.
It requires normalized stochastic rows, strictly positive entries, a
normalized prior, `out p W = q`, capacity `log B`, capacity attainment by `p`,
the active-cell cutoff, and the actual joint information variance `L*v`.
Thus the conclusion refers to an actual channel and its actual output and
information density. The alphabet sizes are not supplied as fixed bounds.

The sign convention is the negative centered information density
`Y = log B - log(W(x,y)/q(y))`. Equality puts `Y` at `L` or `-v`; the manuscript
uses the corresponding centered information values `-L` or `v`. The strict
positivity assumption makes every output reachable from every active input.

The four public statements are:

| Lean theorem | Established scope |
| --- | --- |
| `channel_necessity` | Any channel satisfying the actual equality predicate forces rational `exp L`, `exp v`, and `v/L`. |
| `two_atom_law` | The rationality conditions produce a full rational likelihood law on `Bool`, with exact mean, variance, and cutoff. |
| `channel_sufficiency` | That law is realized by a finite strictly positive rational channel with rational uniform optimal output. |
| `attained_iff` | The two actual-channel directions combine into the exact arithmetic criterion. |

For necessity, optimality gives zero mean for `Y` in an active row. Its mass
`alpha` at `L` is a finite sum of rational transition probabilities, and
`alpha (L+v)=v` gives `v/L=alpha/(1-alpha)`. Both nodes occur since `L,v>0`.
Their rational likelihood ratios give the rational values
`exp L=B/r_lower` and `exp v=r_upper/B`. This proof does not assume the
optimizing prior is rational and does not need to replace it.

For sufficiency, let rational `a=exp L`, `b=exp v`, and `t=v/L`. The law has
ratios `B/a` and `B*b` and masses `t/(1+t)` and `1/(1+t)`. The envelope
equation proves its reciprocal moment is exactly one. The checked
`PositiveFloorRealization.realize_full_law` then preserves every likelihood
test-function statistic in an actual cyclic channel. An indicator test for
violations transfers the pointwise cutoff; moment agreement alone is not
used as a support argument.

## Verification and provenance

The entire new module strictly compiled with `autoImplicit=false`,
`warningAsError=true`, and one compiler thread, producing its object. A
separate audit imported that compiled module and recursively checked every
declaration from the imported project modules, including private lemmas and
definitions. It found 121 authored public theorem statements in the imported
closure, exactly four from the new module, with only `Classical.choice`,
`Quot.sound`, and `propext`. Both commands exited zero. The generated
[evidence receipt](PositiveFloorAttainmentEvidence.json) contains exact
compiled statement types, source/object/log hashes, and dependency hashes.

The checked source SHA256 is
`a525db59a769b15603391ae761d0fd6e237e9a428b91c57d6bad8ee2ca433b4e`.
Its exact isolated proof-source checkpoint is
`e401b6945af9bf46ceea9b2312fa01fb06c9690d`.
The API dependency is source commit
`4e85b6f990614a2e21f4d9a7e29b807be3db45ab`, imported into this isolated branch
as `69a77e5bef94847a93c2655c6e321e8073861b8a` on initial base
`829504f0b9b1f626a4b5221d68bdb87d9f4e080d`.
Its immutable checked objects and source hashes were rechecked before reuse;
the pinned toolchain and dependency sources were unchanged. The adapted
support-transfer proof records its source in the Lean file.

The channel workstream completed a separate read-only AI mathematical and
interface review at this exact source hash, checking the real-prior scope,
active-row centering, node occurrence, rationality extraction, reciprocal
normalization, actual variance and indicator-test support transfer. It found
no mathematical or interface defect. This conceptual review is distinct from
the compiler and axiom audit.

This result is not part of the historical root650 release. It has now been
registered in the root666 union and passed combined strict compilation,
recursive compiled auditing and fresh kernel replay. The
[combined receipt](../../supervision/2026-12-14/formalization-continuation/FORMALIZATION_EVIDENCE.json)
records exact source mapping and distinguishes the still separate hosted
clean-checkout release gate. No independent human expert review is claimed.

## Boundaries

The companion grid approximation is a distinct target. This task adds no
manuscript and asserts neither a criterion for irrational output
distributions nor a criterion for channels with zero transitions.

Mathematical and technical work: ChatGPT. Research direction and
orchestration: Willy Nilsson.
