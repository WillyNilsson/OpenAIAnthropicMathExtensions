# Semantic review addendum 2: final FourLab elaboration conversions

Date: 2026-12-14 (client research-session date).

Reviewer: `label_lower_algebra`, who did not author the reviewed module.
This addendum extends the original semantic review and addendum 1 without
modifying either earlier record.

## Inspected source and exact delta

The reviewer independently compared the current
`Extensions/ObservationExactFourLab.lean` against source checkpoint
`cc9e633b5fc0b30f85490e019c7415caa6a5b348` with the native Git diff and recomputed
its SHA-256.

- Earlier reviewed SHA-256:
  `630df7c1bd056e35354a35e96572844cedd4d26854f438a87b57303a1d907e80`.
- Final current SHA-256:
  `6e52e6c9c98b171769ebd5a72c068b0276e5b48e2297730a01ea801b33dd7bb1`.

There are exactly two changes, both inside proofs.

1. Before casting the finite terminal-cardinality inequality to the real
   inequality for the local abbreviation `d`, the proof now explicitly uses
   `change (2 : ℝ) ≤ (Fintype.card (Bits I) : ℝ)`. This exposes the real-valued
   target already defined by `d`; it adds no premise and changes no bound.
2. The inherited helper-C lower bound is now supplied through an explicit
   subgoal and
   `simpa only [Fintype.card_prod, Fintype.card_fun] using hhelper`.
   Expanding product and function cardinalities normalizes the two elaborated
   finite-type instances. The literal helper type, same-family bound, and its
   coefficient/exponents remain unchanged.

Every theorem statement and every certificate field is byte-identical to the
earlier reviewed version. The original review of same-source composition,
actual threshold, exact weighted optima, and the strictly positive gap for
`n >= 1` therefore applies to the final current bytes. No substantive
mathematical defect was found in this delta.

## Complete current independent-review coverage

The following five source hashes are now covered by the original review and
its two addenda:

| Source | SHA-256 |
| --- | --- |
| `ObservationExactDecoder.lean` | `e45daf98ed9eafa53248cdc1badb8346074f733e43218f457597167b2c9532e6` |
| `ObservationExactIntegralDecoder.lean` | `25fcdf7ed282db0ddfab2e8335613484bbb3ecf96eefd7a6137f75acb7091037` |
| `ObservationExactCoreOptimum.lean` | `d4de78f679ff248b71b6b178ede1afad277509a20c0867d5a8816dba297bcd7f` |
| `ObservationExactLabelFidelity.lean` | `e882becf8abc59641173a7ca62a93591f4fde1508415c594c4a1b1e5ed4722e3` |
| `ObservationExactFourLab.lean` | `6e52e6c9c98b171769ebd5a72c068b0276e5b48e2297730a01ea801b33dd7bb1` |

The reviewer-owned erasure modules remain excluded from this independent
source-review coverage. They are assigned to another reviewer.

## Verification boundary

The coordinator has reported successful strict targeted compilation of the
final CoreOptimum and FourLab modules, with only the three standard axioms for
the final existence theorem. This addendum independently checks the source
delta and hashes; it does not repeat that compilation or represent itself as a
new checking receipt. The complete clean source rebuild, fresh kernel replay,
and raw-body audit of the final whole packet still require their own successful
records. No proof or checker source was changed by this review.
