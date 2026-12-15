# Semantic review addendum 1: strict simp lint correction

Date: 2026-12-14 (client research-session date).

Reviewer: `label_lower_algebra`, who did not author the reviewed module.
This addendum extends `exact-fidelity-semantic-independent-review.md` without
changing the original record or its source-hash coverage.

The reviewer independently compared the current
`Extensions/ObservationExactCoreOptimum.lean` against source checkpoint
`cc9e633b5fc0b30f85490e019c7415caa6a5b348` using the native Git diff. The sole
change is in the type-zero branch of `codedCore_ppt_bound`:

```lean
-- Earlier source
simp [Fintype.card_ne_zero]
-- Current source
simp
```

The earlier file SHA-256 was
`c30ee435640751d15adeedf5cf9e002aceb62be3f070221ff9b2bc0be9938aa2`.
The current file SHA-256, independently recomputed, is
`d4de78f679ff248b71b6b178ede1afad277509a20c0867d5a8816dba297bcd7f`.

The coordinator reported that hosted run `49408220122` rejected the explicit
simp argument as unused under warning-as-error checking. Removing an unused
simp argument changes no theorem statement, hypothesis, source/channel
identification, or bound. The previous semantic findings therefore also cover
the current CoreOptimum bytes. The other four independently reviewed sources
retain the hashes in the original review.

This addendum records source review only. The reported hosted run failed; it
is not successful whole-packet verification. Modules after this failure had
not yet been reached, and complete strict build, fresh replay, and raw-axiom
checking remain pending. The reviewer performed no additional compilation and
made no proof or checker edit.
