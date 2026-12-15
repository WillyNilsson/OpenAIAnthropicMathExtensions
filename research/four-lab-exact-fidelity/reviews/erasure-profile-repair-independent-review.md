# Independent review of the final erasure-profile proof repair

Reviewer: root, a separate author from `label_lower_algebra`, who authored the
erasure modules. This is source review, not a claim of completed clean replay.

The reviewed `ObservationErasureProfile.lean` has SHA-256
`5ccf4616426c9b1be8b32a91dc85908bac6383ad4ebc5f282866f2054a147f78`.
The preceding published profile is in source
`35f02769bd67423d52fbed89f8e620245b431b33`. The repair changes proof bodies;
public statements, the finite experiment definitions and checking settings
are unchanged. The algebra module remains at SHA-256
`b170dcc8c4cc2402440214757da5a7191161d73070ab521d9f66b88144b90fab`.

The conditional theorem in the algebra module quantifies over an arbitrary
ambient type. Its finite-set universal predicate therefore receives a
different decision procedure from the profile module's corresponding
predicate on a finite ambient type. The proof explicitly evaluates the two
indicator expressions in the true and false cases of the same proposition.
It does not replace the proposition, alter a probability weight, assume an
equality of decision procedures, or add a mathematical premise.

The repaired averaging argument establishes the unnormalized double-sum
identity first. Finite sum interchange puts the terminal word outside the
erased-set sum. The independently proved character-survival calculation then
gives `2^card J * wordWeight H u` for every terminal word, and distributivity
gives `2^card J * totalWeight H`. The two normalization factors are retained
through the displayed calculation; the nonzero power of two is explicitly
cancelled. The final bridge uses the already proved actual type-one quantum
decoder equality directly. The bridge remains an equality of scalar values.

No substantive mathematical defect was found in this final delta. The author
reported a strict native pass for these bytes in 10.282 seconds, and root then
compiled the combined development audit successfully: 1,176 public theorem
rows, 2,760 inspected project declarations, and only `propext`,
`Classical.choice`, `Quot.sound` in the reported axiom lists. Those development
checks use previously verified inherited objects. A clean rebuild, fresh
kernel replay, raw reachable-body audit and final source binding remain
separate acceptance gates.
