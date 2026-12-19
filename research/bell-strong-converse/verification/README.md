# Bell strong-converse verification

The [root receipt](ROOT_VERIFICATION.json) records the observed local verification of all 1,676 public declarations, including 98 new declarations in six modules. The actual command outputs are retained; hashes identify the exact bytes.

- [Strict clean project compilation](root_compile.txt)
- [Ordinary replay output](root_ordinary_replay.txt), empty on success; the fail-fast script's observed exit is recorded in the root receipt
- [Compiled theorem types and transitive axiom audit](root_axiom_audit.txt)
- [Fresh imported-environment replay](root_fresh_replay.txt)
- [Pinned toolchain](root_toolchain.txt) and [134 checked proof inputs](root_lean_inputs.json)
- [Bell claim map](bell-formation_claim_map.json)
- [Numerical diagnostics](root_diagnostics.txt) and [rational numerical verifier](root_numeric_verify.txt)
- [Every release-gate attempt and exit](../release-gates.json), including the corrected missing-glyph and bibliography consistency failures
- [Selected-page PDF inspection](../visual-review.json)

Only `propext`, `Classical.choice` and `Quot.sound` occur in the transitive axiom audit. All 1,578 prior audit records are unchanged. The complete proof build and replay were run before these metadata files were finalized; exact input hashes bind the checked proof bytes. The local receipt distinguishes that checkout from its later public scientific-source pin. Hosted pull-request verification, when available, has a separate immutable archive.

The source and manuscript correspondence also received [internal AI semantic review](../semantic-review.md). That focused review's 98-declaration input/stdout were observed in memory and were not saved as local files; the recorded hashes are observational records. The full actual root audit above is durable and covers every new declaration. The author fidelity audit has its own actual [saved text output](../bell-fidelity-audit.txt).

The verified theorem reaches the actual operational formation cost. The explicit potential-theory curve, half-pair evaluation and two sharper quantitative schedules remain written arguments. Machine checking and internal AI review do not establish priority, independent human validation, or approval of an external scientific edition.
