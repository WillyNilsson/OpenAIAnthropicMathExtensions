# Completed repetition round-three evidence

The immutable mathematical proof source is `8982b76e3b2a03fbbd4a1190c58167ebd1cba105`.
All 185 proof/configuration inputs match that public Git tree exactly.
The primary local execution names local freeze `b3cbf8c33efd8517d0ff895ed010707eb30ad179`;
its ancestry is not claimed to be public ancestry. `source-binding.json` is the
separate exact-content bridge and also binds the verifier, seal, raw auditor,
runner and compiled claims register to public bytes.

The original primary, seal, raw-body and explicit-display receipts are copied
without changing their bytes. Paths in those original receipts identify the
execution workspace. Large text logs are losslessly compressed; `log-archive.json`
records both the original and compressed hashes. Decompression recovers the
exact bytes hashed by the receipts. No compiled object cache is included here.

The primary receipt records strict compilation, transitive axiom/type coverage
and a complete fresh replay of the imported environment by Lean's own kernel.
The supplemental raw scanner traverses actual ConstantInfo declaration bodies,
including private and generated local declarations. The explicit display prints
the selected theorem types and actual physical/analytic definitions in full;
it is a post-verification display, not a second proof or a fresh kernel replay.

All nine external dependency source revisions were pinned and checked. Their
compiled caches were reused; this is not a rebuild of every external dependency
or verification by an independently implemented kernel. Mathematical scope,
novelty, human review and external publication remain separate.

Hosted checks for the later evidence commit are recorded in the pull-request
conversation. These local receipts do not assert a hosted execution outcome.
