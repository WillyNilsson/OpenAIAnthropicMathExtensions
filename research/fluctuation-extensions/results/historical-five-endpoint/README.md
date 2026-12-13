# Historical five-endpoint replay

These two files preserve the original replay evidence from before
`ClassicalInteraction` was imported by the root module:

- [lean-kernel-receipt.json](lean-kernel-receipt.json) contains the original
  source hashes and successful exit record.
- [lean-kernel.txt](lean-kernel.txt) is the accompanying textual summary;
  it is not raw checker output.

The receipt's `sources_sha256` paths are relative to the
`fluctuation-extensions` package root. The old root-module and audit hashes
do not match the current 13-endpoint source snapshot. These files are retained
for provenance, not as evidence for the added classical Gibbs proofs.

The current evidence is in [the integrated formal receipt](../formal-receipt.json)
and [the new replay receipt](../lean-kernel-receipt.json). The latter records
the completed fresh replay of the root module including `ClassicalInteraction`.
