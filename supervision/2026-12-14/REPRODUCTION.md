# Reproducing the supervisor evidence map

The exporter reads a frozen Git revision and its archived combined receipt. It binds the registry, actual printed Lean statements, manuscript/PDF hashes and separate upstream receipts to that revision. It does not execute Lean or automatically prove that a manuscript claim follows from a printed statement. The output preserves this qualification at the top level and on every declaration.

## Source and invocation

Use the [frozen publication repository](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-13/tree/5d2521771bb4a36ae4b5aceb680910d4787dc94b), not current research main. From the supervisor checkout:

```sh
git clone https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-13.git ../review-frozen-source
python3 tools/paper_claim_map.py \
  --repo ../review-frozen-source \
  --commit 5d2521771bb4a36ae4b5aceb680910d4787dc94b \
  --repository-url https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-13 \
  --paper arrays --paper entropy --paper advantage --paper dispersion \
  --paper fields --paper coherent --paper ports --paper laws \
  --paper rectangles --paper relay --paper tree \
  --output /tmp/submitted-paper-claims.json
```

The committed [export](submitted-paper-claims.json) additionally includes `venue_comparisons` obtained by passing each public certXiv JSON record using repeated `--venue-snapshot path.json` arguments. Current public records are available at `https://certxiv.org/api/v1/papers/certxiv:2612.00073` through `.00083`. Later downloads may differ from this dated snapshot; their hashes and statuses should be recorded as new observations, not substituted into the old report. The mathematical/source portion of the export is deterministic for the pinned commit.

## Validated bindings

- Full commit SHA and expected Git origin. Git replacement objects are disabled for source reads.
- Combined archive digest, complete member inventory, member digests and recorded successful build/audit/replay flags.
- All 54 proof/build inputs, dependency versions, the compiled audit and the matching registry.
- Fully qualified, unambiguous declarations, exact printed types and standard-only axiom lists.
- Paper-specific manuscript, assembled TeX, metadata, PDF, bibliography, diagnostic and proof-module hashes.
- Separate upstream application builds and their source hashes, with their toolchain and scope retained.
- Public venue repository/paper/job identity. Queued, scanned and verified jobs keep their actual statuses.

Receipt consistency is not a cryptographic attestation that someone ran a proof checker. The audit separately inspected the actual hosted workflow logs and venue records. A reader who needs an independent kernel check should run the source project's documented clean replay. No new local Lean replay is claimed for this supervisor pass.

The exporter currently supports this portfolio's combined-release receipt schema. It refuses incompatible or mismatched evidence rather than filling gaps from names or a different checkout. Its `kind`, `uses`, `scope` and exact theorem `statement` fields should be read together. A root theorem's premise is not discharged merely because an unrelated upstream build is listed elsewhere in the file.

## Verification performed in this supervisor pass

```sh
python3 -m unittest discover -s tests -p test_paper_claim_map.py -v
python3 -I -S -B verify.py
```

The exporter has 18 focused tests, including wrong sources, missing mappings, ambiguous names, unauthorized axioms, altered PDFs, foreign venue jobs and Git replacement refs. The existing numerical replay recomputed all twelve diagnostic sets successfully. That replay checks finite examples, not full mathematical theorems.

The capacity-paper correction changes no Lean source. Its PDF was rebuilt with Tectonic 0.17.0; the changed abstract and consequence were visually inspected, and the compiler log had no missing characters, overflow boxes or unresolved references. The source, assembled TeX, submission metadata and four affected release hashes were updated together. The original submitted version remains at its frozen repository commit.
