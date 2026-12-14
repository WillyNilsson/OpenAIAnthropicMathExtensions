# Completed hosted verification of the quantum research edition

This evidence-only release branch appends the completed GitHub Actions artifacts to the merged research edition. The scientific sources and publication records retain the exact bytes that passed PR verification. The ZIP files are preserved byte-for-byte, and their SHA-256 digests match GitHub's published artifact digests.

## Exact identities

- Source edition: `261f64057819bb15c78ffe793f507b63020cd4fb`.
- Verified PR head: `e5d28963183ce2db12eafaf179a8df3d86e2edbe`.
- Hosted merge checkout: `7bdd8f3a30b025385b9cc791f2a7784220aced25`.
- Merged main commit: `7bc27e742e62c45e8a0203ad800958cc683464c0`.
- Common tested and merged tree: `cf892b8c54c4f98666c881e624ae5cd3fe301033`.
- [Merged PR #13](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/13).
- [Successful research workflow](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49302896942).
- [Successful coordination workflow](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49302897020).

The hosted job completed the strict build, ordinary replay, owned-declaration axiom audit, fresh replay, numerical-table check, compiled theorem-index comparison, manuscript release hashes and fresh PDF/layout checks. The independent controls job passed all 153 unit tests, bibliography checks and isolated numerical verification. [HOSTED_VERIFICATION.json](HOSTED_VERIFICATION.json) preserves the observed job/step conclusions and artifact identities.

## Archived files

- [lean-evidence.zip](lean-evidence.zip): the original 73-entry formal/manuscript artifact, including all 16 claim maps, compiled declarations, logs, source-input hashes, numerical outputs, generated TeX and rebuilt PDFs.
- [numerical-evidence.zip](numerical-evidence.zip): the original exact numerical output artifact.
- [validation.json](validation.json): completed comparison of 102 proof inputs, 964 audited declarations, pinned dependencies, all three new paper maps and both numerical records with the published edition.
- [validate_hosted_quantum.py](validate_hosted_quantum.py): the read-only comparison program. It uses standard-library Python and Git, does not extract or execute ZIP content, and is separate from Lean's proof checker.

The empty ordinary-replay log is expected: the pinned checker prints progress only with `-v`. The successful pipeline exit is established by the completed hosted job, which uses `set -euo pipefail`; an empty file alone does not establish success. The fresh replay marker and all theorem types/axioms are checked explicitly. The source-base commit field alone may differ between the local publication maps and GitHub's merge checkout; all mathematical and source-hash fields must agree.

## Reproduce the content comparison

Use a new clone and a separate checkout of the exact reviewed head:

```bash
git clone --branch release/2026-12-14-quantum-ci-evidence https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions.git quantum-evidence
git -C quantum-evidence worktree add ../quantum-checked-source e5d28963183ce2db12eafaf179a8df3d86e2edbe
python3 quantum-evidence/research/quantum-publication/verification/hosted/validate_hosted_quantum.py \
  --repo quantum-checked-source \
  --lean-zip quantum-evidence/research/quantum-publication/verification/hosted/lean-evidence.zip \
  --numerical-zip quantum-evidence/research/quantum-publication/verification/hosted/numerical-evidence.zip \
  --output quantum-hosted-comparison.json
```

This comparison is not a new kernel replay. To perform one, run the root release commands in the checked source checkout. The central analytic claims retain their written/partial scopes, and no independent human proof audit or priority determination is asserted. Willy Nilsson directed and orchestrated the work; ChatGPT/Codex performed the mathematics, formalization, implementation, writing and internal review.
