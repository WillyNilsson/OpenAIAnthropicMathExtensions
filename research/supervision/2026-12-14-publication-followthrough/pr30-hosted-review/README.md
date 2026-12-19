# PR30 preserved review packet

passed: all five requested exact-head hosted workflows completed successfully and actual artifacts independently reconciled

Reviewed source: `8498f0c89a055f8094d9709977882aaf92ff4617`. PR30 has merged as `493a241e5d2d24e37fd56651ad62690c168dc2e3`, with the exact tested tree retained. The [actual merge receipt](merge-receipt.json) remains separate from the original hosted review.

All five actual exact-head hosted workflows passed, with all five original ZIPs independently reconciled; 171 root inputs, five support inputs and the immutable52-file archive match. The root census is2402 rows;753 repetition rows are contained in it. Scoped875/997 counts overlap and are not added.

## Lossless archive

[pr30-hosted-review.tar.gz](pr30-hosted-review.tar.gz) contains exactly **273 original manifested files plus `MANIFEST.json`**, for 274 regular members. Original file and manifest bytes are unchanged. Temporary source caches, failed checkouts and unlisted helper files are excluded.

Exactly the original manifest-listed retained files, including original ZIPs and extracted reports/logs, plus the original manifest. It is an evidence archive, not a rebuilt compiler/dependency supply chain.

Archive SHA-256: `b8fa4d5373add131b2b815602cec40c22b1b213e3faf1cfd71124b9c3534874e`. Original manifest SHA-256: `2afd49e9c4d6c0e81afabb17e1eb0deb7bf5427a25f80474139319e2816585cc`. The [outer receipt](review.json) records original review identity, all digests, deterministic metadata and complete roundtrip checks. Extract the archive into a new directory to read the original review and reports; their internal paths are preserved. Raw logs were stored losslessly rather than rewritten for whitespace.

## Actual workflow records

- [49402326106](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49402326106)
- [49402326690](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49402326690)
- [49402326704](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49402326704)
- [49402326691](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49402326691)
- [49402326123](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49402326123)

These reviews retain their stated trust limits: the same Lean kernel, reused pinned dependency objects, bounded AI assessment, and no inferred human review or novelty.
