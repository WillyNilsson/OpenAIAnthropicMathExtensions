# Bounded public number-field registry lookup

The [original observation](observation.json) and [logical response manifest](manifest.json) are retained byte-identically. The documented [repository-query response](repository-query.body) returned HTTP 200 and zero entries. The recent listing contained 200 entries without a match; this is bounded public evidence and does not determine the private registration state.

The original logical payload `recent-list.body` is stored losslessly as [recent-list.body.gz](recent-list.body.gz). The [archive mapping](archive-mapping.json) records its raw and compressed hashes and confirms byte-for-byte decompression. This changes storage only; it does not alter the observation timestamp or status conclusion.
