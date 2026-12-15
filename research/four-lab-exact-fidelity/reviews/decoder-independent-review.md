# Independent source review: exact coded decoder

Date: 2026-12-14.

Author of the reviewed module: `label_lower_design`.
Independent reviewer: `four_lab_scope_review`.
Willy Nilsson directs the research; this is an internal AI source review.

## Reviewed source and result

The reviewed file is
`Extensions/ObservationExactDecoder.lean`, SHA-256
`e45daf98ed9eafa53248cdc1badb8346074f733e43218f457597167b2c9532e6`.
The reviewer independently read the complete source and checked that hash
against the file in the isolated exact-fidelity worktree. The imported
definitions of the actual coded state, computational-basis decoder, Bell
overlap, and code profile were also read in their frozen predecessor packets.

No mathematical or claim-to-statement defect was found in the reviewed module.
Its endpoint
`Extensions.ObservationExactDecoder.bellOverlap_decode_codedCore` concerns the
literal existing `decode H (codedCore H t)`, with value one at type zero and
`totalWeight H / card(Bits I)` at type one. No decoder-value, erasure-law,
fidelity, rank, or posterior-distribution assumption is supplied.

## Independent mathematical checks

1. The local diagonal calculation uses the actual type-one swap matrix.
   Multiplication by the announced flag character cancels the flag signs.
   An inactive coordinate contributes one at every helper basis value; an
   active coordinate contributes one precisely when the two measured data
   bits agree. Thus the literal sum over all sixteen local outcomes is sixteen
   or eight, respectively. All measurement outcomes are included.
2. The helper-factor sum is reindexed through the actual product-of-functions
   equivalence and factored with finite product/sum distributivity. It is not
   an assumed tensor contraction formula.
3. `character_forward` transfers the actual terminal correction through the
   transpose code. On the equal-terminal support of `codedCore_apply`, the two
   correction characters combine into the character at `a+b` used in the
   evaluated helper sum.
4. The actual core normalization `1/(d*card(RecordBasis J))` cancels the full
   helper outcome factor. The resulting output entry is
   `wordWeight H (a+b)/d` on equal terminal strings and zero elsewhere.
5. In the full normalized Bell test, translation of the finite binary index
   reduces the double terminal sum to `d*totalWeight H`. The two Bell/core
   factors of `1/d` therefore give exactly `totalWeight H/d`.
6. The proof correctly permits arbitrary finite binary matrices, including
   rank-deficient matrices and empty index types. The dimensions of bit and
   helper function spaces are always nonzero. Empty record coordinates give
   the empty product one and the pure Bell output, consistent with the formula.
7. Type zero reuses the already proved actual decoder theorem. The prepared
   state counterpart uses the inherited proved equality with the Fourier/Gram
   core, preserving the source interpretation.

## Scope and the separate optimality obligation

This module proves the actual output and exact attainment of a specific
complete finite local decoder. Its declarations alone do not quantify over
all allowed channels and therefore do not, on their own, establish an
operational optimum. The exact labelled optimum is composed separately with
the existing actual CP/TP/completely-PPT-preserving bound. The standalone
unlabelled `codefidelity` optimum also needs its own literal core-cut channel
and converse endpoint; an unproved identification with a unit-label source
would not discharge that obligation.

The informal erasure description is consistent with the local diagonal
calculation. A full conditional posterior/rank interpretation is a separate
bridge, and is not assumed by this decoder proof. There is no postselection
claim or representation theorem for arbitrary continuous adaptive policies.

## Checking boundary

The module author reported strict development compilation with exit code zero.
The reviewer's labelled composition also strictly compiled while importing
the available development artifact for this module. This report is an
independent source/semantic review, not a separate clean rebuild or kernel
replay. Full closure checking, direct proof-body audit, source binding, and
independent replay remain the supervisor's packet verification steps. Their
completed receipts must be cited separately before asserting those outcomes.

No reviewed Lean source or predecessor file was edited by this review.
