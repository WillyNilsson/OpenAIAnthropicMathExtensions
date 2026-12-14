# Matching cubic label-count lower bound

## Reserved target

Prove a uniform constant c > 0 such that every finite positive normalized
label family, with negative mass at most delta and signed moments two through
k zero, has at least c*k^3/delta^2 labels for k >= 3 and 0 < delta <= 1/4.
Construct the Chebyshev cutoff polynomial and every estimate internally.
Join the result to the already checked exact upper construction in PR26.

The full written lower proof is in research/observation-thresholds/observation.tex
at theorem labelsize. The initial proposed constant is 1/2048, obtained with
h=floor(k/4) and a separate k=3 argument. This is a target, not a proof claim.

## Scientific scope

The algebraic label problem and the reverse implication from actual physical
blindness are distinct obligations. Audit the crossing-cycle argument for
second and third moments before claiming the manuscript's physical sharpness
clause. No unrestricted quantum dimension lower bound is claimed.

## Coordination and evidence

Base: e0c9fee2894bab389770d179f208c4fb07064a35, the completed PR26 evidence head.
Branch: formalize/2026-12-14-four-lab-label-lower.
Fetched preflight: 2026-12-14T19:48:15Z.
Repetition head: 19d94001873ab44b8525d5d090843b60299c9afa.
Bell head: 5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f.

The latest named other-chat handoffs and live PR/reservation records were
reviewed before choosing this target. No overlapping public reservation was
found. No previous proof, verifier, manuscript or submitted edition is edited.
This reservation has no new successful proof evidence.

The supervisor retains integration, scientific assessment and external
publication. Willy Nilsson directs and orchestrates; ChatGPT develops the
mathematics, formalization, verification and internal reviews.
