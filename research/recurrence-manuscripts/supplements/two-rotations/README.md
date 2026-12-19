# Multiplication from two shrinking windows in an unlabelled recurrence range

This is a research draft for review. The new proof has no Lean formalization.

## Reading guide

- Sections 1–4 specify the original two recurrences, what is observable and the arithmetic hypothesis for these angles.
- Sections 5–6 isolate finite progressions in the union by means of translated membership tests. The estimates use the curvature of the shrinking boundary.
- Sections 7–8 prove soundness of the first-order test for every possible witness, including zero inputs. Sections 9–12 supply the witnesses for any true product using one fixed formula. All scale choices, continued fractions and lattice arguments are external to the formula.
- Sections 13–18 treat the finite family of paired rational rotations. A rank calculation determines definability of multiplication in that family under the specified inputs. The general four-degree problem remains open.
- Sections 19–20 give sources, limits and a guide to the finite witness.

Theorem 2 is a mathematical implication from (M) and the shape conditions. The almost-everywhere result follows by Borel–Cantelli. Those claims do not require the OpenAI input. For Theorem 1 and the positive direction of Theorem 4, Section 3 uses integer_subspace over the field of curve periods. The rank-one proof also uses projective_subspace. These recent upstream claims have not been independently replayed. The direct no-multiplication proof is included. The separate second-jump upper bound refers to the earlier logical argument.

- [OpenAI family 382](https://github.com/openai/math/blob/main/lean/docs/382.md)
- [Proof entry points](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean), reviewed Git blob 39015677d52b776faaa865abecef822794b4f269. This identifier refers to the file contents, not a commit.
- The new argument addresses the open question in Section 23 of period-windows.pdf.

## Replaying the exact finite check

Unpack into a writable directory. Run the following in that directory with Python 3.10 or later using the standard library. Leave assertions enabled.

    python3 verify.py

The checker reads unit.json. It deterministically regenerates witness.json. Compare the terminal output with checks.txt. All proof checks are performed with integers. The finite arithmetic certificate takes no theorem on the actual irrationality exponents as input.

- The 34 groups in this particular finite instance need no asymptotic estimates. The check confirms the signed identity independently of how the integer coefficients were discovered. Each group in witness.json is ordered with signs +, −, +, −.
- Each selector record gives the step q, the chosen orientation of the numerator, the first centre t and the integer k used for the enclosure on page 20. The other centres are t+q and t+2q. Use cutoff m*q for a length m from 0 to 6. The verifier gives bounds over the whole interval at once. It does not sample the offsets.
- The scale B in verify.py is a fixed-point denominator. Alternating arctangent series give enclosures for the angles and Machin's identity gives pi. The normalized arguments are atan(1/2)/pi and (atan(1/2)+atan(1/8))/pi. Integer square roots are rounded outward. Newton iteration proposes centres only. Separate bounds on the full interval certify them.
- links lists the near tests. sums lists the first two steps of each sum test. The third is their sum. The entries q and h serve as the two distinguished steps in Section 8. The extra product test is added for each input triple by verify.py.
- The small adversarial search examines all steps 1 through 20 and lengths 0 through 8. It checks the two length tests separately. The combination of verified codes with the signed identity supplies explicit witnesses for the true products in the finite cube. The general rejection of incorrect witnesses is the proof in Sections 7–8.
- find_unit.py is optional search provenance. It uses mpmath, fpylll and cysignals and writes unit.json. Run it in a separate directory if you want to search again. A different reduced basis can give a different unit. The shipped checker needs none of those dependencies.

## Rebuilding the paper

Use a TeX installation with AMS, Latin Modern and microtype packages. Run twice for links.

    pdflatex -halt-on-error -interaction=nonstopmode two-rotations.tex
    pdflatex -halt-on-error -interaction=nonstopmode two-rotations.tex

The finite checks establish concrete identities and inequalities. They do not prove the infinite results, verify novelty or replace mathematical review.
