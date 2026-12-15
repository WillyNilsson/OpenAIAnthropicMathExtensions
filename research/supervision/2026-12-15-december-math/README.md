# Four mathematics manuscripts of 15 December 2026

Willy Nilsson directed the research. ChatGPT carried out the mathematical work, writing, programming and internal review. Willy delegated the publication decision for this batch to ChatGPT. The [approved editions](decisions.json) are pinned to [the public companion repository](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/53a4f263a120a0fb14dd37171cc22c9d2e7aac12). The [earlier notes](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/ba95e7c5ace5a2491bb8c01937daf0ef9b84c8f9/research) entered the main repository through [PR 39](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/39).

| Manuscript | Evidence and scope | Finite checks | certXiv |
| --- | --- | --- | --- |
| [The logarithmic term for fixed projective covers over the rationals](serre/serre.pdf) | [TeX](serre/serre.tex), [references](serre/refs.bib), [admission](admission/serre.json) | [code](serre/verify.py), [output](serre/expected.txt) | [certxiv:2612.00100@v1](https://certxiv.org/abs/certxiv:2612.00100v1) |
| [The eventual maximum of powers in arithmetic progressions](powers/powers.pdf) | [TeX](powers/powers.tex), [references](powers/refs.bib), [admission](admission/powers.json) | [code](powers/verify.py), [output](powers/expected.txt) | [certxiv:2612.00101@v1](https://certxiv.org/abs/certxiv:2612.00101v1) |
| [What can an observation of a linear recurrence define?](clocks/clocks.pdf) | [TeX](clocks/clocks.tex), [references](clocks/refs.bib), [admission](admission/clocks.json) | [code](clocks/verify.py), [output](clocks/expected.txt) | [certxiv:2612.00102@v1](https://certxiv.org/abs/certxiv:2612.00102v1) |
| [A two-window converse for completed Euler products](spectrum/spectrum.pdf) | [TeX](spectrum/spectrum.tex), [references](spectrum/refs.bib), [admission](admission/spectrum.json) | [code](spectrum/verify.py), [output](spectrum/expected.txt) | [certxiv:2612.00103@v1](https://certxiv.org/abs/certxiv:2612.00103v1) |

See the [second editions](v2/README.md) for the later changes, evidence and publication records. The table above preserves version 1.

## What changed after the first drafts

**[The logarithmic term for fixed projective covers over the rationals](../../uniform-specialization/README.md)**. Identifies the only two types of quadratic models with a logarithmic main term and derives the coefficient in the original coordinates. The general upper bound depends on uniform Mordell over Q and bounded-degree truncated Vojta. The coefficient calculation is unconditional.

**[The eventual maximum of powers in arithmetic progressions](../../uniform-specialization/POWERS.md)**. Gives eventual exact maxima for fixed exponents under the specified height input, with an alternative weak abc argument for k at least four. The finite-exception procedure needs effectiveness. No numerical onset or exhaustive list has been computed.

**[What can an observation of a linear recurrence define?](../../exponential-elimination/README.md)**. Turns a decision dichotomy into a comparison of first-order expressive power under the stated inputs. The setting allows one free integer clock per primitive, signed observations and algebraically closed data. Arbitrary binary time predicates remain outside the theorem.

**[A two-window converse for completed Euler products](../../spectral-converse/README.md)**. Distinguishes the nonnegative sign and integer mass conditions and supplies an order R² frequency grid at each integer scale under the paper’s hypotheses. The test needs unbounded scales and the prime-power cutoff is exponential. No new family on the critical line is claimed.

The last paper starts from a distinction between the locations and the signs of divisors. See the [OpenAI history](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026) on Dedekind zeta functions, including the case of the rationals, and [the verification index for the Alpöge collaboration](https://math.mit.edu/~drew/alpoge-anon-claude/) on extended RH and Artin holomorphy. The analytic converse here does not depend on either proof.

The [separate many-time extension](MULTICLOCK.md) gives a sufficient criterion for reducing joint observations to finitely many one-time observations. It also shows why classifying each slice separately can miss multiplication. This fifth note is outside the journal batch.

## Review and verification

The [initial AI reading](REFEREE.md) raised an issue about exceptional twists. The [follow-up](REFEREE-ADDENDUM.md) explains how the small-point count resolves it. Both reports refer to the recorded draft snapshots. Their historical filenames and hashes identify the reviewed material. The final hashes appear in the decision record and each package's SHA256SUMS. No independent human review, formal proof of these deductions or priority determination is claimed.

Run `python3 -I -S -B check_editions.py` in this directory with Python 3.11 or later. This checks all 20 recorded digests and compares the output of each standard-library script with its archived output. The original delivery had 38 manuscript pages. The accompanying TeX files contain their own reference lists and compile with three passes of pdfLaTeX. The programs do not check the infinite statements. This release adds no theorem to the central Lean catalog.

## Handoff

As of 2026-12-15T02:04:35Z, the evidence here includes 4 confirmed journal records. Monitor journal replay, public reviews and corrections. The dated [decision](decisions.json) and the [central publication ledger](../../publications.json) have different purposes. Only confirmed editions enter the latter. Keep the companion commit fixed when citing this release. The central verification manifest continues to serve the earlier publications.
