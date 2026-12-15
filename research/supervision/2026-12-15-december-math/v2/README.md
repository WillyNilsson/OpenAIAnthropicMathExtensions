# Second editions of the December mathematics papers

Willy Nilsson directed the research. ChatGPT developed the arguments, drafted the manuscripts and ran the computations. See [what changed in the proofs](RESULTS.md) and [the public v1 review observations](observations.json). The [supervisor decisions](decisions.json) pin the [companion release](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/363f80a8c4a888adfd505edea1ac59404e3d34ce). The [earlier editions](../README.md) remain available. Neither AI review nor computational replay provides independent mathematical verification.

As of 2026-12-15T02:20:49Z there are 4 confirmed second editions in this record. Monitor public review and any subsequent corrections. The manuscripts need independent specialist scrutiny.

## The logarithmic term for fixed projective covers over the rationals

Separates the unconditional quadratic coefficient theorem from the two-input classification. Clarifies the translated-cover and twist estimates and the arithmetic inputs. Adds a split rank-four coefficient calculation in the projection height and checks parity and non-unimodular lattice restrictions.

[Journal v1](https://certxiv.org/abs/certxiv:2612.00100v1) · [journal v2](https://certxiv.org/abs/certxiv:2612.00100v2) · [PDF](serre/serre-v2.pdf) · [TeX](serre/serre-v2.tex) · [references](serre/refs.bib) · [script](serre/verify.py) · [output](serre/expected.txt)

## The eventual maximum of powers in arithmetic progressions

Distinguishes the effective and qualitative height inputs, clarifies the signed shift and weak abc premise, and checks the signed indicator formula directly. Strengthens the comparison across exponents after primitive compression and treats the range of very large exponents.

[Journal v1](https://certxiv.org/abs/certxiv:2612.00101v1) · [journal v2](https://certxiv.org/abs/certxiv:2612.00101v2) · [PDF](powers/powers-v2.pdf) · [TeX](powers/powers-v2.tex) · [references](powers/refs.bib) · [script](powers/verify.py) · [output](powers/expected.txt)

## What can an observation of a linear recurrence define?

Proves definability inclusion for constructible tests without effective Diophantine hypotheses. Separates computing witness formulas from deciding that they exist, and identifies the algorithms needed for uniform decision. Adds a many-time reduction and a fixed quartic family with computable proper slices of size at most one whose joint predicate can define multiplication.

[Journal v1](https://certxiv.org/abs/certxiv:2612.00102v1) · [journal v2](https://certxiv.org/abs/certxiv:2612.00102v2) · [PDF](clocks/clocks-v2.pdf) · [TeX](clocks/clocks-v2.tex) · [references](clocks/refs.bib) · [script](clocks/verify.py) · [output](clocks/expected.txt)

## A two-window converse for completed Euler products

Reduces the number of frequencies per scale for the entire criterion from O(R²) to O(R log(2R)) by using an analytic multiplier and periodization. Proves a matching grid bound for the rightmost zero or pole of a quotient when the window autocorrelation is positive and real analytic in the interior. The prime-power cutoff is unchanged. States the measure and window hypotheses, adds a finite-scale obstruction and overlapping-atom checks, and clarifies the primary references.

[Journal v1](https://certxiv.org/abs/certxiv:2612.00103v1) · [journal v2](https://certxiv.org/abs/certxiv:2612.00103v2) · [PDF](spectrum/spectrum-v2.pdf) · [TeX](spectrum/spectrum-v2.tex) · [references](spectrum/refs.bib) · [script](spectrum/verify.py) · [output](spectrum/expected.txt)

## How to reproduce the finite checks

Run `python3 -I -S -B check_editions.py` from this directory. The program checks the version links and 20 file digests, then runs the four scripts with the Python standard library. The angular quadrature is numerical. The sampling theorem and logical reductions are written arguments. The repository’s existing central Lean catalog and replay manifest are unchanged.
