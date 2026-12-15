# Every fixed query is computable, but the theory needs two jumps

[Read the paper on certXiv](https://certxiv.org/abs/certxiv:2612.00110v1) · [PDF](fixed.pdf) · [LaTeX](fixed.tex) · [publication decision](decision.json) · [admission and audit](ADMISSION.md)

Willy Nilsson directed the research. ChatGPT and Codex developed the proofs, software and manuscript. These are proposed written results. The journal replayed the finite checks at [729315dd9d](https://github.com/WillyNilsson/math-extensions-certxiv-2026-12-15/tree/729315dd9db1817355f30c0fe9f8f357e6c47d6b/frontier/decision). No independent human review, priority determination or proof-assistant verification of the full arguments is claimed.

## What changes when you add the index?

Suppose a program can add natural numbers, compare them and ask whether a number occurs in a given list.

| List | What the proposed proof gives |
| --- | --- |
| $0,2,8,24,64,160,\ldots$, the values $n2^n$ | Every fixed first-order question has an algorithm for all numerical inputs. Producing the algorithms uniformly requires the second jump. |
| $0,3,10,27,68,165,\ldots$, the values $n2^n+n$ | Three consecutive readings recover the actual index. A fixed formula defines multiplication, so even the halting set can be defined. |

The distinction is between fixing a formula and fixing its inputs. In [the earlier construction](https://certxiv.org/abs/certxiv:2612.00109v2), changing a matrix coefficient changes the formula. Varying the right side is a numerical input to a fixed formula. Section 2 reduces arbitrary alternating quantifiers to a question about an infinite word. The upper bound in Section 3 applies to finite families of integer recurrence ranges with only simple roots of unity. Section 8 shows that no one computable time bound covers every fixed query, even with one alternation. Each individual question still has its own computable bound.

## Adversarial review of the starting claims

| Claim reviewed | Stress point and disposition |
| --- | --- |
| Theorem 3, unique witness | [Section 6](fixed.tex) uses the single-fold **exponential** theorem of Matiyasevich. The paired readings, strictly ordered cumulative gaps and the equation $D=C+B^C$ leave no free padding. Each square displacement is unique. All intermediate gates and auxiliary variables are required. No defect found. |
| Theorem 5, infinite entry | Proposition 7.1 uses simultaneous row signs. If only finitely many inputs are accepted, uniqueness prevents infinitely many different paddings for one input. Conversely unbounded inputs force the least index to grow. This is a result about specified rows regardless of elimination strategy. |
| Theorem 6, compilation | Section 7 works with any compiler returning ordinary total programs. A compiler oracle first decides nonemptiness at zero, then uses that recovered halting capability to ask whether a search for a rejected target terminates. The second step would be invalid for outputs allowed to retain the oracle. |
| Upper bounds | A single cut serves all rows. Keep original nonnegativity when projecting signed sequences. In the alternating proof, the nearest retained point fixes the eliminated block. Recompute the entire finite automaton run on each estimated cut. Resuming at an old state would invalidate the proof. |

The original finite controls reproduced exactly, including 5,360 compiler queries and 251,900 candidate exponents. The public tests below are a separate implementation. The arithmetic proof is an existence result. It supplies no small explicit universal matrix.

## Use the solver

The new [compiler](front.py) and [table algorithm](three.py) accept up to **three** restricted columns with arbitrarily many ordinary columns. All unknowns are natural numbers including zero. Targets and matrix entries are signed integers. Column indices start at zero. Preprocessing may be expensive.

```python
from front import solver

accepts = solver([[1, -3, 0], [0, 1, -1]], [0, 1], B=2)
print([b for b in range(16) if accepts([0, b])])  # 0 through 8
```

[Three-column proof and genuine three-column example](three.md) · [Uniform time bound without ordinary columns](fast.md) · [Up to five restricted columns with a halting oracle](k5.md). The last two are additional written arguments. The optimized complexity bound describes a refinement beyond the accompanying implementation. Ordinary compilability for all four-column systems remains open here.

[Comparisons on named indices](sign.md) are a different problem. Once ordinary addition of indices is available, a single four-term relation suffices for multiplication by 28 uses of the same comparison. This result gives no four-column hardness for unnamed values.

## Reproduce the checks

Use Python 3.10 or later in this directory.

```sh
set -eu
sha256sum --check SHA256SUMS
python3 bundle.py | diff -u verify.py -
python3 -I -S -B verify.py | diff -u expected.txt -
python3 -I -S -B -O verify.py | diff -u expected.txt -
```

[Compiler tests](three_checks.py) cover 750 target queries and 263,424 signed triples. [Marker tests](markers.py) evaluate large witnesses in sparse form, including deliberate errors. [Block tests](blocks.py) exercise cancellation, projection, synchronized runs on periodic words and drift recovery. [Index tests](sign_controls.py) include 5,000 multiplication examples. [Exact output](expected.txt) records the scope. Typeset the paper with three passes of pdfLaTeX.

## Handoff

Independent review should start with Lemmas 2.2–2.3 and 3.1, then the uniqueness dependency in Theorem 6.1 and the self-input argument in Section 8. The first formalization target is the square lemma together with the recovery of the index from the perturbed sequence. The unrestricted four-column problem is a separate open direction. No claim in the existing formal corpus changes.
