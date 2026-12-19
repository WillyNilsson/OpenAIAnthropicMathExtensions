# Multiplication from curved return sets in integer recurrence ranges

This folder contains a 28-page research draft for Willy Nilsson's recurrence classification project, the LaTeX source, a Python checker and its exact finite examples. The new proofs are for review. There is no Lean verification, independent expert assessment or claim of priority for the new mathematics.

## Reading guide

* Sections 2–10 build a finite-set coding theorem for torus visits, including a version for perturbed signs. Here dimension refers to the directions remaining after quotienting out translations that preserve the region.
* Sections 11–18 concern the paired example in Section 1 and a generalization to higher dimensions. The result requires an arithmetic input, described below. The strict exponent bound in Section 18 is sufficient. The draft does not claim it is necessary.
* Sections 19–26 give an independent route for a single range with a nonconstant polynomial part. The assumptions on the active roots and positivity in Section 19 matter. Section 26 gives an explicit order-seven example.
* Sections 27–28 list dependencies, proof steps recommended for scrutiny and the scope of the checks. The classification of arbitrary recurrence ranges remains open.

## Arithmetic dependency

Theorems 1, 4 and 5 use the integer form of the curve-period Subspace Theorem [CP] specified in Section 12. Theorems 2, 3 and 6 use only classical inputs. The upstream references are [OpenAI family 382](https://github.com/openai/math/blob/main/lean/docs/382.md) and [ApproximationAndSubspace.lean](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean), declaration `integer_subspace` with no finite places. The Git blob ID of the reviewed source file is `39015677d52b776faaa865abecef822794b4f269`. The branch links can change. The upstream proof has not been independently replayed for this draft. The passage to the particular estimates in Section 13 is a written mathematical argument.

## Reproduction

Use Python 3.10 or later with the standard library. Run from a writable copy of the extracted folder.

```sh
python3 verify.py
pdflatex -halt-on-error -interaction=nonstopmode curved-returns.tex
pdflatex -halt-on-error -interaction=nonstopmode curved-returns.tex
```

The Python command regenerates `examples.json`. Compare its terminal output with `checks.txt`. The rectangle check certifies the order of the required irrational cuts by bounding the error of rational approximations. The block checks use exact integers, including for proposed tuples that fail. The curved example uses Gaussian integer powers and certified square-root bounds. These finite checks cannot prove the infinite statements or establish the existence of the required thresholds.

The PDF can be read independently of the Python checks. Rebuilding requires a TeX installation with AMS classes, Latin Modern, microtype, mathtools and hyperref.
