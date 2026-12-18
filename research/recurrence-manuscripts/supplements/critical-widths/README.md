# Critical widths and hidden indices in recurrence ranges

This folder contains a 25-page research draft for Willy Nilsson's recurrence classification project. Read the PDF first. The TeX source, Python diagnostics, sample output and previous project notes are supplied for review. These are written arguments with explicit inputs. The new proofs have not been independently reviewed or verified in Lean. No claim of priority is made.

## Key distinctions

* Theorem 1 concerns a particular family of first-order formulas. Its exponent bound is a bound for the version with a constraint on the correction times. The exact case at exponent 2/3 is open. The stronger obstruction at exponent 1 still allows corrections on very small scales relative to the main times. Failure of the formula alone does not determine the truth degree.
* Sections 13–15B concern Haar-almost every pair of angles. In particular at exponent 1 the hit count grows logarithmically while nonconstant six-term progressions eventually disappear. These conclusions do not automatically hold for a fixed pair of algebraic circle points.
* Sections 16–18 and 20–21 connect hidden numerical indices with the number of small signed sums of large observations. Section 20 assumes a computable predicate and, at each fixed cost, only finitely many signed outputs persisting on every tail. It concerns a separate program for each fixed query. Section 19 has an extra arithmetic hypothesis.
* The earlier [state recovery argument](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/c342886bfd0683095bbe7520905195574f160194/research/two-power-degree/Recovery.md) concerns vectors of values. The distinction between observation vectors and ordinary time indices matters throughout.

## Arithmetic dependencies

The [OpenAI family 382 overview](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/382.md) links the statements. Source declarations were inspected at commit d8a83e95f2784780115951f4e26343f0de305676.

* [CP] uses [ApproximationAndSubspace.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean) with blob ID 39015677d52b776faaa865abecef822794b4f269. The main curve argument uses the integer theorem with no finite places. Section 19 uses the projective theorem via [P].
* [LI] uses [NumericalPeriods.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean) with blob ID 8858fff3236e97953124bef574489c8695605546. Only the strengthened exclusion at exponent 1 uses this additional result.

The upstream proof dependencies have not been independently replayed or audited in this work. The draft states the arithmetic inputs as hypotheses.

## Reproduction

Run in a writable extracted folder with Python 3.10+ and a TeX installation including AMS classes, Latin Modern, microtype, mathtools and hyperref.

```sh
python3 -I verify.py
pdflatex -halt-on-error -interaction=nonstopmode critical-widths.tex
pdflatex -halt-on-error -interaction=nonstopmode critical-widths.tex
```

The Python script regenerates examples.json. Its terminal output should agree with checks.txt. All finite hit decisions through one million use certified integer enclosures, cross-checked against exact Gaussian powers through 2000. It tests increasing six-term arithmetic progressions with positive step and counts uncorrected endpoint differences. The checks do not test the quantifier over every threshold or verify the infinite proofs.
