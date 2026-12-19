# Moving indices in exact cancellations

Research note for the recurrence classification project. This is a written argument for review. The unrestricted progression question and the full degree classification are open.

## Reading guide

- Sections 3–8 prove the fixed-length result on individual exponential terms, classify the two exceptional types and give both identities.
- Sections 9–13 prove the three-observation result and reduce the remaining decision problem to a polynomial value at a rare positive time against one smaller observation.
- Sections 14–17 construct one integer recurrence for each r. Four observations suffice to violate a logarithmic gap on comparable scales. The progression exclusion there is restricted by scale.
- Sections 18–19A describe a substitute estimate for a common rotation, its computability consequence, and an exact numerical example.
- Section 20 gives the mathematical inputs.

The classification of possible root behavior does not determine the additive theory of the range. In particular a root capable of unbounded relative movement need not realize that behavior with the supplied polynomial coefficients and signs.

## Replay

Run from the extracted directory with Python 3.10 or later and SymPy. The recorded checks used SymPy 1.14.0. No external data or network requests are needed.

    python3 check_moving.py
    python3 classify_roots.py
    pdflatex -halt-on-error -interaction=nonstopmode moving-indices.tex
    pdflatex -halt-on-error -interaction=nonstopmode moving-indices.tex

The first command writes examples.json and recurrences.json and prints the expected checks.txt. The second prints the expected root_types.json. The file recurrences.json is needed only for the four interleaving examples in the second command. The finite checks cannot establish an asymptotic or computability result.

## Classifying a recurrence

The input convention for order d is

    u[n+d] = sum(coefficients[i] * u[n+d-1-i] for i in range(d))

Initial values start at index zero. For example, from Python in the extracted directory run

    from classify_roots import classify
    print(classify([3, -1], [2, 3]))
    print(classify([6, -25], [2, 6]))

The first example has the quadratic unit behavior, and the second has independent conjugates and bounded displacement. For each active irreducible factor the output includes its coefficients in descending order and its multiplicity. For the nonzero nontorsion factors the program counts ordered torsion pairs of conjugates using exact polynomial resultants and factorization over the rationals. Coefficient growth and factorization can be expensive on large inputs.

In recurrences.json the annihilator is stored in ascending powers including the leading one. To convert a record for classify, use

    coeff = [-c for c in record["ascending_annihilator"][-2::-1]]
    answer = classify(coeff, record["initial_values"])

The witnesses record bit lengths so the archive does not need to store very large integers. The check script recomputes all witness values and uses exact integer arithmetic.
