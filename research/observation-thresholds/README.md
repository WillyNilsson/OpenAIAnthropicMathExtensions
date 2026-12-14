# What can observers infer about Bell extraction?

**Working research record.** [Read the proof](observation.pdf) or inspect the [TeX source](observation.tex). The main theorem has a written argument and small exact tests. Its novelty and the full proof await independent review.

## The claim to test

Two laboratories receive a known pure source and want a maximally entangled vector of their full local dimension. There are $h$ separate helpers. In a different experiment an observer gets $k$ identical preparations with unknown local bases held fixed across the preparations. All collective measurements are allowed.

Fix any finite $k$. One source can work with certainty. Another can have the same eigenvalues across **every** cut, agree on **every** such $k$-copy observation, and approach the following worst possible squared fidelities.

| Separate helpers | Infimum for the second source |
| ---: | ---: |
| 1 | $1/2$ |
| 2 | $1/4$ |
| 3 | $1/8$ |
| $h$ | $2^{-h}$ |

The guarantee holds even if every outcome counts. The examples approach it even if the second source can select its most favorable outcome regardless of probability. The examples change with $k$ and may require enormous dimensions. They need a fixed partition into laboratories. Joining helpers can improve the guarantee for the very same state.

## Where to start checking

- Section 7 is small. Each terminal has dimension 8 and there is a three-dimensional helper. The first three orders agree. The fourth order separates the pair. One gives the exact target every time. The other cannot exceed $7/8$ even with postselection.
- Sections 4–6 contain the most delicate inference. Bell factors amplify some permutation moments but leave a whole family unchanged. Exterior multiplication and anticommuting matrices control those remaining moments. Two finite interpolations give exact agreement. Check the order in which the large integers are chosen, including clearing denominators.
- Section 2 gives the lower bound and a version for small errors without assuming one common truncation of incompatible cuts.
- Section 3 sharpens the single-helper guarantee using the rank of the helper marginal. Section 8 limits how long a gap can stay hidden with fixed helper ranks. Section 9 applies the same argument to the ratio of noncommutative and ordinary matrix rank.

The work extends the questions in [graph entropy](../../notes/graph.tex) and [separate helpers](../../notes/assistance.tex). The underlying results on stochastic rank, local invariants, operator spaces and matrix blow-ups have their own authors. The references and the division of contributions appear in the proof. Neither an established priority claim nor an independent human review is implied.

## Replay

From this directory, in Python 3.11 or later, run

```sh
python3 -I -S -B check.py
```

This uses only the standard library. The direct computation of both 64 by 64 density matrices uses quadratic integers. A second calculation contracts permutation cycles. The script checks exact identities on small examples, including 82 contractions against a separate expansion in matrix entries and the single-cycle interpolation coordinates through five copies. It does not construct the full general pair in memory. An executable test at fixed order cannot replace the proof for all orders.

The PDF can be rebuilt with Tectonic and its standard TeX bundle from this directory. The supplied PDF is a working document outside the project's registered manuscript set. No article has been submitted from this work.

```sh
tectonic --untrusted --keep-logs observation.tex
```

Research directed by Willy Nilsson, with mathematical development by ChatGPT/Codex and Claude Fable 5.2. The work is part of the task [on observation thresholds](../tasks/2026-12-14-observation-thresholds.json).
