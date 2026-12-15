# What remains visible after we forget the order?

Research record for 15 December 2026. Willy Nilsson directed the work. ChatGPT developed the arguments, drafted the manuscripts and ran the computations. The claims here are proposed written proofs. AI review and the checks below leave mathematical correctness and priority open to independent assessment.

The [second edition of Recovering time](https://certxiv.org/abs/certxiv:2612.00109v2) includes the one-coefficient theorem on page 16. The [revision record](time/v2/decision.json) pins its submission files. All first editions remain public. The journal replayed the finite computations for [recurrence predicates](https://certxiv.org/abs/certxiv:2612.00109v1), [squares](https://certxiv.org/abs/certxiv:2612.00108v1) and [return times](https://certxiv.org/abs/certxiv:2612.00107v1) at TCB-2. The [publication decisions](decisions.json) record the source commits and submitted file digests, including the stronger prepublication update to the recurrence article. The exact publication records are in the [edition ledger](../publications.json).

## Fixed formulas and the second Turing jump

[The exact coefficient theorem](https://certxiv.org/abs/certxiv:2612.00115v3) extends the earlier power-input reduction to the natural coefficient itself. It gives a unique full solution on every accepted input. The [revised article](decision/entry-v3/one-entry-v3.pdf) and [formal composition](decision/lean/FixedQuery/Article.lean) specify the distinct uniform and sparse claims.

The [one-call supplement](decision/one-call.pdf) and [Lean proof](decision/lean/FixedQuery/One.lean) improve the compiler lower bound to a single solver request. The program theorem is unconditional. The recurrence application now has an explicit [marked arithmetic representation](decision/lean/FixedQuery/Marker.lean). See [the oracle classification and outstanding assumptions](decision/oracles.md).

The [companion paper](https://certxiv.org/abs/certxiv:2612.00110v6) and [three-column solver](decision/README.md) address the difference between changing one coefficient and changing a target. Every fixed first-order query for the range of $n2^n$ is proposed to be recursive, with second-jump degree for sentence truth and compilation. Replacing the list by $n2^n+n$ makes multiplication definable. The [full text](decision/v8/fixed-query-v8.pdf) treats arbitrary quantifier alternations, the unique-witness construction and which hypotheses are needed for more general recurrence ranges. The [review and tests](decision/README.md) distinguish code replay from proof checking.

The [formal project](decision/lean/README.md) proves Theorem 1.3 in positive existential syntax. The [eighth edition](decision/v8/fixed-query-v8.pdf) includes a proof of [recursiveness at every arity](decision/lean/FixedQuery/FixedDecider.lean) and a [multitape time lower bound](decision/lean/FixedQuery/TapeCost.lean). The [coded formula theorem](decision/lean/FixedQuery/SentenceDegree.lean) gives exact Turing degrees. The nonadaptive upper reduction and the polynomial-time guarantee remain open in Lean. [Theorem 8.4](decision/minimax.md) identifies the optimal asymptotic error for revising a solver on the initial-segment family, with the marked representation now supplied. [The combined Lean statement](decision/lean/FixedQuery/Numerical.lean) treats the actual numerical formulas.

## Main result

The predicate in [Recovering time](time/v2/recovering-time-v2.pdf) answers just one question about a natural number. Does it occur in any of several integer linear recurrence sequences? Order, labels, multiplicities and all negative values have disappeared. For simple recurrences the proof recovers the full consecutive states of every branch that contributes infinitely many nonnegative terms. This includes negative entries from those same branches.

The result gives an effective test of whether the fixed first-order theory with addition and this predicate is decidable. Split into progressions to kill torsion and ignore branches with only finitely many retained values. In each remaining irreducible factor of the nonconstant part, the largest root modulus must occur at just one root. Those positive dominant roots must generate a multiplicative group of rank at most one. A stronger structural comparison uses power classes and a group of ratios of logarithms. We have no general algorithm for the latter group inclusion.

A separate argument treats the repeated root in order two, including the open example $\{n2^n\}$ from [Karimov, Nieuwveld and Ouaknine, §1.4](https://arxiv.org/abs/2609.20415). The proposed reduction encodes arbitrary finite Diophantine systems using only positive existential tests. It would already rule out an algorithm for conjunctions of linear equations over the natural numbers in which selected variables must belong to this single set. Its key test identifies $2a^2$ by the first exponential hit of a second difference. A bound on the candidate offset replaces the minimum test in the positive existential version. The predicate still leaves multiplication on the underlying natural numbers undefinable.

This is a different language from [the previous recurrence paper](https://certxiv.org/abs/certxiv:2612.00102v2). There is no named field or index sort. The new paper uses classical inputs, independently of the December height and zero statements. It gives no general solution for arbitrary higher-order repeated roots, for monadic second-order logic with order alone or for effective enumeration of all exceptional clipped terms.

## Universality with one varying coefficient

[One varying matrix entry](one-entry.md) sharpens the positive existential result. Fix the number of variables, all rows, the right-hand side and the list of variables required to be of the form $n2^n$. Only one matrix entry varies. For a suitable fixed system, setting that entry to $2^t$ makes feasibility equivalent to halting of machine $t$ on the chosen input convention. The coefficient is an external input. The corollary gives a reduction, without a small explicit universal matrix. The [finite check](check_one_entry.py) tests the combination of alternative equation systems. The [full proof in version two](time/v2/recovering-time-v2.tex) is Theorem 7.5.

## Papers and computational evidence

| Source and PDF | Main claim | Replay scope |
| --- | --- | --- |
| [Recurrence v2 source](time/v2/recovering-time-v2.tex) · [PDF](time/v2/recovering-time-v2.pdf) | Theorem 7.5, fuller arithmetic estimates and the distinction between equality rays and retained values | [Program](time/v2/verify.py) · [output](time/v2/expected.txt). Additional affine tails, pool and selector checks |
| [Recurrence v1 source](time/time.tex) · [PDF](time/time.pdf) | The classification, state recovery and order-two reduction above | [Program](time/verify.py) · [output](time/expected.txt). Four-conjugate traces, hidden signed states, word decoding, pooled projections, carries and least witnesses |
| [Rational squares source](rudin/rudin.tex) · [PDF](rudin/rudin.pdf) | For $n$ rationals with doubling at most $K$, the square count is $O_K(\sqrt{n\log(2n)})$ under the stated rational height and Dedekind zeta inputs. The weighted fourth moment has logarithmic loss. The height input alone gives an arbitrarily small exponent loss. | [Program](rudin/verify.py) · [output](rudin/expected.txt). Finite-field shifts and a rank-three transfer, including weighted energies |
| [Return times source](orbits/orbits.tex) · [PDF](orbits/orbits.pdf) | Effective dynamical Mordell–Lang for split nonlinear rational maps with at most one postcritically finite wandering coordinate per degree, assuming effective rational truncated Vojta. Linear coordinates also use the stated Skolem algorithm. The polynomial extension names its own pair hypothesis. | [Program](orbits/verify.py) · [output](orbits/expected.txt). Specialized hits, forced primes, ramification, local inequalities and a finite cover |

These are separate contributions to the [earlier progression](https://certxiv.org/abs/certxiv:2612.00101v2) and recurrence programs. The square result controls the size of an additively structured ambient set. It gives no corresponding bound solely in terms of an arbitrary set of squares. The dynamics result leaves unrestricted postcritically finite maps open. The papers state each external input at the point of use and link the [December mathematics release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) or [Alpöge archive](https://math.mit.edu/~drew/alpoge-anon-claude/) where relevant. These upstream statements were used as supplied.

## Further research notes

* [Plane algebraic predicates](binary.md) proposes the exact first-order definability order for Boolean combinations of polynomial equalities on pairs. It includes a sharp degree-eight monotone example. The uniform decision problem retains the bivariate Diophantine obstruction.
* [Finite covers on toric varieties](cover.md) extends the projective-cover program to a proposed full logarithmic polynomial and power-saving error for finite Boolean cover events on smooth split projective toric varieties over the rationals. A separate reduction makes positivity of a secondary term for a double cover equivalent to rational Diophantine solvability. This is a decision equivalence, leaving that solvability problem open.
* [Distorted high zeros](spectrum.md) studies character separation under smooth changes of zero height and joint splitting distributions under exact limiting correlations. The stated Artin hypotheses and distinction between the two experiments are essential.
* [Additional orbit arguments](working/dynamics.md) include a later attempt to allow more power and Chebyshev coordinates. The additional claims are preliminary and received no second review. The compiled paper has the narrower scope stated above.
* [Repeated Pisot roots](working/pisot.md) explores an extension with irrational bases using trace rounding and two overlapping intervals. [A stronger variant](working/pisot-positive.md) uses positive existential tests for a nearby multiple and an exact square. Both remain separate proof candidates.
* [A shorter reconstruction proof](working/alternate-proof.tex) covers an unmixed nondegenerate signed sequence. This is an alternative section, excluded from the compiled paper.

## Review and handoff

The [admission record](admission.md) lists the closest comparisons and proof risks. Use Python 3.11 or later with its standard library. Run the following in this directory.

```sh
set -eu
python3 check_one_entry.py
for d in time time/v2 rudin orbits
do
  (cd "$d" && sha256sum --check SHA256SUMS && python3 verify.py | diff -u expected.txt -)
done
```

Compile each source with pdfLaTeX three times for cross-references. The file hashes identify the archived editions. These checks cover no proof in Lean and no theorem in full. Earlier journal versions are unchanged. The research supervisor owns external follow-up. The first independent review priority is the passage from individual occurrence tests to a common family in the reconstruction argument, followed by the repeated-root reduction and the proof of the torus sublevel estimate.
