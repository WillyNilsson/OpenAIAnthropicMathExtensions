# How often does a rational point lift through a cover?

**Research handoff, 15 December 2026.** Willy Nilsson directed and orchestrated the research. ChatGPT performed the mathematical, computational, internal review and writing work. These are exploratory written proofs, conditional on the specified arithmetic inputs. No formal certification, independent human review, priority claim or external submission has been made for these deductions.

## The main proposal

A rational point in projective $n$-space is represented by a primitive integer vector, up to sign. Its height is the largest absolute coordinate. Of the roughly $B^{n+1}$ points of height at most $B$, how many can be images of rational points under a fixed generically finite algebraic map of degree at least two from an integral variety?

[Serre's projective thin-set question, formulation and comparison](https://arxiv.org/pdf/2506.13471) asks for $B^n$ up to logarithmic factors. Buggenhout, Cluckers, Salberger, Santens and Vermeulen give that form in degrees at least four and improved estimates in degrees two and three. The proposed bound here, **for every fixed cover** over $\mathbb Q$, is
$$
 N_f(B)\ll_f B^n\log(2B).
$$
The double cover $y^2=x_0x_1$ attains this order for every $n\ge2$. The set of rational points lifting to it is especially simple. The product of the first two coordinates must be a square. Decomposing those coordinates by their common divisor explains the harmonic sum.

**The shortest review route is [SHARP.md](SHARP.md), [SERRE.md](SERRE.md) and [PROJECTIVE.md, §1](PROJECTIVE.md).** The remaining notes are not needed for this particular bound. The complete proof uses the bounded rational point count on higher-genus curves from [Alpöge, the anonymous collaborator and Claude, project 08](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-08/src/Statements/UniformMordellCount.lean) and [Goel, Theorems 1.1 and 1.2(2)](https://hexagonmath.org/pdf/2612.01636v1), conditional on [OpenAI's effective truncated Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex). These results are premises. No verification status carries over to the deductions here.

Fix one unramified point before drawing the lines. All the curves above those lines now have the same points over infinity, defined over a single field. For the integral coordinate on each line, bad reduction and possible contacts with those points are controlled by prime divisors of one polynomial in the line parameters. Goel's estimate makes the cost of those primes small enough to average. A direct count handles the quadratic case with only two poles. Choosing an origin from an unknown rational lift at the outset can lose this uniform control.

## The stronger classification and its risks

[The proposed classification](CLASSIFICATION.md) identifies precisely when the extra logarithm is needed. In dimension at least two it occurs for covers birational over the target to a double cover given by a quadratic form whose full equation has split rank three or four. All other covers have the proposed bound $O_{f,k}(T^n)$. This uses the genus-one refinement below. The easier single-logarithm bound above is independent of that refinement.

For geometric genus $g$ on a general line, the proposed refinement over each fixed number field replaces $B$ by relative height $T=B^{[k:\mathbb Q]}$. The table concerns geometrically integral covers in dimension at least two. In the other case the smooth open has no rational points.

| General line section | Proposed upper bound | Where to test it |
|---|---|---|
| $g\ge2$ | $O_f(T^n)$ | [Bertini and uniform Mordell](PROJECTIVE.md) |
| $g=1$ | $O_f(T^n)$ | [Hesse powers and twists](NO_LOG.md), [field extension](NUMBER_FIELDS.md). Review the coefficient independent of the number of marked points. |
| $g=0$, degree at least three | $O_f(T^n)$ | [Minimal-degree geometry](MINIMAL_DEGREE.md). [An alternative over the rationals](PENCILS.md) splits coordinates by height. |
| $g=0$, degree two | $O_f(T^n\log(2T))$ | [Quadric cones](SHARP.md), [ideal and unit count](NUMBER_FIELDS.md) |

The genus-one refinement is more delicate than the single-logarithm argument. [Fixed poles and divisor averages](LOG_POWER.md) give another route in genus zero. [Affine targets](AFFINE.md) explain why the number of distinct poles matters when the hyperplane at infinity is prescribed. A polynomial with just one pole can have many more hits. The bound over all fixed covers does not provide a uniform constant for arbitrary coefficients.

## Another way to remove the coefficients

For a map that can change with the length of a progression, many distinct lifted terms put a point on one fixed family of varieties. The goal is to control the coefficient height by the logarithmic height of the indices. The following tests of that idea have different dependencies.

* [Exact eventual maxima for powers](POWERS.md) needs just six distinct lifted terms for the height step. For each fixed exponent the proposed solution to Hajdu–Tengely Problems 1 and 2 uses [the family-height lemma in §2](UNIFORM_HILBERT.md) and their limiting-density classification. For squares the window $1,25,49,\ldots$ wins at every sufficiently large length, possibly in a tie. The argument gives no numerical starting length. The extra comparison over all exponents uses the rational abc input.
* [Powers in number fields](POWER_FIELDS.md) distinguishes a rational zero index from an irrational one. [Quantitative Hilbert irreducibility](UNIFORM_HILBERT.md) proposes $O_{r,D,l}(N^{r-1/2})$ exceptional specializations in a product of length-$N$ progressions for bounded polynomial degree $D$ and field degree $l$. The cubic geometry and specialization of the resolvents deserve separate scrutiny.
* [Polynomial maps](POLYNOMIAL_IMAGES.md), [rational maps](RATIONAL_IMAGES.md) and [elliptic sources](ELLIPTIC_IMAGES.md) seek a coefficient-independent classification by degree, poles and genus. The last note's proposed stable-map estimates are the least secure geometric step. They have no role in the short projective proof or the exact maxima for powers.

## Reproduction and review

Run these commands from this directory with Python 3.12.

```sh
python3 -I -S -B check_slices.py | diff -u slices-controls.txt -
python3 -I -S -B check.py | diff -u powers-check.json -
```

[The projective controls](check_slices.py) compare direct counts and divisor parametrizations, local quadratic counts and two-pole denominator identities, finite-field ranks and a primitive Segre parametrization. At height 128 the positive primitive cone image in dimension two has 35,955 points. The squarefree subset used for the lower bound accounts for 24,112 of them. The subset is sufficient for the order of growth and misses valid points with a nonsquarefree gcd. [The power controls](check.py) include 36,400 progressions, 397,312 span comparisons and an explicit tie away from a jump. These finite checks cannot prove a height estimate or an asymptotic result.

The supervisor should direct the short projective proof and the six-hit argument to separate readers first. The most useful falsification tests are a line where a claimed integral lift reduces to a marked pole outside the proposed primes, a missing exceptional set in the height descent, or a family evading the fixed-density gap. The notes preserve the earlier subpolynomial argument to distinguish the dependencies. All decisions about a scientific edition remain with the designated supervisor.
