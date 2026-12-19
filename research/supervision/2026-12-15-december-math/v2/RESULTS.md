# What the second editions establish

These are the claims made in the manuscripts. Each link points to a proof and its own hypotheses. The author is Willy Nilsson, who directed the research. ChatGPT carried out the work. The articles do not establish priority, and their repository checks cover only finite computations.

## Definability and the cost of constructing a definition

[Theorems 1.1 and 1.2](clocks/clocks-v2.pdf) concern two sorts, nonnegative integer time with addition and order, and algebraically closed data. A primitive asks a constructible question about linear recurrences at one time. Whether one finite library of such questions can express another has a computable answer. The invariant is either the top case, where multiplication of times is definable, or a rational subspace of the multiplicative group of algebraic numbers modulo torsion, tensored with the rationals. Subspace inclusion decides expressive inclusion.

The proof needs no effective Diophantine bound for that comparison. Uniformly producing definitions in all affirmative cases is equivalent to computing the zero sets of integer recurrences. The converse reduction applies a putative compiler to the single Boolean predicate that a recurrence vanishes. Its invariant is zero. Eliminating the field sort from the resulting definition gives a Presburger formula for the zero set. Uniformly deciding the full theories on the power side additionally requires computing the solution cosets of character equations. Nested exponential tests are a separate extension under a stated Schanuel input.

The many-time result gives a sufficient condition for freezing arguments. There is also a fixed quartic family in which fixing even one argument allows at most one tuple, computable from that argument. Yet deciding whether the joint relation is definable using its proper slices is impossible. Encoding a whole Diophantine witness in disjoint intervals forces the singleton property without losing the square graph. This strengthens the [earlier finite-slice construction](../MULTICLOCK.md). The construction gives no conclusion about minimal arity.

## The projection height and the logarithmic coefficient

[Theorems 1.1 and 1.2](serre/serre-v2.pdf) separate an unconditional calculation on quadrics from the general classification conditional on uniform Mordell over the rationals and bounded-degree truncated Vojta. With the height of the target given by its primitive coordinates, the proposed formula for a fixed cover of degree at least two in dimension $n\ge2$ is

$$N_f(B)=c_f B^n\log B+O_f(B^n).$$

For the projection $y^2=x_0^2+x_1x_2$ in dimension two, the coefficient is $(3\sqrt2-\log(1+\sqrt2))/\zeta(2)^2$. In the determinant coordinates the two diagonal entries must have the same parity. The eight equal angular sectors and that parity constraint both matter. The verification script compares parameter counts to direct counts and checks the integral numerically by polygon clipping. The quadrature is a consistency check. The integral is evaluated symbolically in the proof.

## When only two or three powers fit

[The progression paper](powers/powers-v2.pdf) distinguishes eventual maxima for a fixed exponent from a uniform bound when the exponent varies. Assume the paper's weak radical bound R with multiplier $C$. For $k\ge4$ with $2^{4k-15}>C^4N^{27}$, an $N$-term progression can contain at most two nonnegative powers, or three signed odd powers, subject to the trivial cap $N$. The progressions starting at zero or at minus one with step one attain these counts. The multiplier matters. The result gives no practical numerical cutoff without it.

The eventual fixed-exponent result uses the stated height inequality, with R providing an alternative for $k\ge4$. The proposed exception algorithm needs the effective form of the height inequality. Its full run and numerical thresholds remain outstanding.

## Frequency sampling

[Section 5](spectrum/spectrum-v2.pdf) uses a multiplier of the form $\exp(-\cosh(t/A)/R)$. It tends to one on bounded frequencies while suppressing the high-frequency tail even after paying for the exponential growth of the initial distribution. Bounds on a complex strip control errors from periodizing the inverse transform. At scale $R$, a mesh of width $\pi/(4R)$ out to $C\log(2R)$ now uses $O(R\log(2R))$ samples. The corresponding rightmost-divisor result for quotients has an extra interior analyticity assumption on the autocorrelation.

The criterion still needs unbounded scales and, for the Euler-product application, prime powers up to $e^{2R}$. It distinguishes sign, continuous mass and nonintegral multiplicities. It does not assert that a new family satisfies a Riemann hypothesis.
