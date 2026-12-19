# Alpöge research project: effective cancellation, Skolem, and extension work

Research checkpoint: 15 December 2026, Europe/Stockholm.

Mathematical investigation and code: ChatGPT, under Willy Nilsson's direction.
The upstream mathematics belongs to Levent Alpöge, the anonymous collaborator,
and Claude, with independent verification reported by Andrew Sutherland.

## Findings and scope

The strongest concrete direction investigated in this branch is the transition
from an ineffective finiteness theorem to an algorithm with a guaranteed stopping
point. The source provides more than a yes/no solution to the Skolem problem:
it provides a computable decomposition of all zero indices of an integer linear
recurrence into a finite set and finitely many arithmetic progressions.

Reading the proof dependencies reveals a much shorter mathematical mechanism
than the machine-generated names suggest. A height inequality for a vanishing
exponential sum forces at least one ratio of bases to have small height. A
non-torsion height gap then bounds the exponent. Polynomial coefficient heights
grow logarithmically in the exponent, so they cannot sustain cancellation at
arbitrarily large indices. Root-of-unity ratios explain the periodic exceptions.

This checkpoint contains:

1. A direct audit of the published Skolem statement and its limitations.
2. An exact source map for that cancellation mechanism.
3. An extension to arbitrary moving coefficients with an effective sublinear
   height bound, including an explicit square-root/logarithm envelope.
4. Six kernel-checked original Lean transfer lemmas for the extension's real
   inequalities. The number-field cancellation theorem remains an explicit
   hypothesis of these lemmas; this is not an end-to-end recheck of the archive.
5. An exact compiler from polynomial observations of rational affine systems
   to integer recurrences, including rational and singular systems.
6. A finite-state selector corollary giving effectively automatic zero sets,
   and an exact worked example whose zero set is not semilinear.

These are reconstructed consequences and new work products, with novelty
unestablished. They are not being presented as a new major theorem independent
of the Alpöge–Anonymous–Claude results.

## 1. What the published Skolem statement actually says

Source: [SkolemProblem.lean](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/logs/SkolemProblem.lean),
with verification record [project-03](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html).

The state update shifts an integer vector of length N and appends the specified
integer linear combination of its coordinates. Its coefficient order is newest
term first. The list API pads missing initial coordinates by zero. No simplicity,
nonzero constant coefficient, or non-degeneracy restriction appears in the
general zero-decision statement.

The target includes a computable zero decision, a computable semilinear zero-set
representation, an explicit bounded-zero search theorem, and eventual
periodicity after an explicit threshold. The positivity clauses have additional
simple-recurrence hypotheses. They do not establish unrestricted Positivity.

The displayed `sorry` in this published statement file is a challenge placeholder.
The solution is supplied by `Statements/SkolemProblemProved.lean`; its final
declaration is `w106464.w765667`. The independent verification record identifies
that declaration as the proof of `SkolemProblem.Statement`.

The exact terminal proof combines seven previously proved declarations. It also
proves that the readable statement definitions coincide by reflexivity with the
machine-named definitions used by the proof. Thus this is a particularly clean
statement to audit semantically: the integer transition and its zero test are
explicit, finite, and standard.

### Important distinction about decision problems

For rational affine dynamics with polynomial equality targets, the reduction in
Section 5 establishes a full consequence of the general Skolem statement.
For arbitrary inequalities, general Positivity is an additional problem. A
Skolem-hardness reduction in the literature is not automatically an algorithm
in the opposite direction. Nothing here resolves arbitrary nonlinear programs,
arbitrary switched products of matrices, continuous time, or general real inputs.

## 2. Source map and compact proof reconstruction

All paths below are relative to the original archive's
`Arithmetic/project-03/src/`. The parent investigation verified the original
archive checksums. These notes describe that source, not a reconstruction of a
proof from theorem names alone.

| Source location | Declaration | Mathematical role |
| --- | --- | --- |
| `P/M47247.lean` | `w819823`, `v818239` | Affine and projective logarithmic heights |
| `P/M41196.lean` | `w716406`, `w518217` | Effective generalized abc inequality for nondegenerate zero sums |
| `P/M35475.lean` | `w864747` | Pair-height bound for a vanishing exponential sum |
| `P/M99562.lean` | `w662029` | Derives the pair-height bound from generalized abc |
| `P/M35475.lean` | `w059143` | Effective positive height gap for non-torsion elements |
| `P/M09757.lean` | `w011300` | Supplies the height-gap theorem |
| `P/M18667.lean` | `w781877` | Converts the pair-height bound into a polynomial-exponential zero bound |
| `P/M44426.lean` | `w339044`, `w955737` | Exact zero-bound specification |
| `P/M15024.lean` | `w425891`, `w464577` | Explicit six-level exponential-tower coefficient for that bound |
| `P/M75280.lean` | `w525530`, `w713967`, `w313933` | Torsion classes, zero persistence, and removal of zero roots |
| `P/M37253.lean` | `w834879`, `w818462` | Assembles eventual periodicity and a finite search cutoff |
| `P/M74068.lean` | `w433524` | Explicit integer-recurrence zero cutoff |
| `P/M72402.lean` | `w826278`, `w215774` | Primitive recursiveness, then computability, of the cutoff |
| `P/M44661.lean` | `w695144` | Explicit eventual periodicity |
| `P/M59839.lean` | `w633003`, `w094446` | Decidability and computable zero-set output |

The namespace of the machine-named recurrence declarations is
`w439130.v447140.v804606`.

### The arithmetic mechanism

Let K be a fixed number field, d its degree, h the absolute logarithmic height,
and Δ_K its discriminant. Write

\[
\sum_{i=1}^{m} c_i\beta_i^k=0,
\qquad \beta_i\ne0,\qquad(c_1,\ldots,c_m)\ne0.
\]

The source's pair-height statement gives two different indices i,j with nonzero
coefficients for which

\[
|k|h(\beta_i/\beta_j)
\le 2(m^2+2)\sum_{\ell=1}^{m}\bigl(h(c_\ell)+h(\beta_\ell)\bigr)
+A_{m,d}(1+\log|\Delta_K|).
\tag{1}
\]

Here A_{m,d} is explicitly obtained from the generalized abc bound by taking a
finite maximum over smaller dimensions. The coefficient 2(m²+2) is not being
claimed optimal.

The proof first chooses a minimal nonempty vanishing subsum. If it has two
terms, their quotient is −1 and elementary height identities suffice. For a
larger subsum, generalized abc bounds its projective height in terms of its
radical. The finite places contributing to the radical are among the places
where a coefficient or a base fails to be a unit. This bounds the radical by
twice the sum of those affine heights. Finally

\[
h((\beta_i/\beta_j)^k)=|k|h(\beta_i/\beta_j)
\]

converts the projective estimate into (1).

For the ordinary Skolem problem, one writes a recurrence as

\[
u_k=\sum_i P_i(k)\beta_i^k.
\]

Assume for the moment that no quotient β_i/β_j is a root of unity. The effective
height gap supplies δ>0 with h(β_i/β_j)≥δ. Polynomial evaluation has a height
bound of the form

\[
h(P_i(k))\le h(P_i)+e\log(|k|+1)+\log(e+1),
\]

where e bounds the polynomial degrees. Therefore a nontrivial zero satisfies

\[
|k|\le a+b\log(|k|+1).
\]

The source then uses the elementary implication

\[
u\ge0,\ b\ge0,\ u\le a+b\log(u+1)
\quad\Longrightarrow\quad u\le2a+b^2.
\]

This is the useful intellectual compression: a small collection of height
inequalities changes the qualitative finiteness result into an explicit
stopping rule. This does not explain the deepest upstream proof of generalized
abc or effective subspace theory; that foundational problem remains separate.

### How the periodic part is recovered

Ratios that are roots of unity are dealt with by residue classes modulo a common
multiple of their orders. On each class, equal exponential bases are combined.
The remaining distinct bases have no root-of-unity quotient. Beyond the computed
cutoff a zero therefore means that the entire residue-class exponential polynomial
is identically zero. This yields arithmetic progressions of zeros.

The source explicitly handles recurrences whose characteristic polynomial has a
zero root by dropping an initial coordinate and reducing the order. Consequently
the general algorithm does not divide by a possibly singular transition matrix.

### A complexity observation

The published cutoff is built from a fixed composition of additions,
multiplications, powers, and factorials, including a tower of fixed height.
`M72402.lean` proves primitive recursiveness, not merely computability, of that
function. Since factorial and exponentiation are elementary functions and
the recurrence values grow at most exponentially in the index, exact bounded
search also gives an elementary-time decision procedure in the standard bit
model. This means some fixed-height exponential-tower upper bound in input length.
No optimized tower height or practical implementation is claimed here.

## 3. Extension: effective moving coefficients

This is an independently developed consequence of (1). Its novelty has not been
established. The relevant historical setting includes moving-target variants of
the Subspace Theorem, so it should not be advertised as a wholly new principle.

### Proposition: a general cancellation cutoff

Fix nonzero algebraic bases β_1,…,β_m in a number field K. Assume no quotient of
different bases is a root of unity. Let c_i(n) be arbitrary elements of K, with
not all c_i(n) zero at the index in question. Put

\[
H(n)=\sum_i h(c_i(n)),\qquad C=2(m^2+2),
\]

and choose an effective rational δ>0 below every h(β_i/β_j). For m≤1 there is
no nontrivial cancellation, so assume m≥2. Define an effective upper bound D by

\[
D\ge C\sum_i h(\beta_i)+A_{m,d}(1+\log|\Delta_K|).
\]

Then a zero of Σ_i c_i(n)β_i^n satisfies

\[
\delta n\le C H(n)+D.
\tag{2}
\]

Proof: apply (1) at k=n and use the minimum pair-height bound. This proof allows
arbitrary dependence of c_i(n) on n. Polynomial dependence is not required.
The input data for an algorithm must include procedures computing the
coefficients and certified height bounds.

### Effective sublinear growth

Suppose a supplied computable modulus μ guarantees

\[
n\ge\mu(\varepsilon)\implies H(n)\le\varepsilon n
\]

for every positive rational ε. Choose a positive rational ε≤δ/(2C). Then
no nontrivial zero occurs when

\[
n\ge\mu(\varepsilon),\qquad n>2D/\delta.
\]

There are finitely many indices left to test with exact number-field arithmetic.
For a promise that c(n) is never the zero vector, this decides the whole zero
problem for this class of moving-coefficient sequences. If c(n) can vanish,
the result instead says that beyond the cutoff the zero set equals the set
where all coefficients vanish. That remaining predicate must be handled on its
own; it can encode an arbitrary computation.

### Explicit square-root and logarithm envelope

If

\[
H(n)\le a\sqrt n+b\log(n+1)+c,\qquad b\ge0,
\]

then every nontrivial zero satisfies

\[
\boxed{\delta^2n\le[C(a+2b)]^2+2\delta(Cc+D).}
\tag{3}
\]

Proof: log(n+1)≤2√n, so H(n)≤(a+2b)√n+c. Set
A=C(a+2b), B=Cc+D. Equation (2) gives δn≤A√n+B.
The square (δ√n−A)²≥0 and multiplication of the last inequality by 2δ give
δ²n≤A²+2δB. This proof does not estimate an asymptotic remainder.

For coefficients whose numerator and denominator sizes are bounded by
exp(a_i√n)(n+1)^{b_i} times a constant, an envelope of this kind can be supplied
directly. The arithmetic constant D may still be enormous. The extension's
significance is the stopping guarantee and its broader input class.

### Lean verification performed

`extensions/EffectiveCancellation.lean` proves six statements, including (3)
and its strict zero-freeness complement. All compiled successfully with
Lean 4.35.0 using the installed Mathlib subset. Every printed axiom dependency
is one of `propext`, `Classical.choice`, and `Quot.sound`.

The formal interface is `CancellationBound Z H δ C D`. It states that any zero
marked by Z obeys (2). The number-field theorem (1), the construction of δ and D,
the coefficient-computation interface, and a complete decision-procedure
formalization are not included in this compiled file. The file verifies the
new transfer inequalities with its arithmetic input visible as a hypothesis.

### Why an effective modulus is essential

There is a rigorous obstruction to weakening the algorithmic hypothesis to
merely H(n)=o(n), even for rational coefficients and fixed bases 2 and 3.

Given an arbitrary program P, compute whether it halts for the first time at
step n. At that index set (c_1(n),c_2(n))=(3^n,−2^n); at every other index set
(c_1(n),c_2(n))=(1,1). The coefficient vector is always nonzero. Its total
height is zero except at at most one index, so H(n)=o(n) for every P. But

\[
c_1(n)2^n+c_2(n)3^n=0
\]

at some index if and only if P halts. A uniform zero-decision algorithm for all
such presentations would decide the halting problem. The qualitative asymptotic
condition is therefore insufficient. Each individual sequence nevertheless has
some computable sublinearity modulus: if there is a spike at N, the constant
threshold N+1 works for every positive tolerance; if there is no spike, threshold
0 works. The obstruction is uniformity: no algorithm can extract a suitable
modulus from the program presenting the coefficients in all cases. The extension
theorem requires a supplied, effectively given modulus, not merely the existence
of one. That certificate is additional information.

Similarly, removing non-degeneracy permits infinitely many cancellations with
constant coefficients: 2^n+(−2)^n vanishes at every odd index. These are precisely
the torsion classes handled separately by the Skolem proof.

## 4. Finite-state selection: automatic zero sets

### Corollary

Let v_1,…,v_s be explicitly given integer linear recurrences, and let a(n) be a
finite-state output obtained from the base-b digits of n. Define

\[
u_n=v_{a(n)}(n).
\]

Using the published computable Skolem zero-set theorem, the set {n:u_n=0}
is effectively b-automatic: a finite automaton recognizing its base-b digit
representations can be constructed.

Proof: for each j, compute the semilinear set Z_j of zeros of v_j. An arithmetic
progression is recognizable in base b by tracking a residue and the finitely
many small exceptions. Therefore Z_j is effectively b-automatic. Intersect its
automaton with the selector predicate a(n)=j, and take the finite union over j.
These are finite automaton products and unions. This proof uses standard closure
properties and is not a claim that arbitrary state-dependent matrix products
are decidable.

A finite family of polynomial-exponential expressions, or finite-valued
modulation of fixed algebraic bases, fits the same argument after conversion
to integer recurrences. The output need not be semilinear.

### Exact example beyond semilinear sets

Let t(n) be the parity of the number of 1s in the binary expansion of n and set

\[
u_n=t(n)\bigl(9\cdot2^n-4\cdot3^n\bigr).
\]

The bracket vanishes only at n=2: for n≥2 it is
36(2^{n−2}−3^{n−2}), and n=0,1 are checked directly. Consequently

\[
Z(u)=\{n:t(n)=0\}\cup\{2\}.
\]

This is a binary automatic set. It is not ultimately periodic, hence not
semilinear in one dimension. To see the nonperiodicity, if t were eventually
p-periodic, for every sufficiently large k one would have
t(2^k−p)=t(2^k)=1. But the binary digits of 2^k−p are the k-bit complement of
p−1, so t(2^k−p) equals k−popcount(p−1) modulo 2. This alternates with k.
Changing a single index cannot restore eventual periodicity.

The supplied program constructs a recognizer for this set and checks it against
exact integer evaluation on 4,096 indices. The formula above is the all-index
proof; the finite test is a check on the implementation.

## 5. Exact affine-orbit compiler

File: `extensions/orbit_to_recurrence.py`.

Given a rational affine system

\[
x_{n+1}=Ax_n+b,\qquad x_0\in\mathbb Q^m,
\]

and a rational polynomial p of degree d, take the vector y(x) of all monomials
of total degree at most d. Its dimension is binomial(m+d,d). Substitution
defines a rational matrix L with y(Ax+b)=Ly(x), and a rational vector ℓ with
p(x)=ℓ^T y(x).

Choose positive integers q,s,r such that B=qL, w=s y(x_0), and a=rℓ all have
integer entries. Then

\[
v_n=a^TB^nw=rsq^n p(x_n).
\]

Cayley–Hamilton gives an integer linear recurrence for v. The positive scaling
preserves its zeros (and signs). The program also reduces the recurrence order
by checking an annihilating polynomial on the entire generated Krylov subspace.
That exact certificate establishes the relation at all indices, rather than
inferring it from a fitted prefix.

The general Skolem zero-set result therefore computes all times at which an
affine rational orbit meets a polynomial equality target. Several equalities
can be combined by a sum of squares. Complements and Boolean combinations can
be handled by effective operations on semilinear sets, so constructible equality
conditions are covered too.

The supplied rational implementation does not directly implement algebraic
number-field input. Mathematically one can restrict scalars to Q, express each
field-valued coordinate in a Q-basis, and replace a field equality by its rational
coordinate equalities. This avoids inappropriate assumptions about signs of
Galois conjugates. That number-field compiler is a concrete remaining task.

### Exact experiments

| Example | Lift dimension | Certified recurrence order | Observation |
| --- | ---: | ---: | --- |
| x→x+1, p=(x−5)(x−9) | 3 | 3 | Two prescribed equality hits |
| x→x/2+1/3, p=x−7/12 | 2 | 2 | Rational denominators and a hit at n=3 |
| A=diag(0,2), p=x_1 | 3 | 1 | Singular transient, then zeros forever |
| (x,y)→(x+1,2y), p=(x−3)²+(y−8)² | 6 | 5 | Simultaneous equality target |
| Rational two-amplitude rotation, p=xy | 6 | 2 | Bipartite pure-state rank-one condition |

All five examples passed exact polynomial-substitution identities,
Cayley–Hamilton identities, and whole-Krylov recurrence certificates. Each
also matched direct rational iteration for 80 indices. These computations
validate the reduction infrastructure; they do not execute the full general
Skolem search up to its enormous cutoff.

### Physics and computer science interpretation

The compiler can serve as an interface between exact mathematical theorems
and verification questions for rational discrete dynamics, including equality
thresholds in finite Markov chains and polynomial observations of linear systems.
In a finite quantum model whose evolution and initial data are algebraic,
rank and pure-state product conditions are polynomial equalities in real and
imaginary coordinates, so the same mathematical reduction applies after
restriction of scalars. For general channels, Jordan blocks are allowed.

For the two-amplitude example, the state is x_n|00⟩+y_n|11⟩ with a rational
orthogonal rotation. It is a product state exactly when x_n y_n=0. The compiled
integer observation has recurrence v_{n+2}=−14v_{n+1}−625v_n and initial values
0,12. This simple example is already tractable by elementary spectral arguments;
it is a demonstration of the interface, not a new physics discovery enabled
only by the full Skolem theorem.

Mixed-state separability and arbitrary inequality targets need additional care.
A polynomial rank test does not constitute a general separability algorithm.
Nothing here implies an efficient algorithm, scalable quantum simulation,
or a result about continuous Hamiltonian evolution at arbitrary real times.

## 6. Literature and novelty review

The investigation consulted primary publications and author-hosted sources.

* Bacik, Karimov, Luca, Nieuwveld, Ouaknine, Purser, Worrell,
  [A Survey of the Skolem and Positivity Problems for Linear Recurrence Sequences](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf),
  26 July 2026. Its recurrence closure results and discussion of program,
  orbit, and Markov-chain reductions establish that those connections were
  already recognized. The new ingredient under investigation is effectivity.
* Bacik, Ouaknine, Purser, Worrell,
  [On the p-adic Skolem Problem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.8/LIPIcs.STACS.2026.8.html),
  STACS 2026. The paper distinguishes natural-number, rational, and p-adic zeros,
  and gives conditional algorithms. Resolving the integer problem does not
  automatically resolve every p-adic or continuous variant.
* Evertse's [research overview](https://pub.math.leidenuniv.nl/~evertsejh/jhe2.shtml)
  identifies effective exceptional subspaces as the missing information in
  classical Subspace Theorem proofs, and discusses Ru–Vojta moving targets.
  This is why the moving-coefficient consequence needs a careful novelty audit.
* Dave Goel, [The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring](https://hexagonmath.org/2612.01979v1),
  a December 2026 preprint, already claims much broader algebraic-target orbit
  algorithms. This investigation has not verified that paper. Its existence
  prevents treating the basic polynomial-target implication as an unrecognized
  discovery merely because we reconstructed it independently.
* Dave Goel, [Multiple reachability is decidable for diagonalizable linear maps of the plane and for rotations in every dimension](https://hexagonmath.org/2612.00955v1),
  and [The monadic theory of non-degenerate simple linear recurrence values is decidable for three dominant roots](https://hexagonmath.org/2612.00956v1),
  December 2026 preprints, explicitly develop consequences of Alpöge's announced
  effective subspace statement. Their claims were not independently checked here.

Searches for automatic-coefficient Skolem variants mostly returned
positive-characteristic results and unrelated exponential-sum estimates. That
search is not sufficient evidence for novelty. The finite-state selector proof
is a simple closure argument that experts may already regard as immediate.

## 7. Preserved limitations and next work

The following approaches were considered and deliberately not promoted to results:

* A direct brute-force implementation of the explicit general Skolem cutoff:
  its fixed-height towers are vastly too large to instantiate on representative
  inputs. The compiler emits the recurrence and its input parameters instead.
* Inferring general semialgebraic reachability from the mere existence of a
  Skolem decision procedure: inequalities require additional arguments.
* Claiming all quantum reachability questions as new consequences: several
  unitary and low-dimensional special cases already admit other algorithms.
* Claiming an arbitrary-coefficient o(n) hypothesis makes zeros decidable:
  Section 3 gives an explicit halting reduction showing the missing modulus.
* Claiming this branch has reconstructed the foundational discovery behind
  generalized abc: only the downstream Skolem mechanism has been traced here.

The highest-value follow-up is to attach the new cancellation interface directly
to `M99562.w662029` in the archive's own pinned environment, and to replace the
universal constants by instance-sensitive bounds. A practical solver should
combine a complete theoretical stopping certificate with modular, p-adic,
spectral, and algebraic-invariant certificates that usually finish much sooner.
Such a solver could solve concrete previously inaccessible examples without
ever enumerating to the worst-case tower bound. That capability has not yet
been demonstrated in this checkpoint.

## Reproducibility and rights

The extension code and Lean file are original work written in this investigation.
They do not bundle the upstream archive. No permissive license for that archive
has been assumed. References identify the original files and authors; upstream
code redistribution requires a separate rights determination.

Python reproduction:

```bash
python extensions/orbit_to_recurrence.py
```

The output is `extensions/orbit_recurrence_results.json`. SymPy 1.14.0 was used.
Lean compilation instructions and a machine-readable environment record are in
`extensions/verify_extensions.py` and its generated JSON result.

