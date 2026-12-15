# From arithmetic decision theorems to quantum temporal verification

**Date:** 15 December 2026. **Mathematical work:** ChatGPT, under Willy Nilsson's direction.

**Evidence:** written reductions, a primary-literature composition, exact rational certificates, and an independently inspectable worked example. This directory does not contain a Lean formalization of the full composition, an implementation of the general MSO algorithm, or a fresh kernel replay of the upstream proof. Original upstream sources are linked, not redistributed.

## 1. The main consequence and its attribution

Theorem 12 of Karimov, Kelmendi, Nieuwveld, Ouaknine and Worrell, *The Power of Positivity*, LICS 2023, makes full semialgebraic temporal model checking for real-algebraic diagonalizable linear dynamical systems decidable **given a Positivity oracle for simple integer linear recurrence sequences** [KKNOW]. The `positivityDecision` conjunct of the published Alpöge–anonymous–Claude `SkolemProblem.Statement` supplies precisely that oracle [AAC]. The resulting decidability statement therefore no longer needs that unproved number-theoretic assumption, on acceptance of the published arithmetic theorem and the established reduction.

This is a consequence of two existing theorems. We do not claim to have originated either theorem or the general model-checking reduction. Our contributions here are an explicit interface audit, a quantum specialization including exact separability predicates, a more elementary finite-precision-independent safety reduction, exact certificate code, and a quantitative mixing construction that shows where remaining scope boundaries matter.

### Theorem D1: temporal verification on the actual orbit span

Let `M` be a finite matrix with real algebraic entries and `x` an algebraic initial vector. Define its real orbit span

\[
V=\operatorname{span}_{\mathbb R}\{x,Mx,M^2x,\ldots\}.
\]

Suppose `M` restricted to `V` is diagonalizable over the complex numbers. Given finitely many effectively presented semialgebraic predicates with real algebraic coefficients and an omega-regular specification over their truth values, it is decidable whether the complete trajectory satisfies that specification. Equivalently, one can use monadic second-order logic over the ordered discrete time axis with these predicates. The initial finite prefix is included.

**Proof.** Compute an algebraic Krylov basis `K` for `V` by exact linear algebra; finite dimension makes this terminate. Compute `R` and `c` with `MK=KR` and `Kc=x`. The orbit becomes `KR^n c`. Substituting `Kz` into each predicate gives effective semialgebraic predicates on the smaller space. Their finite Boolean refinement is a semialgebraic partition. Apply [KKNOW, Theorem 12] to the diagonalizable matrix `R`, supplying the simple integer Positivity procedure from [AAC]. All oracle hypotheses are now discharged by that published statement. If `R` has a zero eigenvalue, evaluate the first time separately and restrict the remaining orbit to the image of `R`; semisimplicity eliminates that eigenvalue after one step. The finite prefix is incorporated by advancing the specification automaton. The zero orbit can be treated directly. QED.

The orbit-span formulation can be strictly weaker than global diagonalizability. It makes no claim that arbitrary non-diagonalizable dynamics fall under the theorem. The semisimplicity test is effective: the minimal polynomial of the restricted matrix is square-free, which is decided by a polynomial gcd with its derivative.

### Corollary D2: exact entanglement temporal questions

Let `Phi` be a completely positive, trace-preserving map on a fixed finite-dimensional quantum system. Assume its action on Hermitian matrices has real algebraic coefficients in a fixed algebraic Hermitian basis, the initial density matrix has algebraic coordinates, and the restriction to its actual orbit span is diagonalizable. Then temporal model checking is decidable for any finite collection of effectively semialgebraic state predicates. These include:

- membership in the separable states for any fixed finite multipartite tensor factorization;
- positivity of any chosen partial transpose, rank constraints, and fixed polynomial inequalities in the state entries;
- comparisons of probabilities of algebraic effects with algebraic thresholds;
- finite combinations of these predicates in omega-regular temporal specifications.

Thus questions such as “does this orbit ever become entangled?”, “does it eventually remain separable?”, and “does every occurrence of predicate A eventually have a later occurrence of predicate B?” fit the conclusion. This concerns the orbit under one fixed channel, including its initial state. It does not assert decidability for adaptive control, unbounded-dimensional systems, arbitrary channel products, or unrestricted non-diagonalizable channels.

**Proof of the semialgebraic separability interface.** If the total Hilbert-space dimension is `D`, a normalized separable state is a convex combination of at most `D^2` pure product states by Carathéodory's theorem in the affine space of Hermitian trace-one matrices. Introduce `D^2` nonnegative weights summing to one and real and imaginary coordinates for normalized vectors in each tensor factor. The equation expressing the state as that mixture, each local normalization equation, and the weight constraints form a finite system of polynomial equalities and inequalities with integer coefficients. Existential elimination in real closed fields gives an effective semialgebraic predicate in the state entries. Complementation gives entanglement. This is the standard semialgebraicity of separability, also developed in [CD]; it is not a new static separability algorithm. Hermitian coordinates turn `Phi` into a real algebraic linear map, so Theorem D1 applies. QED.

PPT and separability are different predicates in general dimensions. The full separability consequence uses the quantifier-elimination interface and the literature theorem. The executable example below uses only principal minors of a partial transpose.

## 2. Exact audit of the arithmetic interface

The checked original file is `Arithmetic/project-03/src/Statements/SkolemProblem.lean` at mirror commit `e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`. Its public statement is a conjunction containing both a general Skolem decision result and a separate simple-recurrence Positivity decision result.

| Formal object | Actual content | Consequence used here |
|---|---|---|
| `SkolemDecidable` | Computable predicate deciding existence of a zero for arbitrary integer recurrence lists | Exact algebraic events for arbitrary rational linear dynamics |
| `SkolemZeroSet` | A computable finite list and list of arithmetic progressions describing all zero indices | Effective zero-set structure, not general sign-set periodicity |
| `IsSimpleList` | Matching initial/recurrence lengths, separable recurrence polynomial, nonzero constant coefficient | Exactly the admissibility obligation for `positivityDecision` |
| `positivityDecision` | A computable Boolean function correct for every admissible simple list | Oracle consumed by [KKNOW] |
| `PositivityFiniteWith signsExplicit` | Nonnegativity up to an explicit cutoff implies nonnegativity at all times for simple recurrences | A finite, generally infeasible safety procedure |

Here

\[
\operatorname{signsExplicit}(k,H)=T_7(k!+H+490),\qquad
T_0(a)=a,\quad T_{j+1}(a)=2^{T_j(a)}.
\]

The published file uses **two coefficient orders**. `recSeq` multiplies the coefficient vector against the reversed state. `listRecurrence`, used by `positivityDecision`, multiplies it against the state in its existing oldest-to-newest order. The compiler retains newest-first coefficients for its Skolem interface and exports their reversal for Positivity. Its exact checks verify that the same integer sequence is obtained. Zero-eigenvalue transients and identically zero observations must be handled before calling the simple-list interface; nonzero constant coefficient is a real hypothesis.

The full explicit bound is computable but astronomical. This repository does not pretend that enumerating to it is practical. A successful SymPy certificate here proves a reduction identity, not that any original 14-million-line project was replayed locally.

## 3. A direct, elementary safety reduction

For rational dynamics `x[n+1]=A x[n]` and a rational polynomial `p` of degree at most `d`, use the monomial vector of all monomials of degree at most `d`. Its size is at most

\[
\binom{m+d}{d}.
\]

There is an exact rational lift `L` and a rational observation vector `a` for which `p(x[n])=a^T L^n y[0]`. Choose positive integers `q,s,r` clearing denominators of `L,y[0],a`. With `B=qL`, `w=s y[0]`, and `b=r a`,

\[
v_n=b^TB^nw=rsq^n p(x[n])\in\mathbb Z.
\tag{1}
\]

Cayley–Hamilton gives an integer recurrence. Multiplication by the strictly positive factor in (1) preserves zeros and signs.

If the original linear action on the relevant span is semisimple, its action on every symmetric power is semisimple: diagonalize it over an algebraic splitting field and use the monomials in the eigen-coordinates. Coincident products of eigenvalues cause repeated eigenvalues, but they do not cause Jordan blocks. The scalar sequence therefore has a square-free minimal recurrence polynomial. After the zero-eigenvalue transient is removed, its constant coefficient is nonzero. The monic minimal polynomial over the rationals divides the monic integral characteristic polynomial of `B`, so Gauss's lemma makes its coefficients integers. These observations justify all simple-list hypotheses, not just numerical agreement over a prefix.

**Theorem D3.** For a rational linear system semisimple on its actual orbit span, and finitely many rational polynomials `p_i`, it is decidable whether all `p_i(x[n]) >= 0` hold for all `n >= 0`. A finite cutoff for each reduced recurrence is supplied by the published simple Positivity theorem. The same holds for affine systems when the homogeneous augmentation is semisimple on the augmented orbit span.

**Proof.** Apply (1), remove the finite zero-eigenvalue prefix, and invoke `PositivityFiniteWith`. An identically zero polynomial observation is already nonnegative. Taking finitely many decisions handles the conjunction. QED.

For a bipartite density-matrix trajectory, Hermiticity of the partial transpose is preserved. A Hermitian matrix is positive semidefinite exactly when **all** its principal minors are nonnegative. Therefore D3 decides whether the trajectory stays PPT forever; a negative answer is existence of an NPT time. Looking only at the determinant or leading principal minors would not be a valid PSD test. The complete finite list is used here.

The elementary argument by itself does not decide arbitrary combinations of signs at one common time, or full temporal logic. Those stronger consequences use [KKNOW] in Theorem D1.

## 4. Worked quantum example with exact certificates

Take two qubits, rational CNOT matrix `U`, and

\[
\Phi(\rho)=\tfrac9{10}U\rho U^*+\tfrac1{10}\operatorname{Tr}(\rho)I_4/4,
\qquad \rho_0=|+0\rangle\langle+0|.
\]

The input state has rational entries even though its vector uses `1/sqrt(2)`. The real superoperator has dimension 16. The exact Krylov span of this trajectory has dimension 3, with eigenvalues `1,9/10,-9/10`. An affine two-variable parametrization reduces the degree-four monomial lift to at most 15 coordinates.

Because `U^2=I`, direct induction gives

\[
\rho_n=\alpha_n U^n\rho_0(U^*)^n+(1-\alpha_n)I_4/4,
\qquad \alpha_n=(9/10)^n.
\]

For even `n`, this is a mixture of a product state and the maximally mixed product state, hence is separable. For odd `n`, the pure component is a Bell state. Its partial transpose has eigenvalues `1/2,1/2,1/2,-1/2`, so the mixture has eigenvalues `(1+alpha_n)/4` three times and `(1-3alpha_n)/4` once. It is NPT exactly when `3alpha_n>1`. Rational comparisons at `n=9` and `n=11`, together with strict monotonicity of `alpha_n`, give the complete NPT set

\[
\boxed{\{1,3,5,7,9\}}.
\]

`verify_dynamics.py` exports certificates for every distinct principal-minor polynomial, all 15 principal-minor mappings, each reduced integer recurrence and its positive scaling identity, and the square-free/nonzero-constant checks. It independently compares every minor against direct quantum evolution for 41 times, giving 615 exact minor/time checks. The finite sample does not prove the full-time NPT set; the closed-form argument above does.

## 5. Strong mixing does not remove exact arithmetic content

Vahanwala [V] already showed that general recurrences can be encoded in strictly positive, ergodic Markov chains using a uniform stationary part plus a disturbance. The construction below is a quantitative normalization of that method, followed by its standard measure-and-prepare quantum embedding. We claim the displayed constants and interfaces as a useful worked derivation, not a new first reduction.

### Proposition D4: a fixed-cutpoint, uniformly mixing encoding

Given rational `A` of size `d >= 1` and rational column vectors `u,v`, one can effectively construct a rational, strictly positive, doubly stochastic matrix `P` of size `m=d+1`, a full-support probability vector `x`, and an effect vector `a`, such that

\[
P_{ij}\ge\frac1{2m},\qquad x_i\ge\frac1{2m},\qquad
\frac14\le a_i\le\frac34,
\]

and positive rational numbers `beta,eta,t` with

\[
a^TP^nx-\tfrac12=\beta\eta t^n u^TA^nv\quad(n\ge0).
\tag{2}
\]

Moreover, `P` contracts total variation distance by at least a factor `1/2` per step, and

\[
\left|a^TP^nx-\tfrac12\right|\le 2^{-n-3}.
\tag{3}
\]

**Proof.** Let `1` denote the length-`m` all-ones vector, `pi=1/m`, `J=11^T/m`,

\[
E=\begin{bmatrix}I_d\\-1_d^T\end{bmatrix},\qquad
F=\begin{bmatrix}I_d&0\end{bmatrix}-\frac1m1_d1_m^T.
\]

Then `FE=I_d`, `EF=I_m-J`, `1^TE=0` and `F1=0`. Set `B=EAF`,

\[
t=\frac1{2m\max(1,\max_{ij}|B_{ij}|)},\qquad P=J+tB.
\]

All row and column sums are one and all entries are at least `1/(2m)`. Thus `P=(J+Q)/2` for a nonnegative doubly stochastic `Q`. For every zero-sum vector `z`, `||Pz||_1 <= ||z||_1/2`.

Choose

\[
\eta=\frac1{2m\max(1,\|Ev\|_\infty)},\quad x=\pi+\eta Ev,
\qquad r=F^Tu,
\qquad \beta=\frac1{4\max(1,\|r\|_\infty)},\quad a=\tfrac12 1+\beta r.
\]

The stated interior bounds follow, as does `||x-pi||_1 <= 1/2`. Since `PE=tEA` and `Ppi=pi`, induction gives `P^nx=pi+eta t^n EA^nv`. Also `r^Tpi=0` and `r^TE=u^T`, proving (2). Finally `||a-(1/2)1||_infinity <= 1/4` and `||P^nx-pi||_1 <= 2^{-n-1}` prove (3). QED.

Define the quantum channel

\[
\Psi(\rho)=\operatorname{diag}(P\,\operatorname{diag}(\rho)).
\]

It is a unital, trace-preserving, entanglement-breaking channel. Kraus operators are `sqrt(P_ij)|i><j|`; its superoperator has rational coefficients. It sends every nonzero positive semidefinite input to a positive definite diagonal output. Starting at `diag(x)` and measuring the interior effect `diag(a)` gives (2). The map erases off-diagonal entries and contracts trace norm differences by at least `1/2` after every application, since diagonal extraction is contractive and the diagonal difference has zero sum.

Consequently, a fixed nonzero error tolerance eventually hides every distinction encoded at the exact threshold `1/2`, although the exact zeros and signs are still those of an arbitrary input recurrence. This explains why rapid convergence, positivity of the channel and a full-rank stationary state do not by themselves remove the arithmetic difficulty. No unproved undecidability conclusion is asserted: the released Skolem result addresses zeros, while this encoding by itself supplies no missing arbitrary-Positivity theorem.

The executable checks cover 20 seeded rational matrix instances and 320 exact time steps, plus a symbolic Jordan example `u^TA^nv=n-3` whose encoded probability equals `1/2` only at `n=3`.

## 6. Connections and next work

The repository's information-fluctuation and quantum-memory papers require care about exact, asymptotic and finite-precision statements. This packet supplies a concrete instance of that distinction: strong mixing can coexist with arbitrarily delicate exact temporal predicates. The useful future interface is a certificate-producing verifier that first reduces to the actual trajectory span, tries practical spectral or positivity certificates, and uses the existence theorem only as a completeness guarantee. It should report which decision procedure was used and its numerical gap.

The original corpus's move from unbounded arithmetic to finite explicit obstruction certificates is closely related in purpose: replacing a hidden existence threshold with an effective stopping guarantee. It does not make the resulting stopping time small. A future complete Lean composition would need formal algebraic-number algorithms, monomial lifting and positivity-interface matching, the temporal model-checking reduction, and the separability predicate. None of those large bridges is silently marked complete here.

## References and reproduction

[AAC] Alpöge, anonymous collaborator and Claude, published `SkolemProblem.Statement`, independently checked in Andrew Sutherland's collection: https://math.mit.edu/~drew/alpoge-anon-claude/ . Exact statement source: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/Statements/SkolemProblem.lean . Statement-to-prose audit above is our own; kernel acceptance is the verification project's report.

[KKNOW] T. Karimov, E. Kelmendi, J. Nieuwveld, J. Ouaknine and J. Worrell, *The Power of Positivity*, LICS 2023, DOI https://doi.org/10.1109/LICS56636.2023.10175758 . Author-hosted published version: https://people.mpi-sws.org/~joel/publications/power-positivity23.pdf . Theorem 12 is on page 9 of that PDF.

[CD] L. Chen and D. Ž. Đoković, *Dimensions, lengths and separability in finite-dimensional quantum systems*, J. Math. Phys. 54, 022201 (2013), https://arxiv.org/abs/1206.3775 . Used for historical attribution of the standard semialgebraic separability setting; the explicit Carathéodory interface is supplied above.

[V] M. Vahanwala, *Skolem and Positivity Completeness of Ergodic Markov Chains*, Information Processing Letters (2024), https://arxiv.org/abs/2305.04881 . Earlier Markov-chain encodings are also attributed there to Akshay, Antonopoulos, Ouaknine and Worrell (2015).

Run with Python 3.12 and SymPy 1.14.0:

```bash
python3 research/alpoge-resource-laws/dynamics/verify_dynamics.py --check
```

`orbit_compiler.py` is original infrastructure retained from our first Alpöge investigation. `evidence.json` is deterministic output of the exact verifier. The imported arithmetic theorem is an explicit dependency of D1–D3; D4 and the example's closed form are elementary independent results.
