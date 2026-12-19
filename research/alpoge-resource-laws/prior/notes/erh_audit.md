# ERH, Artin holomorphy, and the common arithmetic tensor engine

## Scope and status

This is an original source audit of the `project-zeros` component of the Alpöge–Anonymous–Claude release, prepared on 15 December 2026. It is a reconstruction of selected proof interfaces and mechanisms, not a claim to have understood every intervening lemma. The full original archive was downloaded and its published hashes checked by the coordinating researcher. The paths below refer to that original archive, rather than assuming that the unofficial GitHub mirror is authoritative.

The public independent verification report says that the published statements matched the submitted proof statements, the proof terms used only Lean's three standard foundational axioms, and both Lean and the independent `lean4lean` kernel accepted them. That is substantial evidence about formal correctness. It is distinct from checking that a statement means the intended classical conjecture. I performed the latter kind of audit for the ERH continuation statement and selected Artin/Dedekind definitions; I did not repeat the complete Lean compilation or kernel verification locally.

The most useful discoveries from this audit are these:

1. The ERH statement uses a genuine entire continuation and its bridge to Formal Conjectures uses analytic uniqueness. I found no totalized-series loophole in the statement inspected.
2. The source proves a stronger supporting theorem than the displayed Artin holomorphy headline: a general Artin numerator is entire, and its zeros in the positive half-plane lie on the critical line. This supplies Artin holomorphy and Artin GRH together.
3. ERH and the independently audited abc proof have a direct common dependency on an arithmetic obstruction to simulating a crossing equality tensor by sums of four-cycle tensors. This is a dependency of the actual proof term, not merely an imported but unused module.
4. The end of that combinatorial obstruction has a short arithmetic explanation: an integer congruence forces a determinant to be nonzero and quantitatively large, whereas low rank and a small real error force it to be small. The compiler bringing the tensor problem to this matrix contradiction remains the principal part not yet reconstructed in a compact human proof.
5. In Artin's conjecture the decisive analytic object is a positive convolution kernel built from orders of zeros. The arithmetic tensor inequality proves its positivity. Brauer induction then converts positivity into nonnegative orders, eliminating poles.

An existing December 2026 manuscript, **Arithmetic tensor geometry**, provides a readable related framework and a stronger two-error rank estimate under different hypotheses. Its relationship to the formal release needs a precise declaration-by-declaration comparison; shared mathematical structures must not be presented as discoveries originating in this audit.

## Primary sources and reproducibility

- Independent verification: <https://math.mit.edu/~drew/alpoge-anon-claude/>
- Original archives and hashes: <https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html>
- Project-specific verification: <https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html>
- Formal Conjectures bridges: <https://math.mit.edu/~drew/alpoge-anon-claude/bridges/index.html>
- ERH bridge source: <https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ERHBridge.lean>
- Published ERH statement: <https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/logs/ExtendedRiemannHypothesis.lean>
- Published Artin statement: <https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/logs/ArtinHolomorphy.lean>
- Published Dedekind statement: <https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/logs/DedekindConjecture.lean>
- Unofficial mirror: <https://github.com/Deicyde/alpoge-dec14>
- Related readable manuscript: <https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026>

Local original-source root during this investigation:

`/tmp/alpoge_primary_cache/Arithmetic/project-zeros/src/`

The original Lean source is not redistributed with this note. Public availability is not a license grant. The mathematical explanations, extension proof, and exact-arithmetic experiment written for this investigation are separate original artifacts. References to obfuscated declarations are retained so that a future researcher can reproduce the audit against a lawfully obtained source archive.

## 1. What the formal ERH statement actually says

For every number field \(K\), the statement produces an entire function \(Z_K\) such that

\[
 Z_K(s)=(s-1)\zeta_K(s)\qquad (\Re s>1)
\]

and

\[
 \Re s>0,\ Z_K(s)=0\quad\Longrightarrow\quad\Re s=\tfrac12.
\]

This form matters. A library may define a Dirichlet series as a total function even where the series fails to converge. One cannot read that total function outside its convergence domain as an analytic continuation. The published theorem avoids that problem: equality to the library's Dedekind zeta function is required only in the open half-plane of absolute convergence, and the output is an entire function. The identity theorem fixes its values everywhere from that open set.

The ERH bridge takes \(W_K(s)=Z_K(s)/(s-1)\). It proves that \(W_K\) is holomorphic away from \(1\), agrees with the Dirichlet series where \(\Re s>1\), and consequently agrees with any continuation meeting the Formal Conjectures specification. The bridge then transfers the zero statement in the critical strip. The value assigned to division at \(s=1\) is immaterial because holomorphy is asserted on the punctured domain.

The formal quantification is over fields whose carrier is `Type`, while a fully universe-polymorphic statement could quantify over higher universes. This is a formal scope difference. Ordinary number fields have small presentations, but I have not supplied a new formal universe-lifting theorem here. It does not expose a mismatch in the usual mathematical content.

The statement files displayed in the verification logs contain placeholders because they are the challenge specifications. Those placeholders must not be confused with the submitted proof implementation. The actual terminal proof declaration in `Statements/ExtendedRiemannHypothesisProvedB.lean` is `w493061.w765667`, supplied by `w920300.w591126.w012975`.

### The analytic endgame is recognizable

The proof is not an enormous numerical zero search. Its main arithmetic input is a zero-free continuation of \((s-1)\zeta_K(s)\) in \(\Re s>1/2\). The final assembly uses the completed Dedekind functional equation to reflect that zero-free region across the critical line. Gamma-factor identities and removable-singularity arguments convert the completed function back to the required entire numerator.

The source map is:

| Source | Declaration/interface | Mathematical role |
|---|---|---|
| `P/M80051.lean` | `w920300.w591126.w012975` | Terminal ERH assembly |
| `P/M05175.lean` | `w551064` | Combines the classical functional equation with the new half-plane result |
| `P/M33739.lean` | `w930170.w012975` | Entire continuation, reflection, gamma factors, removal at zero |
| `P/M87040.lean` | `w937773`, `w697485` | Defines zero-free continuation on a right half-plane and the universal \(1/2\) assertion |
| `P/M79029.lean` | `w230043`, `w632576` | Functional equation and finite-order Hecke analytic infrastructure |
| `P/M73338.lean` | `v648205.v879065.w797686` | Supplies the classical analytic infrastructure |
| `P/M26845.lean` | `w257672`, `w578280` | Instantiates the arithmetic structure and extracts the new half-plane result |

## 2. The arithmetic output interface: smoothed Frobenius estimates

Let \(L/\mathbb Q\) be finite Galois with group \(G\). The proof defines a nonnegative function \(\mathrm{sh}(c,p)\). For an unramified prime \(p\), it is the proportion of prime ideals above \(p\) whose Frobenius element equals \(c\). It is zero at ramified primes and nonprimes. Summing over \(c\in G\) gives one at an unramified prime. This formulation retains individual group elements while naturally respecting conjugacy.

A special set \(Q\) consists of the completely split primes, characterized by \(\mathrm{sh}(1,p)=1\). The new arithmetic argument proves smoothed bounds comparing scales \(x\) and \(qx\), with \(q\in Q\). The smoothing kernel is

\[
 K(y)=\int_0^y\frac{1-\max(1-u,0)^4}{u}\,du.
\]

For reference, ordinary integration gives

\[
 K(y)=4y-3y^2+\tfrac43y^3-\tfrac14y^4\quad(0\le y\le1),
 \qquad K(y)=\log y+\tfrac{25}{12}\quad(y\ge1).
\]

One of the exported estimates has the schematic but parameter-accurate shape

\[
 \sum_p \mathrm{sh}(c,p)\log p
 \left(\frac{K(x/p)}x-\frac{K(qx/p)}{qx}\right)
 \le \frac4{|G|}\log q+C x^{-\delta},
 \qquad 0<\delta<\tfrac12,
\]

uniformly over finite prime sets and suitable polynomial-scale choices of \(q\in Q\). Earlier versions include a cutoff and a nearby scale \(x'\); subsequent analytic lemmas remove these technicalities. The quantifiers on scales and constants should be taken from `M29208` when using this as a theorem; this displayed formula is an explanatory compression, not a replacement specification.

The analytic mechanism then continues a prime Dirichlet series after subtracting its pole:

\[
 \sum_p\mathrm{sh}(c,p)\log p\,p^{-s}
       -\frac1{|G|(s-1)}.
\]

It is holomorphic in \(\Re s>1-\delta\). Higher prime powers contribute a separately controlled holomorphic remainder for \(\Re s>1/2\). Integrating the continued logarithmic derivative on a convex half-plane produces an exponential, and an exponential has no zeros. Passing through a Galois closure handles general number fields. Letting \(\delta\) approach \(1/2\) gives the half-plane input needed for ERH.

The weak abundance of split primes used to select dilation parameters is obtained from classical information near the pole at one. In the chain inspected it is not obtained by assuming the ERH that is being proved.

| Source | Mathematical task |
|---|---|
| `P/M29208.lean` | Frobenius weights, split-prime set, smoothed bound interfaces |
| `P/M40988.lean` | Kernel \(K\) |
| `P/M13249.lean` | Arithmetic geometry to smoothed Frobenius bounds |
| `P/M98999.lean` | Removes cutoff/scale complications |
| `P/M64602.lean`, `w510574` | Smoothed bounds to analytic continuation of the prime series |
| `P/M18924.lean`, `w924064` | Weak abundance of split primes |
| `P/M48857.lean`, `w191062` | Higher-prime-power remainder for \(\log\zeta\) |
| `P/M15506.lean`, `w553426` | Integrates the logarithmic derivative and obtains a zero-free exponential |
| `P/M18855.lean`, `w645951` | Intermediate-field transfer |
| `P/M58923.lean`, `w085564` | General number fields via a Galois closure |

## 3. Artin's conjecture: positivity prevents cancellation from creating poles

The published Artin statement concerns a finite Galois extension of number fields, a nonzero finite-dimensional irreducible complex representation, and a representation that is not trivial. Its Euler factors are explicitly built from the action of Frobenius on inertia invariants. They have the usual determinant form \(\det(1-z\rho(\mathrm{Frob}))\). The theorem proves existence of admissible factors as well as an entire function matching the product; it is not an implication with an uninhabited choice of local data.

The more useful theorem is actually `w934547` in `P/M62342.lean`, proved as `w640480` in `P/M13623.lean`. For an arbitrary finite-dimensional representation \(\rho\), put \(m=\dim \rho^G\). It produces an entire function \(f_\rho\) with

\[
 L(s,\rho)=\frac{f_\rho(s)}{(s-1)^m}\quad(\Re s>1),
 \qquad
 \Re s>0,\ f_\rho(s)=0\Longrightarrow\Re s=\tfrac12.
\]

For a nontrivial irreducible representation, \(m=0\), so this proves holomorphy and the critical-line zero property together. The terminal printed Artin theorem discards the zero-location component. Recovering it is extraction of a result already proved by the authors, not a new proof of ours.

### Brauer induction isolates the problem

Brauer induction writes a representation character as

\[
 \chi=\sum_i n_i\operatorname{Ind}_{H_i}^G\psi_i,
 \qquad n_i\in\mathbb Z,
\]

where the \(\psi_i\) are one-dimensional characters. Finite-order Hecke theory supplies entire numerator functions \(F_i\). The candidate Artin numerator is a product \(\prod_i F_i^{n_i}\), which is a priori meromorphic because some \(n_i\) are negative. The obstruction to holomorphy is therefore concrete: prove

\[
 \sum_i n_i\operatorname{ord}_{z}F_i\ge0
\]

at every point \(z\). Away from the critical line, ERH and gamma-factor information control these orders. The critical line needs an additional argument.

### The exact positive kernel

From a finite family of Hecke numerator functions and their zero orders, the source constructs a class function \(\theta_\gamma:G\to\mathbb C\) at the point \(1/2+i\gamma\). The crucial property, `w959766` in `P/M41277.lean`, is

\[
 \Re\sum_{\sigma\in G}\theta_\gamma(\sigma)
       \sum_{\tau\in G}\phi(\sigma\tau)\overline{\phi(\tau)}\ge0
       \quad\text{for every }\phi:G\to\mathbb C.
\]

This is positivity of a finite convolution quadratic form. Pairing such a kernel with the character of any actual representation is nonnegative. Meanwhile the construction identifies the potentially signed sum of Hecke zero orders with exactly that character pairing. Its nonnegativity removes every candidate pole.

`P/M71019.lean`, theorem `v478720.w184098`, proves the quadratic positivity using the new arithmetic prime inequality `w285283`, an explicit-formula identity, and test functions concentrated near the chosen ordinate. Assuming a negative direction gives a negative quadratic contribution whose size contradicts the arithmetic inequality after the approximation errors are controlled. `P/M29129.lean`, theorem `w991658`, then executes the order argument and builds the entire function. `P/M20676.lean`, theorem `w619974`, applies it to arbitrary Artin representations.

This is the most compact intellectual reconstruction I have found for the Artin proof:

**arithmetic tensor constraints produce a prime quadratic inequality; the explicit formula transfers it to positivity of zero-residue kernels; representation theory turns positivity into nonnegative orders; nonnegative orders make the Brauer product entire.**

The classical vocabulary is close to Heilbronn characters and their positivity tests. A primary comparison source is Andrew Booker's paper *Artin's Conjecture, Turing's Method, and the Riemann Hypothesis*, which discusses the virtual character formed from orders of Artin L-functions. That comparison identifies the classical setting; it does not by itself establish that the new positivity theorem was previously known. The latter requires a dedicated literature comparison.

## 4. Dedekind quotient and compositum theorems

The general quotient theorem supplies an entire \(g\) with

\[
 g(s)\zeta_k(s)=\zeta_K(s)\qquad(\Re s>1)
\]

for an extension \(k\subseteq K\) of number fields. The compositum theorem supplies an entire \(g\) satisfying

\[
 g(s)\zeta_K(s)\zeta_M(s)=
       \zeta_{KM}(s)\zeta_{K\cap M}(s)
       \qquad(\Re s>1)
\]

for fields realized inside an algebraic closure. These are obtained from actual representations with no invariants, not merely by guessing a quotient of entire functions is entire.

`P/M13345.lean` constructs the needed representations. For nested subgroups it realizes the difference of the corresponding permutation characters. For two subgroups it realizes

\[
 \operatorname{Ind}_{H_1\cap H_2}^G1+
 \operatorname{Ind}_{\langle H_1,H_2\rangle}^G1-
 \operatorname{Ind}_{H_1}^G1-
 \operatorname{Ind}_{H_2}^G1.
\]

Subgroup–field correspondence and Artin formalism identify their Euler products with the indicated zeta quotients. The terminal assemblies are `w715011` and `w353361` in `P/M72031.lean`. These are mathematically natural consequences of Artin holomorphy; they should not be advertised as a separate new technique from this audit.

## 5. The common core with abc: a crossing tensor obstruction

The arithmetic construction used above is descended from a very different looking finite-dimensional theorem. `P/M32970.lean` defines `w357961.w026558`. Let \(x_0,x_1,x_2,x_3\) each be an \(N\)-bit string, and let

\[
 \Delta_N(x_0,x_1,x_2,x_3)
 =1[x_0=x_2]\,1[x_1=x_3].
\]

A permitted four-cycle term is a dyadically scaled contraction

\[
 2^{-h}\sum_{a,b,c,d}
 t_0(x_0,a,c)t_1(x_1,a,d)t_2(x_2,b,d)t_3(x_3,b,c),
\]

where each table entry is in \(\{-1,0,1\}\), the indices \(a,b\) each have \(2^p\) values, and \(c,d\) each have \(2^{N-p}\) values, for some \(0\le p\le N\). There are \(2^{2N}\) internal assignments per term.

The theorem gives \(\delta>0\) and an integer \(C\) such that for infinitely many \(N\), no sum of at most \(2^{\delta N}\) such terms approximates
\(2^{-CN}\Delta_N\) to entrywise accuracy \(2^{-2CN}\), even after an arbitrary integer-valued tensor is added. Several qualifications matter: the error is exponentially small, the target scale is exponentially small, the conclusion is infinitely often, the entries are signed and can be zero, and approximation is modulo integers. Removing these qualifications changes the problem.

`P/M91195.lean`, theorem `w423685`, proves this by contradiction through `v211985` in `P/M22157.lean`. The negation would provide exceptionally cheap tensor simulation and routing on binary vector-space Cayley graphs. A large compiler expresses layered constructions as integer Laurent polynomials, tracks coefficient heights, truncates by degree, evaluates at powers of one half, and preserves modular error bounds. Eventually it constructs a matrix whose small rank is incompatible with its modular approximation to half an identity matrix.

The exact shared dependency is established in both projects. In `project-zeros`, `M19771` maps the crossing obstruction to the geometric structure, and `M44547`, `M20829`, and `M26845` lead to the arithmetic structure used for ERH. The abc audit independently traced `project-11/P/M14770.lean` through `M91195` to the same `w423685.w549186` construction. Consequently the relation between abc and ERH in this release is not merely philosophical: a concrete foundational theorem feeds both proof terms.

### The determinant contradiction is short

`P/M48715.lean`, namespace `w357961.v810778.w152346`, contains the compact arithmetic endpoint. If an \(n\times n\) rational matrix \(A\) has rank \(r\), entries bounded by \(2^h\), and is within \(1/(16n)\) of \(I/2\) modulo integers entrywise, the source proves a lower bound of the form

\[
 n\le r\bigl(h+\lfloor\log_2 n\rfloor+8\bigr).
\]

Choose a small error matrix \(E\) with \(A+E=I/2-Z\) and integer \(Z\). The determinant of \(I-2Z\) is odd, so
\(|\det(A+E)|\ge2^{-n}\). Expand the determinant by choosing each row from \(A\) or \(E\). Terms choosing more than \(r\) rows from \(A\) vanish. Every other term contains enough small rows from \(E\) to make the determinant small. Comparing the lower and upper estimates yields the rank bound.

The obfuscated proof names at this endpoint are `w761184` (odd determinant), `w214486` (rank-sensitive perturbation expansion), `w142693` (quantitative exponential bound), and `w056803` (logarithmic rank bound). `P/M76981.lean` combines the matrix corrections and applies the contradiction. The distance from this elementary lemma to the full crossing obstruction is carried by the compiler; it is not legitimate to pretend that the elementary lemma alone proves the entire tensor theorem.

### A second essential ingredient: finite universal self-specialization

The compiler contains a concrete diagonal construction, not just repeated flattening. `P/M46599.lean`, namespace `w357961.v810778.w545467`, lemma `w814154`, starts with a family of integer-valued functions \(\Psi_i\) that share one bounded representation format. It builds a single admissible tensor \(U\). For each member of the family, a block of auxiliary input bits \(\delta\) encodes its description, and specializing those bits gives

\[
 U(\delta,x,y)=2^{h_0 2^T}\mathbf1[x=y]+\Psi_i(\delta,x,y).
\]

The notation suppresses an explicit reindexing `v674623`; `M46599` proves that its two data slices are precisely \(x\) and \(y\), and that a translation-invariance test becomes equality of those slices. The code bits fit into a reserved set of tensor coordinates. This is a finite universal evaluator with an added diagonal identity term; it does not invoke undecidability or an infinite self-referential object.

`P/M85688.lean`, theorem `w099962`, converts the relevant Laurent-polynomial evaluation/truncation into an integer-valued family to which this construction applies. `P/M04558.lean`, lemma `w655722.w917690`, then yields a first-stage value of \(U\) equal to \(I/2\) plus the candidate network's later-stage value. In the proof of `w400053`, the assumed universal simulation property supplies a network approximating this very \(U\); its own description is used for the specialization. The difference between the two descriptions of \(U\) isolates half the identity. Layer replacements and error telescoping supply the small-rank modular matrix to which the determinant bound applies.

This gives a more informative outline of the foundational contradiction: **universal tensor representation, finite self-specialization, controlled layer replacement, then arithmetic rank rigidity**. I have read and traced these interfaces and the specialization construction, but have not reconstructed every compression, routing, or amplification step or all of their parameter losses. A polished proof must retain that distinction.

## 6. From a tensor obstruction to arithmetic geometry

The intermediate object is a geometry of tensor monotones. A monotone assigns a real value to a rational tensor whose factors are placed at spatial points. It respects restriction, tensor products, grouping, and suitable sums. Values of two-point diagonal tensors induce a distance. `P/M82827.lean` defines `Flat` by requiring this distance to be ordinary Euclidean distance on the plane.

Its structure `w039973` consists of a nonempty closed family \(K\) of homogeneous flat functionals, a minimal member \(F\), and an arithmetic Liouville property. The structure explicitly says closed, not compact. The Liouville property compares tensor powers with bounded-height integral approximants that are close simultaneously at selected primes. Enough divisibility, combined with coefficient-height control and a uniform comparison with nearby members of \(K\), forces an inequality on the tensor value. It is an arithmetic product-formula principle expressed through tensor complexity.

The next layer consists of complete ranked modular lattices of subobjects. Their rank behaves additively under joins and intersections. Arithmetic versions carry compatible reductions at primes, linear maps, products, and density of generated subobjects. The important definitions are `P/M01175.lean`, `P/M03434.lean`, and `P/M32461.lean`.

`P/M33392.lean` defines a degree functional on these subobjects. It is additive in direct sums, respects symmetries, and compares linear maps using weighted prime defects and archimedean coefficient costs. Binary entropy enters a lower bound on generating steps. Cut estimates contribute dimension times \(\log 2\). These features explain why the same framework can feed both divisibility inequalities of abc type and estimates for Frobenius distributions: it organizes local arithmetic conditions into a globally constrained degree or potential.

The existence of a feasible degree functional uses an infinite linear-inequality theorem in `P/M20111.lean`, `w694434.w885816`. In an equivariant system with a locally finite symmetry group, assume every finite nonnegative integer combination of constraints with zero total coefficient has nonpositive total requested lower bound, and assume each positive and negative coordinate direction is generated. Then an invariant real-valued feasible functional exists. This is a useful Farkas-type separation principle. `P/M65603.lean` proves its hypotheses for the arithmetic constraints, and `P/M55384.lean` extracts the degree functional.

This part of the proof suggests a common design pattern: prove that a finite combinatorial simulation would violate arithmetic rank, use that obstruction to create a global potential, and then use the potential to bound arithmetic constructions. The release provides an unusually extensive realization of that pattern. Whether each component is fundamentally new requires comparison with the authors' prose and the tensor-spectrum literature.

## 7. Relationship to the readable tensor-geometry literature

The December 11 manuscript **Arithmetic tensor geometry** explicitly studies planar wire costs, simultaneous archimedean and divisibility errors, flat tensor functionals, and mean width. Its theorem labelled `thm:robust-cut-rank` is especially close to the short determinant engine just described.

In that theorem a shared-index tensor is written \(Y=Z+G+E\), where \(Z\) has dyadic denominator at most \(2^b\), \(G\) is entrywise divisible by \(2^q\), and \(E\) is small in relative Frobenius norm. A flattening contains identity blocks. A small-error block has large rank; a nonzero minor receives an arithmetic lower bound by expanding rows from \(Z\) and \(G\), while a singular-value estimate gives the upper bound. This proves a quantitative lower bound on the rank of \(Z\). It uses the same combination of rank, multilinearity, arithmetic discreteness, and real norm control, in a different and stronger error model than the elementary modular lemma isolated here.

The manuscript also gives a geometric dictionary: the cost of copying an index among planar points is half the perimeter of their convex hull times the number of bits; more generally the spatial quantity is normalized mean width. The original source's Euclidean flat structures and integrated support-function formula fit this dictionary. A source comparison is needed before claiming formal equivalence to any individual manuscript theorem.

Earlier relevant primary literature includes Christandl, Vrana, and Zuiddam, *Universal points in the asymptotic spectrum of tensors* (<https://arxiv.org/abs/1709.07851>). It supplies context for tensor spectral monotones and entropy functionals. Similarity of language or interface does not prove that the formal construction is identical to an earlier one, and this note makes no priority or independence claim.

## 8. A rigorous small extension and its limitation

The companion note `modular_rank_extension.md` proves a general target/modulus version of the determinant lemma. Let \(A\) be a real \(n\times n\) matrix of rank \(r\), with entries bounded by \(B\). Suppose it approximates \(R/q\) modulo integers with entrywise error at most \(\varepsilon\), where \(R\) is integral, \(q\ge2\), and \(q\nmid\det R\). Put \(d=\operatorname{dist}(\det R,q\mathbb Z)>0\). Then

\[
 \frac{d}{q^n}\le
 n!\sum_{k=0}^{r}\binom nk B^k\varepsilon^{n-k}.
\]

Hadamard's inequality improves the factor \(n!\) to \(n^{n/2}\). The proof does not need rational entries of \(A\), nor primality of \(q\); coprimality of \(\det R\) and \(q\) is sufficient but stronger than necessary. Rectangular consequences follow by applying the theorem to a suitable minor.

The exact-arithmetic checker in `experiments/erh_modular_rank/check_modular_rank.py` verified 167 rational examples, including every row-expansion term and determinant congruence. These experiments validate the implementation and illustrative cases; they are not a substitute for the written proof and are not a Lean formalization.

A counterexample records an important failed generalization. For any integer \(M\ge1\),

\[
 A_M=\begin{pmatrix}1/q&M\\1/(q^2M)&1/q\end{pmatrix}
\]

has rank one and approaches \(I/q\) modulo integers with error \(1/(q^2M)\). Therefore arbitrarily accurate modular approximation alone does not force full rank. An entry-height restriction, a denominator restriction, or some comparable arithmetic control is essential. The related manuscript's denominator control is one such different condition. This blocks an unjustified jump from the formal tensor theorem to unrestricted physical channels or arbitrary constant-error communication statements.

This extension is useful reusable mathematics but elementary relative to the main release; no claim that it is absent from the existing literature is made.

## 9. What remains to be done

The highest-value unfinished task is a readable proof of the network compiler connecting the crossing simulation hypothesis to the impossible modular matrix. The endpoint, the intermediate representation formats, and the main invocation chain are now located. The missing work is to reconstruct the parameter choices and amplification steps without carrying the obfuscated identifiers into the mathematical exposition.

A second task is to extract the precise quadratic arithmetic inequality used for Artin positivity and state it independently in conventional Frobenius notation. The final positivity argument is now understood, but a compact theorem for the arithmetic input would make the proof reusable beyond the headline application.

A third task is a systematic comparison with the December tensor-geometry manuscripts. Their readable rank and flat-geometry arguments may drastically shorten the route through the formal infrastructure. Establishing correspondence should precede claims of new theory or priority.

Further promising work includes a polished formal theorem exposing Artin GRH directly, a formal universe-lift for the ERH bridge if desired, and a reusable library for modular rank bounds with denominator and height tradeoffs. None of these tasks should be confused with proving unrelated major conjectures merely because ERH is available. Consequences must be checked against the exact assumptions of each conditional theorem, and new physical or complexity applications must retain the error, coefficient, normalization, and asymptotic qualifiers of the tensor theorem.

