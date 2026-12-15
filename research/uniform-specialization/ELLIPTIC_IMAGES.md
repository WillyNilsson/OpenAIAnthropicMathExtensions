# Elliptic sources and a proposed classification for all curves

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a candidate written deduction. The stable-map argument requires specialist review. There is no independent human or formal verification or priority claim.

## Statement and inputs

Let $f:C\to\mathbb P^1$ be a degree-$d$ morphism from a smooth projective geometrically integral genus-one curve over $\mathbb Q$. For every $\epsilon>0$ the proposed bound on hits in an $N$-term rational arithmetic progression with nonzero step is $O_{d,\epsilon}(N^\epsilon)$, independent of all coefficients. We normalize the progression to the integers $0,\ldots,N-1$. If there is a hit, its rational lift supplies an origin.

In addition to the Vojta input V of [the Hilbert note](UNIFORM_HILBERT.md), we use two number-theoretic inputs from the work of Alpöge, an anonymous collaborator and Claude. These are the bounded Szpiro ratio over $\mathbb Q$ from [SzpiroConjectureSharp, OverRationals](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-10/src/Statements/SzpiroConjectureSharp.lean), using any fixed parameter, and the bound on fields of fixed degree unramified outside primes dividing $m$ from [ClassGroupsAndFields, UnramifiedOutsideWith](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean). Links point to the statements in the unofficial mirror.

## 1. Geometric goal and one fixed block

For $m$ distinct prescribed finite targets $t_i$, consider the moduli of degree-$d$ maps from smooth genus-one curves to the fixed line, with ordered lifts $p_i$ of all the $t_i$. For $m$ sufficiently large depending only on $d$, we claim that every positive-dimensional geometric subvariety is of general type after smooth projective completion. Work over $\mathbb C$, which suffices by descent and base extension.

Set $k=2d+1\ge5$. Use the proper stack of $k$-marked genus-one stable maps to the line and its projective coarse space, fixing an ample hyperplane class $H_0$ there. We only need the open with distinct evaluations, including its singular-source points. On the smooth-source locus automorphisms fixing the marks are trivial since a nonidentity elliptic curve automorphism has at most four fixed points. In particular this locus has a universal family on the coarse space. Write $Y$ for a smooth projective model of a subvariety as above, resolving all maps to the coarse spaces obtained by retaining blocks $J$ of $k$ indices. Write $H_J$ for the respective pullbacks of $H_0$. These classes are big since the remaining marks have finitely many choices.

Let $B$ be the branch map to $\operatorname{Sym}^{2d}\mathbb P^1$ and $H_B$ its pulled-back hyperplane class. The stable extension and formula (5) are due to [Fantechi and Pandharipande](https://arxiv.org/pdf/math/9905104). The class and map on $Y$ agree for all blocks by agreement at the generic point. For divisor classes write $\preceq$ for domination up to an effective rational divisor and rational linear equivalence. With $\psi_i^{\rm map,J}$ the cotangent class at the mark on the stable-map stack, and $J_0$ a fixed reference block, we have

$$
H_B\preceq C_d H_J,\qquad
H_J\preceq C_d\sum_{i\in J}\psi_i^{\rm map,J},\qquad
H_{J_0}\preceq C_d H_B. \tag{1}
$$

Here stack line bundles are interpreted as rational classes on the coarse space by descending sufficiently divisible powers. The first inequality follows from ampleness. We detail the uniformity of the other two.

For the middle inequality, stabilization to the space of pointed curves gives $\psi_i^{\rm map,J}\succeq\psi_i^{\rm curve,J}$ since contraction induces a cotangent map at the mark, an isomorphism generically. On $\overline{\mathcal M}_{1,k}$ the standard forgetting formula gives
$\psi_i^{\rm curve,J}=\lambda+\sum_{S\ni i}\delta_{0,S}$,
where the sum is over rational tails with at least two marks, and $12\lambda=\delta_{\rm irr}$. Indeed the one-pointed cotangent line is the Hodge line, the weight-twelve discriminant gives its boundary multiple, and forgetting the other labels adds the rational-tail divisors. Thus the sum dominates a positive multiple of every boundary divisor. The smooth marked moduli space is affine on the coarse level. For instance choose the first mark as origin and use short Weierstrass coefficients with discriminant one, an affine parameter space. Adding each successive mark removes a nonempty union of sections from a projective family of curves, an affine morphism by relative ampleness of their sum. Finally take the finite quotient by residual Weierstrass scalings. A finite list of affine coordinates on smooth marked moduli has poles bounded by fixed multiples of the boundary. Their joint projective height class on $Y$ is therefore dominated by a fixed multiple of the sum of the cotangent classes.

The marked curve and the target labels determine the map uniquely if it exists. Two degree-$d$ maps agreeing at $2d+1$ points coincide by the degree of the diagonal pullback. Hence reconstruction in the fixed coarse embedding is piecewise rational in the affine coordinates and labels. More explicitly the graph is constructible, and a single-valued constructible correspondence in characteristic zero is rational on a dense open of each irreducible stratum, by degree one of the generically one-to-one projection. Noetherian induction gives finitely many rational formulas of bounded degree. On $Y$ use a formula valid at its generic point. The labels are constants, so clearing denominators and removing common divisorial factors bounds $H_J$ by a fixed multiple of the coordinate height class.

For the last inequality, the branch divisor and the $k$ labels have finitely many smooth marked maps above them. This is the finite monodromy classification of degree-$d$ covers of the complement of the branch points, followed by completion and finitely many lift choices. A quasi-finite correspondence of finite type gives the same uniform class bound as rational reconstruction. Indeed stratify the image into finitely many pieces where each affine coordinate ratio in any valid chart satisfies a polynomial with generically nonzero leading coefficient in the base coordinates. On dense opens this follows by algebraicity, then by induction on the complement. Over each piece choose a nonvanishing leading coefficient. Homogenize all the coefficients to the same fixed degree in the branch coordinates, the labels being constant on $Y$. Every pole order of the ratio is bounded by the vanishing order of that leading coefficient by the equation. Summing these bounds over the chart ratios bounds the pullback hyperplane class. This proves (1).

## 2. Derivatives and branch contacts

Let $J$ be a block and $i\in J$. The derivative at $p_i$ is a section of the cotangent line tensored with the evaluated target tangent line. With fixed labels the second line is trivial. If $t_i$ is not a generic branch value, denote its effective zero divisor on $Y$ by $R_{i,J}$, of class $\psi_i^{\rm map,J}$. We have an inequality of actual divisors

$$
R_{i,J}\le C_d\, B^*(\text{branch divisors containing }t_i). \tag{2}
$$

To see this on the stable-map stack with distinct evaluations, a vanishing derivative means ramification on a noncontracted component, or a mark on a contracted subcurve. Both give a branch value. In the latter case the connected contracted subcurve of arithmetic genus $a$ with $h$ attachments contributes $2a-2+2h$ by the stable branch formula. The only possible zero is a rational tail with one attachment, which would require at least two marks with equal evaluation and is excluded. A contracted bridge that disappears on forgetting marks contributes the resulting node. The support implication therefore holds on this fixed finite-type stack, with the target label given by evaluation itself. On finitely many trivializing charts the Nullstellensatz puts a fixed power of the branch equation in the ideal of the derivative. This gives (2) by pulling back, taking a finite extension of each divisorial discrete valuation ring for stable reduction if necessary and dividing orders by the ramification index. No constant depends on $m$.

Omit at most $b=2d$ indices equal to constant generic branch values, and partition the rest into disjoint full blocks, ignoring any remainder. Form the symmetric tensor $T=\prod d\beta$ over the distinct nonconstant finite generic branch values, as in [Section 4 of the rational-map note](RATIONAL_IMAGES.md). Its degree $q$ is at most $b$. We use the same pole and discriminant estimates there for the branch polynomial of degree at most $b$ with coefficients of class $H_B$. In particular its leading nonzero coefficient vanishes on a divisor $L$ of class $H_B$. Outside a reduced divisor of class $\preceq C_d H_B$ the finite branch values are integral and distinct as values after unramified splitting. Enlarge this bad divisor by the locus where the reference block has singular source, of class $\preceq C_d H_{J_0}$ by choosing a fixed-degree equation vanishing on that closed locus and nonzero at the generic point. Write $D$ for the enlarged divisor, so $D\preceq C_d H_B$ by (1).

At a good divisor the reference block has a smooth universal family. All additional marked sections extend by properness over the valuation ring and remain distinct by evaluation. If a derivative at a mark vanishes to order $w>0$, write the target map in a local formal parameter $z$ centered at this section. Its derivative reduces to a nonzero series since the special map is nonconstant in characteristic zero. By Weierstrass preparation the derivative has a root $c$ of positive maximal valuation $\rho$. All coefficients of the derivative at $cZ$ have order at least $w$, by factoring the distinguished polynomial and retaining the unit series. Integration yields $v(\beta-t_i)\ge w+\rho$ for the corresponding branch value. As its extension is unramified this is at least $w+1$, so $d\beta$ contributes order at least $w$ in a base differential frame. Each such charge uses a distinct value.

At a bad divisor, normalize the homogeneous branch form to have minimum coefficient valuation zero. Factoring it into primitive linear factors shows that the incidence order at $t_i$ is exactly the sum of the positive orders $v(\beta-t_i)$ with multiplicities, each at most $b$ as a multiplicity. Values reducing to infinity contribute zero. A branch value can contribute at just one index. Each differential has baseline order at least $-v(L)-1$ and gains at least $v(\beta-t_i)$ above that baseline at positive contact, by the differential order estimate of [the polynomial note](POLYNOMIAL_IMAGES.md). By (2) we thus have

$$
\operatorname{div}(T)\succeq c_d\sum_J\sum_{i\in J}R_{i,J}
-q(L+D)\succeq(c'_d\,\#\{\text{blocks}\}-C'_d)H_B
$$

for positive constants independent of $m$, using (1). The branch class is big by (1). For sufficiently many blocks this proves bigness, rules out the empty tensor and yields general type by [Campana–Păun's criterion](https://epiga.episciences.org/3871/pdf), as in the other notes.


## 3. Arithmetic on the resulting elliptic curve

Take a fixed sufficiently large $m$. If at least $m$ targets are hit, apply [the height lemma](UNIFORM_HILBERT.md) to the smooth-source incidence family with these $m$ distinct targets varying. The marked cover has logarithmic height $O_d(\log(2N))$ in a fixed embedding. This controls a rational short Weierstrass model and the coordinates of **every** rational lift of any hit as follows. Use the first mark as origin, and choose a mark with both affine coordinates nonzero. There are enough marks since at most five affine points have $xy=0$. Scale by $y/x$ so that the chosen coordinates become equal, giving a unique rational short model. The resulting coordinates are piecewise rational functions of the marked data by the constructible reconstruction argument in Section 1. Adding one extra rational point and its target is quasi-finite over the marked map and target. The same polynomial-equation argument as in (1), now using ordinary height inequalities for roots of bounded-degree equations, gives logarithmic coordinate heights $O_d(\log(2N))$ for each such point. The origin itself can be counted separately.

Clear denominators by Weierstrass scaling to obtain an integral model whose coefficients and the lifted point coordinates still have logarithmic heights $O_d(L_N)$ with $L_N=\log(2N)$. Then

$$
X=1+\log|\Delta_{\min}|\ll_d L_N,\qquad
\widehat h(P)\ll_d L_N
$$

for every lift. Indeed the minimal discriminant divides the integral discriminant, and the degree-four duplication formula gives $h_x(2P)\le4h_x(P)+O_d(L_N)$, which telescopes. The bounded Szpiro ratio input and [Hindry–Silverman, Theorem 0.6 and the preceding height comparison](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0093/LOG_0024.pdf) give $\widehat h(P)\gg X$ for every nontorsion rational point. Here the discriminant is the minimal discriminant over $\mathbb Q$, which retains twist dependence. The bounded-discriminant cases can also be handled by Shafarevich finiteness.

Alternatively the bounded ratio follows directly from the ordinary abc input, for example [OpenAI's abc manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex). For minimal invariants $c_4^3-c_6^2=1728\Delta$ put $M=\max(|c_4|^3,c_6^2)$ and $D=\gcd(c_4^3,c_6^2)$. Minimality gives $D\ll\operatorname{rad}(\Delta)^{11}$ since at $p\ge5$ one cannot have both $p^4\mid c_4$ and $p^6\mid c_6$ by the short equation with coefficients $-c_4/48,-c_6/864$. At two and three increase those thresholds by the respective denominator valuations, giving an absolute extra factor. A zero invariant gives $M=D$. Otherwise apply abc with $\epsilon=1/10$ after dividing through by $D$ to obtain $M\ll D(M^{5/6}\operatorname{rad}(\Delta))^{11/10}$. Thus $|\Delta|\ll\operatorname{rad}(\Delta)^{O(1)}$, which bounds the Szpiro ratio since every bad prime divides the conductor.

For clarity the field-count input implies rank $r=o(X)$ uniformly as $X\to\infty$. For each $P\in E(\mathbb Q)$ the Galois field generated by its four halves contains $E[2]$, has degree at most $24$, and is unramified outside $2\Delta_{\min}$ by finite étaleness of multiplication by two at odd good primes. The field count gives $O_\eta(|2\Delta_{\min}|^\eta)$ choices for every $\eta>0$. Each supports at most $4^{24}$ classes modulo $2E(\mathbb Q)$, since the maps $\sigma\mapsto\sigma Q-Q\in E[2]$ for $2Q=P$ factor through this Galois group, and equal maps imply the halves differ by a rational point. Hence $2^r\le O_\eta(|2\Delta_{\min}|^\eta)$, as required.

In the Mordell–Weil lattice modulo torsion, Euclidean packing with norm $\sqrt{\widehat h}$ bounds the number of lifts by a bounded torsion factor times

$$
(1+C_d\sqrt{L_N/X})^r.
$$

The torsion factor is uniformly bounded by Mazur's theorem. The logarithm is $o(L_N)$ uniformly, since $X\log(1+C_d\sqrt{L_N/X})=O_d(L_N)$ and for bounded $X$ the ranks are bounded. This proves the proposed genus-one bound.

## 4. Combined consequence

Together with the other notes the proposed bounds for a degree-$d\ge2$ cover of the line over any number field of degree at most $l$ are as follows. Constants may depend on $l,d,g$ and $\epsilon$, and the arithmetic progression has coefficients in the field.

| Source and pole condition | Number of hits |
| --- | --- |
| Genus at least two | $O(1)$ |
| Genus one | $O(N^\epsilon)$ |
| Genus zero, at least two geometric poles | $O(N^\epsilon)$ |
| Genus zero, one geometric pole | $O(N^{1/d})$ |

For the first line use Alpöge's bounded-degree uniform point count. For the other lines apply the restriction-of-scalars argument in [Section 6 of the Hilbert note](UNIFORM_HILBERT.md). Each relevant geometric component over $\mathbb Q$ has bounded genus and degree at least $d$ and dominates the original curve after base change. Its genus is therefore at least that of the source by Riemann–Hurwitz, and its number of geometric poles is at least the original number by surjectivity. When it has genus zero and contributes a rational point, [the rational-map note](RATIONAL_IMAGES.md) applies. This yields the table.

The proof depends materially on the uniform block bounds in (1) and the passage to the differential order estimate in (2). Those are the principal targets for further specialist review. No effective value for the threshold $m$ or the implied constants is claimed.
