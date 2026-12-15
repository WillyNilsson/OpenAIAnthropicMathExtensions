# Genus-zero sections and varieties of minimal degree

Research note, 15 December 2026. ChatGPT performed the mathematical work under Willy Nilsson's direction. This is a proposed written deduction from classical results. There is no independent expert review, formal verification or priority claim.

## Statement

In the setting of [the projective note](PROJECTIVE.md), suppose the smooth general line section has genus zero and the degree $d$ is at least three. Then the proposed bound is

$$
N_f(B)\ll_f B^n.
$$

The same argument works over a fixed number field $K$, with constants also depending on $K$, for multiplicative projective height relative to $K$, namely the absolute multiplicative height raised to $[K:\mathbb Q]$. There is no use of the recent arithmetic inputs in this case.

## 1. Completing the linear system

Take the smooth projective resolution $g:Y\to\mathbb P^n$ of the normalized cover as in the projective note. We may assume geometric integrality, since otherwise the smooth part over the étale open has no rational points. A fixed proper closed exceptional locus in the target contributes $O_f(B^n)$ by the projective grid bound. Over number fields the same bound follows by choosing representatives in fixed ideal classes balanced at infinity by units and using the polynomial grid bound in each box.

The line bundle $L=g^*\mathcal O(1)$ is big, nef and base-point free with $L^n=d$. Over the algebraic closure, choose a smooth integral flag $Y_n=Y,\ldots,Y_1$ by successive general pullbacks of hyperplanes as in the projective note. Write $L_j$ for the restriction to $Y_j$. For $j\ge2$, Kawamata–Viehweg vanishing and Serre duality give
$H^1(Y_j,-L_j)=0$
since $L_j$ remains big and nef. Thus $H^1(Y_j,\mathcal O)$ injects into $H^1(Y_{j-1},\mathcal O)$. The bottom curve has genus zero, so these groups all vanish. The exact sequences

$$
0\to\mathcal O_{Y_j}\to L_j\to L_{j-1}\to0
$$

give $h^0(Y,L)=d+1+(n-1)=d+n$. Dimensions of global sections agree over the ground field by flat base change.

The complete system maps $Y$ to a nondegenerate variety $Z\subset\mathbb P^{d+n-1}$ of dimension $n$. The degree bound for nondegenerate integral varieties gives $\deg Z\ge\operatorname{codim}Z+1=d$, while the degree of the map times $\deg Z$ is $L^n=d$. Hence $Z$ is of minimal degree and the map is birational. The original map is a linear projection on $Z$ with center disjoint from $Z$, since the original subsystem is base-point free. In particular a lift of a target point of height at most $B$ gives a point of $Z$ of height $O_f(B)$ by height functoriality for the common line bundle. Counting the points of $Z$ suffices, since the projection is single-valued.

## 2. Forms over the ground field

By the classical Del Pezzo–Bertini classification, over the algebraic closure $Z$ is a smooth variety of minimal degree or a linear cone over one. For $d\ge3$ the smooth possibilities are a rational normal scroll, including a rational normal curve, and the Veronese surface of degree four. See Eisenbud and Harris, *On varieties of minimal degree (a centennial account)*, and [the classification recalled here](https://archive.ymsc.tsinghua.edu.cn/pacm_download/21/873-JDG-87-3-A3-coskun.pdf).

For a nontrivial cone, the vertex is the singular locus as a reduced set and therefore is a linear space defined over $K$. Choose a complementary linear space over $K$. Its section $W$ is a smooth form of the base. In these coordinates the equations concern only the base coordinates. This follows after extension to the algebraic closure and hence over $K$. In the smooth case put $W=Z$. Write $r=\dim W$. The vertex contributes $n-r$ free vector coordinates, and a point off the vertex projects to $W(K)$. We may consequently assume that $W(K)$ is nonempty.

A form of the rational normal curve with a rational point is split. A form of the Veronese surface is a Severi–Brauer surface, likewise split by a rational point. In either case its given hyperplane system is the complete system of the corresponding degree on the split projective space, as can be checked after base change.

For a smooth scroll of dimension $r\ge2$ write its geometric model as
$\mathbb P(\bigoplus_{i=1}^r\mathcal O(a_i))$
over $\mathbb P^1$, with $a_i\ge1$ and $\sum a_i=d$, in its tautological embedding. Its ruling descends. For $r\ge3$ any linear $(r-1)$-plane maps constantly to the parameter line, since projective space of dimension at least two has no nonconstant morphism to $\mathbb P^1$. Thus such planes are exactly the fibers. For $r=2$, a line mapping to the parameter line with positive degree $e$ gives a quotient of $\bigoplus_i\mathcal O(ea_i)$ onto $\mathcal O(1)$. This requires $e=1$ and at least one $a_i=1$. At most one such summand occurs because $d\ge3$, so there is at most one nonfiber line. Thus the ruling is the unique moving family in both cases.

The ruling parameter curve and incidence therefore descend by Galois descent, giving a morphism to a form of $\mathbb P^1$. The rational point of $W$ splits that form. Push forward the hyperplane line bundle along the ruling. Cohomology and base change give a rank-$r$ vector bundle on $\mathbb P^1_K$, whose projectivization recovers $W$ with its tautological bundle since the evaluation isomorphism can be checked after base extension. By splitting of vector bundles on the projective line this is the standard split scroll. The embedding uses its complete system by base change. All resulting coordinate changes are fixed over $K$, so they affect the counting constant only.

## 3. Counting cone vectors

First take $K=\mathbb Q$. Overcount by integral vectors of sup norm at most a fixed multiple of $B$. The vertex coordinates cost $O_f(B^{n-r})$, so it is enough to count $O_f(B^r)$ vectors on the affine cone of $W$.

For a scroll, including the curve case $r=1$, choose a primitive integer pair $(u,v)$ of height $T=\max(|u|,|v|)$ as the ruling parameter. The vector consists of blocks

$$
z_i(u^{a_i},u^{a_i-1}v,\ldots,v^{a_i}).
$$

The monomial vector in each block is primitive, so $z_i$ is integral. For an active set $J$ of nonzero blocks, each active scalar has $O_f(B/T^{a_i})$ choices. There are $O(T)$ parameter pairs at height $T$. Since $T\ll_f B$ for any active block, the count for a fixed nonempty $J$ is at most

$$
O_f\left(B^{|J|}\sum_{T\ll_f B} T^{1-\sum_{i\in J}a_i}\right).
$$

For the full set the sum converges because $d\ge3$. For a proper nonempty subset the sum is $O_f(B)$ and $|J|+1\le r$. The zero vector contributes one. For the Veronese surface a primitive triple at height $T$ has $O(T^2)$ choices and its quadratic monomial vector is primitive. The nonzero scalar has $O_f(B/T^2)$ choices and $T\ll_f\sqrt B$, giving $O_f(B^{3/2})$ vectors, sufficient for $r=2$.

For a fixed number field let $l=[K:\mathbb Q]$. For each projective point choose integral coordinates generating one of finitely many fixed ideal representatives. Balance by units so the maximum coordinate size at each embedding is $O_K(B^{1/l})$, using the logarithmic unit lattice. Fixed coordinate changes require at most a fixed common denominator. Each free vertex coordinate then costs $O_K(B)$ by lattice counting.

For the parameter pair with relative height in $[T,2T)$, balance similarly. Its maximum size at **each** embedding is comparable to $T^{1/l}$ by the product formula for the height and the fixed ideal. There are $O_K(T^2)$ pairs in a dyadic shell. If the pair generates $I$, the monomial entries generate $I^{a_i}$. Thus $z_i$ is in the fixed fractional ideal $I^{-a_i}$ with embedding sizes $O_f((B/T^{a_i})^{1/l})$. Nonzero choices require $B/T^{a_i}\gg_f1$ by the norm and number $O_f(B/T^{a_i})$ by lattice counting. The previous sum is replaced by the dyadic sum of $T^{2-\sum_{i\in J}a_i}$, with the same conclusion. For Veronese, dyadic triple counts are $O_K(T^3)$ and the scalar costs $O_f(B/T^2)$, again sufficient. This proves the claimed bound.

The degree restriction matters. The full-block sum at degree two can grow logarithmically and the quadric surface may have two rulings. This proof asserts no logarithm-free estimate for that case.
