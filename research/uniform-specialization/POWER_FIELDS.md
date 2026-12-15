# Powers in number fields and the position of zero

Research note, 15 December 2026. ChatGPT performed the mathematical work and writing under Willy Nilsson's direction. These are written deductions from stated upstream inputs. They have no formal verification, independent human review or claim of priority.

## Proposed theorem

Fix integers $d\ge1$ and $k\ge2$. Let $K$ be any number field of degree at most $d$. For $\alpha,\beta\in K$, $\alpha\ne0$, let $c=\beta/\alpha$ and

$$
S=\{0\le t<N:\ t\in\mathbb Z,\ \alpha t+\beta=x^k
              \text{ for some }x\in K\}.
$$

With $N$ a positive integer and $\epsilon>0$, the following bounds are uniform in the field, its discriminant and both coefficients.

| Position of zero | Proposed bound |
|---|---|
| $c\in\mathbb Q$ | $|S|\ll_{d,k}N^{1/k}$ |
| $c\notin\mathbb Q$ | $|S|\ll_{d,k,\epsilon}N^\epsilon$ |
| $e=[\mathbb Q(c):\mathbb Q]\ge2$ and $(e+1)(1-1/k)>2$ | $|S|\ll_{d,k}1$ |

The first exponent is attained already by $\alpha=1,\ \beta=0$. The third row leaves just $(e,k)=(2,2),(2,3),(3,2)$ of the second row outside its scope. The distinction concerns the index $-c$ where the progression vanishes, even when the index is outside the window. An arbitrary common multiplier keeps this distinction intact.

The first row uses [the rational progression bound](POWERS.md). The second uses the **bounded-degree** empty-boundary version of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), over $\mathbb Q$ with degree bound $d$. The third uses [the uniform Mordell input U](UNIFORM_HILBERT.md) over $\mathbb Q$. The second and third arguments are independent after the reduction below. For comparison, [Hexagon 2612.00882v1](https://hexagonmath.org/2612.00882v1) reports progression bounds for rational progressions with roots in number fields, among other results. The present question allows the progression itself to vary over number fields.

## 1. Reducing the field of the root ratios

Discard at most one zero value. Choose one root $x_t$ for each remaining hit, and put $L=\mathbb Q(c)$. For a fixed hit $t_*$ the ratios $z_t=x_t/x_{t_*}$ have $z_t^k=(t+c)/(t_*+c)\in L^*$. Take a normal closure $E$ of $K$ over $\mathbb Q$. Partition the indices by the lists

$$
(\sigma z_t/z_t)_{\sigma\in\operatorname{Gal}(E/L)}.
$$

These lists take at most $k^{d!}$ values, since each entry is a $k$th root of unity. Within one class choose a reference $t_0$. Then

$$
y_t=x_t/x_{t_0}\in L,\qquad
y_t^k=(t+c)/(t_0+c). \tag{1}
$$

Indeed the ratio is fixed by the whole group. If $L=\mathbb Q$, clear denominators of the progression on the right by a common positive $k$th power, reversing the progression if its step is negative. A rational $k$th root of an integer is integral. [The rational result](POWERS.md) bounds each class by $O_k(N^{1/k})$, increasing the constant to include the finitely many small lengths. This proves the first row.

## 2. Bounding the height of the zero

Suppose $e=[L:\mathbb Q]\ge2$. Write $h$ for absolute logarithmic Weil height and $\Delta(L)=\log|\operatorname{disc}L|/e$. We will use the elementary estimate

$$
\Delta(L)\le 2d^2 h(c)+O_d(1). \tag{2}
$$

Indeed the positive leading coefficient $a$ of a primitive minimal polynomial of $c$ satisfies $\log a\le e h(c)$ by the height formula. Then $a c$ is an algebraic integer generating $L$ and has height at most $(e+1)h(c)$. The field discriminant divides the discriminant of this generator. Bounding each conjugate difference by twice the product of the two maxima with one gives (2).

Set $m=8d^2+10$. If the class has fewer than $m$ hits there is nothing to prove. Otherwise choose any $m$ of them, including $t_0$. The points $[X_i]=[y_{t_i}]$ satisfy

$$
X_i^k=t_i u+v,\qquad [u:v]=[1:c].
$$

Here $u,v$ are determined from the first two equations. The field of definition of the point together with the rational target tuple is **exactly** $L$, since $v/u$ recovers $c$. Over the open base of distinct targets, the fibers are smooth geometrically integral complete-intersection curves in $\mathbb P^{m-1}$, by the same finite power map and Jacobian argument as in [the six-hit construction](POWERS.md). With $H$ a hyperplane, their canonical class is $((m-2)k-m)H$. The morphism $p=[u:v]$ has $p^*\mathcal O(1)=kH$, since $u,v$ never vanish together.

Here the discriminant term of Theorem A must be retained. Put $b=2d^2+1$. On every geometric fiber the divisor $K_{\rm fiber}-b p^*\mathcal O(1)$ has positive degree, since $(m-2)k-m>bk$. We spell out the uniform argument for the whole family.

Take any integral closed subvariety of the total space over $\mathbb Q$ and replace the base by the closure of its image. Resolve a projective graph compactification to a smooth projective $Y$ with maps $p$ to the projective line and $q$ to the projective base closure. Work on the dense isomorphism open and handle its complement by induction on dimension. On a one-dimensional geometric generic fiber each component is birational to the full smooth fiber curve, so $K_Y-bp^*\mathcal O(1)$ has positive degree there. In relative dimension zero the generic fiber is finite. Thus for an ample divisor $M$ on $Y$ there are positive integers $l,j$ with

$$
l(K_Y-bp^*\mathcal O(1))-M+jq^*H_{\rm base}
$$

effective up to linear equivalence. Indeed first obtain a nonzero section on the generic fiber for sufficiently large $l$, then twist the direct image by a high power of the base hyperplane. This is the [height argument of §2](UNIFORM_HILBERT.md) with an extra divisor subtracted.

Off the section's zero locus, apply Theorem A with tolerance $1/(2l)$ and ample divisor $M$. Away from its further proper exceptional locus the points under consideration satisfy

$$
h_M\le l\big(\Delta(L)-b h(c)\big)+\tfrac12 h_M
         +j h_{\rm base}+O(1).
$$

Birational isomorphism on this open preserves the point's field. By (2), after choosing a nonnegative ample height we get $h(c)\ll 1+h_{\rm base}$. Repeating on the finitely many omitted subvarieties proves the estimate throughout, with constants depending only on the fixed family. The targets are integers of size at most $N$, whence

$$
h(c)\ll_{d,k}\log(2N). \tag{3}
$$

The growing number of target coordinates was chosen solely to absorb the field discriminant. Applying the rational-point inequality to a varying field without this term would give no such conclusion.

## 3. Two conjugates give a fixed product

Choose embeddings of $L$ with different images $c_1,c_2$ of $c$. For $i=1,2$ adjoin to the normal closure of $L$ a fixed $k$th root of $t_0+c_i$, and also adjoin the $k$th roots of unity. The resulting field $F$ has degree bounded in terms of $d,k$. Multiply each conjugate of $y_t$ under the chosen embeddings by the corresponding fixed root to obtain $w_i\in F$ satisfying $w_i^k=t+c_i$. Put $W_i=a w_i$ using the common leading coefficient $a$ in (2). Both $W_i$ are algebraic integers, since their $k$th powers are. Every archimedean conjugate has absolute value at most $(2N)^{O_{d,k}(1)}$ by (3). We now have

$$
\prod_{\zeta^k=1}(W_1-\zeta W_2)=a^k(c_1-c_2)\ne0. \tag{4}
$$

The right side is a fixed algebraic integer of polynomially bounded absolute norm. Every factor on the left generates an ideal dividing the ideal of that integer. The number of such ideals is $O_{d,k,\epsilon}(N^\epsilon)$ for every $\epsilon>0$, by the ordinary divisor bound since at most $[F:\mathbb Q]$ primes lie above each rational prime.

For each ideal, its generators in the indicated size range differ by units whose logarithms at the archimedean places are $O_{d,k}(\log(2N))$. Indeed each generator in this range has nonzero integral norm, giving a reciprocal polynomial lower bound at every embedding. The logarithm vectors of units modulo torsion are separated by a positive constant depending only on the degree. This follows from Northcott finiteness for bounded-degree numbers of bounded height and the fact that height-zero units are roots of unity. The torsion order is also bounded by degree. Packing therefore gives at most a fixed power of $\log(2N)$ choices per ideal, uniformly in $F$.

Two factors with distinct roots of unity determine $W_1,W_2$, hence $t$. Taking sufficiently small divisor exponents before multiplying the two counts proves the second row, including all classes.

## 4. Constant bounds away from three pairs

On the open rational line excluding the conjugates of $-c$, take the restriction of scalars of (1) with common parameter $t$, as in [§6](UNIFORM_HILBERT.md). Every hit in the class gives a rational lift. Over $\overline{\mathbb Q}$ the cover is the product over this line of the $e$ cyclic degree-$k$ covers with equations $Y_i^k=(t+c_i)/(t_0+c_i)$, now using all conjugates. Its normalization is geometrically integral of degree $k^e$. Indeed each successive extension is totally ramified at its own finite branch point where the preceding compositum is unramified, so each degree is $k$.

The $e$ finite branch points and infinity have inertia order $k$. At infinity the ratios of the right sides are units with $k$th roots in the completed local field over the algebraically closed constants, so one ramified root suffices there. Riemann–Hurwitz gives

$$
2g-2=k^e\big((e+1)(1-1/k)-2\big).
$$

No rational index is a removed point when $e\ge2$. If the expression is positive, U bounds the number of rational lifts uniformly in the genus, which is bounded in terms of $d,k$. Summing over the bounded number of classes proves the third row.
