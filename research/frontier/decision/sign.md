# A sharp arity boundary for comparing recurrence values at named indices

Fix any integer $B\ge 2$ and let $A_n=nB^n$ for $n\in\mathbb N$, including zero. Research directed by Willy Nilsson, mathematical argument by ChatGPT. This is a proposed proof without independent human review, formal verification or priority determination.

**Theorem.** Expand $(\mathbb N,0,1,+,<)$ by any finite list of relations testing the sign of integer linear combinations of at most three terms $A_n$ at given indices. The entire first-order theory is decidable. Constants in the linear combinations are allowed. The following single four-argument relation, on its own with addition and numerals, defines ordinary multiplication by a positive existential conjunction with exactly one auxiliary tuple on each true instance:
$$
 R(x,y,z,w)\qquad\Longleftrightarrow\qquad A_x+B A_w\ge B A_y+A_z.
$$
In particular its positive existential theory is undecidable. The variables here name indices. The original one-predicate problem with an unordered set of values is a different language.

## Up to three terms

Every such sign relation is effectively definable in $(\mathbb N,0,1,+,<,n\mapsto B^n)$, whose first-order theory is decidable by [Semënov's criterion](https://doi.org/10.1070/IM1984v022n03ABEH001456), as applied to arbitrary integer bases in [Karimov, Nieuwveld and Ouaknine, p. 9](https://arxiv.org/pdf/2609.20415#page=9). We give the definition by finite cases. Remove zero coefficients, try all weak orderings of the indices and let $H\ge1$ bound the sum of absolute coefficients including the constant $c$.

One term is immediate by monotonicity and growth. With at least two terms, write the top two indices as $n+f,n$, allowing ties. For $B^f>2H$ the highest coefficient forces the sign. Otherwise fix one of the finitely many $f$. After collecting the top pair, the form is
$$
 [U n+V]B^n + a m B^m+c,\qquad m\le n,
$$
where $U,V,a$ are fixed integers. The term involving $m$ may be absent, in which case take $a=0$ and use the dummy index $m=0$. If $U\ne0$, for $n>2|V|+2|c|+1$ and $B^{n-m}>2|a|$ the sign is that of $U$. Bounded $n$ gives a finite check. A bounded gap $n-m=h$ gives a fixed affine function of $m$ times $B^m$, plus $c$, so the sign is effectively constant beyond a computable threshold, including when the affine function vanishes identically.

If $U=0$ and $a=0$ use the sign of $V B^n+c$ directly. Otherwise when $B^m>|c|$ compare the integer $V B^{n-m}+a m$ to zero. A nonzero integer fixes the sign, and at zero use $c$. For the finitely many smaller $m$ substitute the value directly. Each comparison uses just addition, order and the power function, proving decidability.

## Four terms give powers and divisibility

All tests from here on use only addition, fixed numerals, $R$, existential quantification, conjunction and disjunction. Write inequalities using nonnegative slack variables. Fixed multiples denote repeated sums.

For $d\ge1$ put $D=2B d$ and $C=B^{2B}$. For $e\ge D$ use
$$
 x=m+D+e+1,\quad y=m+D+e,\quad z=m+D+1,\quad w=m.
$$
Since $A_{y+1}-B A_y=B^{y+1}$, the comparison $R(x,y,z,w)$ is equivalent to
$$
 m\le F(e,D)=\frac{B^e-D-1}{1-B^{-D}}.
$$
The number $F(e,D)$ is positive and never integral in this range. Indeed let $e=qD+r$, $0\le r<D$, and $S=\sum_{j=0}^q B^{e-jD}$. Geometric summation gives
$$
 F(e,D)+D+1=S+\frac{B^r-D-1}{B^D-1}.
$$
The fraction has absolute value less than one for $D\ge4$. Its numerator cannot vanish because $D$ is a positive multiple of $B$ and $B^r\ne D+1$.

Consequently $H(e,D)=\lfloor F(e,D)\rfloor+D+1$ has a positive existential definition. Require $R(x,y,z,w)$ at $m$ and the reversed comparison $R(z+1,w+1,x+1,y+1)$ at $m+1$, and return $m+D+1$. The second comparison tests $m+1\ge F(e,D)$, which is strict by nonintegrality. Each auxiliary value is forced.

Let $t$ be the least exponent with $B^t>D+1$. Since $2^{D-1}>D+1$ for $D\ge4$, we have $1\le t<D$ and
$$
 H(e,D)=S-\mathbf1_{r<t}.
$$
Taking $e=D$ gives $H(D,D)=B^D=C^d$ for positive $d$. For arbitrary $d\ge0$ use this test at $d+1$ and divide by the fixed constant $C$ by a linear equation. For divisibility observe
$$
 H(e+1,D)-B H(e,D)=
 \begin{cases}
 B-1&0\le r<t-1,\\
 B&r=t-1,\\
 0&t\le r<D.
 \end{cases}
$$
At the wrap from $D-1$ to zero the new summand $1$ cancels the new indicator. Thus the event $H(e+1,D)=B H(e,D)+B$ occurs exactly at remainder $t-1$. There is no need to specify a logarithm. Recover $t$ uniquely by requiring $1\le t<D$ and this event at $e=D+t-1$. For $n\ge0$ require the same event at $e=2B(n+d)+t-1$. This is equivalent to $D\mid 2B(n+d)$, or $d\mid n$. This gives one positive existential conjunction for divisibility by any positive integer. Its auxiliary values are unique, even for $n=0$.

## From divisibility to multiplication

For any $x,y\in\mathbb N$, put $a=x+y+1$, $M=C^a$. Both $M$ and $M^2=C^{2a}$ are available by the preceding construction. We have $M>x+1$ and $M>xy+y$ since $C\ge16$ and $16^a>a^2$ for $a\ge1$. Require
$$
 T<M^2-M,\qquad M\mid T,\qquad (M-1)\mid(T-x).
$$
All subtractions are implemented by adding nonnegative variables to the smaller side. The first two constraints give $T=kM$ with $0\le k<M-1$. As $M\equiv1\pmod{M-1}$ the third forces $k=x$. Conversely $T=xM$ satisfies every condition. Finally require
$$
 z<M-y,\qquad (M-y)\mid(T-z).
$$
Since $M\equiv y\pmod{M-y}$, $z\equiv xy\pmod{M-y}$. The bound $xy<M-y$ makes $z=xy$ the only possibility, and this value satisfies all conditions including $z\le T$.

Every variable product in the proof of correctness is absent from the defining tests. Every auxiliary is unique, including nonnegative slack variables. There are exactly 28 uses of the same four-argument comparison if no subexpressions are shared. Each of two power tests uses two calls to $R$, and each of three divisibility tests uses two events of four calls each. The Davis–Putnam–Robinson–Matiyasevich theorem now gives undecidability.
