# What initial data can decide about a recurrence range

**Research handoff, 16 December 2026.** Willy Nilsson relayed suggestions from Claude Fable about rotation codings, active roots and Positivity. Codex developed the tests, reductions and counterexample below. The results concern the [same language and compiler](README.md) as the two-power proof. Priority and independent assessment remain open.

Fix a monic integer recurrence of order $r$ with integer initial vector, written $u(n+r)=\sum_{j<r}c_j u(n+j)$. Write $E$ for forward shift. We see one unary predicate

$$
 U(u)=\{x\in\mathbb N:\exists i,\ x=u(i)\}.
$$

We lose the index, multiplicity and all negative observations. In particular a nonnegative range can be finite even when infinitely many terms are positive.

## 1. Range finiteness and Ultimate Positivity

**The problems reduce effectively to each other, for all orders and without a root restriction.** Ultimate Positivity means $u(n)\ge 0$ at every sufficiently large index. The formulas and implications below are checked in Lean. The description of the effective maps on input lists is mathematical. No theorem about Turing machine indices for the maps is required or claimed here.

* To test Ultimate Positivity by range finiteness, take $v(n)=-2^n u(n)$. Its coefficients are $2^{r-j}c_j$. Each negative term of $u$ gives a value of $v$ at least $2^n$. Thus $U(v)$ is finite exactly when $u$ is ultimately nonnegative. See [Parity.boost_equation and ultimate](unified/Extensions/Parity.lean).
* For the converse choose any prime $p>\max_j |c_j|$ and set $D=(p^{2r})!$. Compute
  $B=\max(\{0\}\cup\{u(r+i):0\le i<D\})$.
  Then $U(u)$ is finite exactly when $B-u(n)$ is ultimately nonnegative. The new equation has characteristic polynomial $(X-1)(X^r-\sum c_j X^j)$. See [Ultimate.prime, affine_equation and finite_iff](unified/Extensions/Ultimate.lean). Trial division finds a prime and forward iteration computes the finite sample. The stride can be enormous.

### Why that sample suffices

[Ultimate.progression](unified/Extensions/Ultimate.lean) proves the following form of the **Skolem–Mahler–Lech theorem** for integer recurrences. For every $a\ge r$ and $y\in\mathbb Z$, either $u(a+Dn)=y$ for only finitely many $n$, or it holds for every $n$. The same $D$ works for all initial vectors of this equation and all $y$. This is an instance of a classical theorem, see [Lech, *A note on recurring series*](https://doi.org/10.1007/BF02590997). The Lean proof uses finite interpolation.

1. Put $\Delta=E^D-1$. We have $p^{2k}\mid(\Delta^k u)(a)$ for every $k$ and $a\ge r$. To lift one step, take a solution $w$ already divisible on this tail by $p^m$. Some two length-$r$ blocks of $w/p^m$ on the tail, at distance $1\le s\le p^{2r}$, agree modulo $p^2$. The sequence $(E^s-1)w$ therefore vanishes modulo $p^{m+2}$ on one block. The equation propagates this forwards. To go backwards use the earliest nonzero coefficient, invertible modulo $p^{m+2}$. The all-zero coefficient case vanishes on the tail. Since $s\mid D$, telescope to lift $\Delta w$. See [Ultimate.lift and powers](unified/Extensions/Ultimate.lean).
2. Suppose $u(a+Dn)=y$ at $k>0$ distinct indices. Truncate the Newton expansion
   $u(a+Dn)=\sum_{j=0}^n\binom nj(\Delta^j u)(a)$
   above their maximum, interpreting the binomials as falling factorial polynomials divided by $j!$. This polynomial agrees at all selected indices and at zero. The exponent of $p$ in $j!$ is at most $j$. Clear the remaining denominators with a common multiplier $d$ coprime to $p$. After subtracting $dy$ we obtain $F+p^k G$ over the integers with $\deg F<k$.
3. Replace $G$ by its remainder modulo the monic product of $X-n$ over the selected indices. The new polynomial has degree below $k$ and vanishes at those $k$ points. It is zero. At zero this forces $p^k\mid d(u(a)-y)$, so $p^k\mid u(a)-y$. With infinitely many occurrences, $k$ can be arbitrarily large. This proves equality at $a$ and then at every later starting point on the progression. See [Interpolation.newton and repeated](unified/Extensions/Interpolation.lean).
4. Each $y>B$ thus occurs only finitely often on each of the $D$ progressions. If the range is finite, only finitely many such $y$ occur at all. Hence eventually $u(n)\le B$. The reverse implication follows immediately from integrality. The argument supplies no bound on the last exceptional index.

### What follows for degree classification

The equivalence is specific to **finiteness**. The all-zero sequence and the sequence $u(n)=n$ both have decidable range theories. The former has finite range and the latter has infinite range. Consequently a proof that a degree algorithm decides range finiteness would need an additional construction. Nothing here rules out a reduction using one or more transformed instances.

Positivity asks about **every** index. For integer sequences it is equivalent to emptiness of $U(-1-u)$, since $-1-u(n)\ge0$ exactly when $u(n)<0$. Even a single negative term matters for that test. For background see Ouaknine and Worrell on [low-order Positivity](https://doi.org/10.1137/1.9781611973402.27) and [Ultimate Positivity for simple recurrences](https://doi.org/10.1007/978-3-662-43951-7_28).

## 2. A canonical predicate for nonnegative integer roots

Suppose $\prod_{a\in L}(E-a)u=0$ for an ascending list $L$ of nonnegative integers with repetitions. There is no minimality or growth promise. The [factor expansion](unified/Extensions/NormalForm.lean) translates the product into a monic recurrence of the expected order.

**Cancel inactive factors.** For a list $a::T$ and input $v$, compute $z=(\prod_{t\in T}(E-t)v)(0)$. The sequence inside this evaluation has the form $z a^n$. If $z=0$, discard $a$ and continue on $T,v$. Otherwise retain $a$ and continue on $T,(E-a)v$. [Trim.correct](unified/Extensions/Trim.lean) proves the retained list annihilates the original input and is minimal, including any initial transient. The key step lifts minimality back through a difference. If a shorter relation held on $v$, divide its shift polynomial by $X-a$. The remainder must vanish since a retained factor has nonzero test value. The quotient would contradict minimality on the differenced sequence.

**Test the sign.** Write the retained list as $T$ followed by its largest root $b$. With $z=(\prod_{t\in T}(E-t)u)(0)$, the nonnegative range is infinite precisely when

$$
 z>0\qquad\text{and}\qquad (b\ge2\ \text{or}\ (b=1\text{ and }1\in T)).
$$

The empty list gives the zero sequence. A simple largest root 1 gives an eventually constant sequence. In the growing case successive differences can be undone from the largest rate downwards. For example, $(E-a)v(n)\ge a^n$ eventually with $a\ge1$ forces $v(n)\ge a^n$ eventually by summing the inequality, even from a negative initial value. The zero factor shifts the sequence. Applying the same argument to $-u$ handles a negative sign. See [NormalForm.growth, dies and infinite_iff](unified/Extensions/NormalForm.lean).

**Replace the initial vector.** In the infinite case use the retained equation with initial vector $(0,\ldots,0,1)$. Its sequence is minimal and eventually strictly increasing. The two ranges define one another by the [solution recovery theorem](lean/Extensions/Recovery.lean). In the finite case the predicate is Presburger-definable. [Trim.classify](unified/Extensions/Trim.lean) gives both equivalences for every oracle, for truth and for compilation. [Trim.finite_input](unified/Extensions/Trim.lean) uses just the first $|L|$ values to choose the case and reference. This selects **one canonical predicate**. Computing the degree of every canonical predicate is still a separate problem.

## 3. Signs and lost labels

For arbitrary integer roots take even and odd subsequences. The identity $(E+a)(E-a)=E^2-a^2$ supplies a split presentation on each, with the squared roots sorted. Cancel factors independently, since opposite roots can merge or disappear. The full range is infinite iff either branch passes its test. [Parity.squares, finite_input and infinite_iff](unified/Extensions/Parity.lean) prove the test uses at most the first $2r$ values, including those computed by one further block of the recurrence.

Here is why combining branch degrees is harder. For every integer $t\ge0$ put

$$
 u_t(2m)=2m+2,\qquad u_t(2m+1)=2m^2+2+t.
$$

These positive sequences all have minimal polynomial $(X^2-1)^3$. In particular

$$
 4u_t(n)=n^2+9+2t+(-1)^n(-n^2+4n-1-2t).
$$

The roots, multiplicities, leading coefficients and power relations agree. On each parity the leading coefficient is positive and independent of $t$. To check minimality, the linear functional with weights $(6-t,2,2t-2,-2,-t)$ on five consecutive terms vanishes at starts $0,1,2,3,4$ and gives 16 at start 5. Shift any proposed shorter relation to end at start 5 and apply the functional.

| Parameter | Observed range | Strength |
| --- | --- | --- |
| Even $t$ | Exactly the positive even numbers | Computable truth and compiler |
| Odd $t$ | Positive even numbers and $2m^2+2+t$ | True arithmetic, with a noncomputable fixed query |

For odd $t$ the test $2x+2+t\in U(u_t)$ recovers exactly the squares. Conversely the squares define this range. [ResidueMask](unified/Extensions/ResidueMask.lean) checks the identity, minimality, positivity and both outcomes. Already $t=0,1$ differ pointwise by at most one. A classifier based solely on the proposed root and sign data fails even with the two parity tests. The [earlier classification proposal](../two-power-degree/Classification.md) explicitly removes residue classes covered by affine branches before selecting a degree. This example explains the need for that step.

## 4. Reproduction

[normal_form.py](normal_form.py) reads integer coefficients and initial values, oldest first. It splits the signed polynomial by first factoring $(-1)^r P(T)P(-T)$ in $T^2$ and checking each signed factor by division. The code rejects polynomials outside the integer-root class. It reports the active lists, sign readings and finiteness result. For nonnegative roots it also returns the canonical initial vector when needed. The Python factorization and diagnostics are separate from the Lean proofs on supplied factorizations.

```sh
echo '{"initial":[1,2],"coefficients":[-2,3]}' | python3 -I -S -B normal_form.py
echo '{"initial":[2,3,4,5,6,11],"coefficients":[1,0,-3,0,3,0]}' | python3 -I -S -B normal_form.py
python3 -I -S -B check.py
```

[The tests](check.py) compare 6,765 small signed presentations against independent rational Hankel elimination and direct evaluation. They include six masking examples, 39 modular stride checks by polynomial powering and 819 checks of both transformed equations. The [combined replay instructions](README.md#combined-theorem-on-lean-4360) cover all Lean files linked above.
