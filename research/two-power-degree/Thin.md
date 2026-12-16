# A clipped repeated root with very sparse observations

**Proposed reduction · 15 December 2026**

GPT-6.3 Astra supplied this counterexample to unrestricted state recovery in its [first reading, Section 6](astra-state-recovery.txt). Codex gives a different gap argument below which also reduces its complete theory to a question about a colored order. This does not assign that order an exact Turing degree.

**Follow-up.** [Curves.md](Curves.md) shows that the hits below include many multiples of convergent denominators and considers a different two-phase example with a curved zero set. The order-theory question in Section 4 remains open.

## 1. A phase window that shrinks

Let $z=3+4i$, $w=z/5=e^{2\pi i\alpha}$, and

$$
 u_n=5^n+n(z^n+\bar z^n-2\cdot5^n)
     =5^n\bigl(1-2n(1-\cos(2\pi n\alpha))\bigr).
$$

This is an integer linear recurrence annihilated by $(X-5)^2(X^2-6X+25)^2$. The phase $w$ is not a root of unity since the only roots of unity in $\mathbb Q(i)$ are the Gaussian units. Its normalized highest-degree part is nonpositive everywhere. Nevertheless along all sufficiently large convergent denominators $q$ we have $\|q\alpha\|<1/q$ and $2q(1-\cos(2\pi q\alpha))=O(1/q)$. Infinitely many terms are positive.

Put $S=\{n:u_n\ge0\}$ and $U=\{u_n:n\in S\}$. Every $n\in S$ with $n>0$ has $\|n\alpha\|\le C/\sqrt n$ by the elementary lower bound for $1-\cos$ on the half-period. If $n,n+h\in S$ with $h>0$, then $\|h\alpha\|\le2C/\sqrt n$. The effective two-logarithm bound for the fixed algebraic $w$ and $-1$ gives $\|h\alpha\|\ge c h^{-A}$. Thus $h\ge c_1 n^\delta$ for a fixed effective $\delta>0$.

## 2. A lower bound at the edge

Let $\xi_\pm$ be the two roots of $n X^2+(1-2n)X+n$. They are on the unit circle, have degree at most two and logarithmic height $O(\log(2+n))$. For $v=w^n$ we have

$$
 u_n/5^n=n v^{-1}(v-\xi_+)(v-\xi_-).
$$

For sufficiently large $n$, $v$ cannot equal either root because its height is $n h(w)$ with $h(w)>0$. The complex linear-forms-in-logarithms estimate gives, for both signs,

$$
 |w^n-\xi_\pm|\ge \exp(-C_2\log^2(2+n)).
$$

Indeed the field degree is at most four, the only varying height is $O(\log(2+n))$, and the exponent bound is $O(n)$ after adjusting the arguments by a multiple of the logarithm of $-1$. Use the bounded-degree, height-dependent form of [Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19), also discussed in [Karimov, Nieuwveld and Ouaknine, Section 2.3](https://arxiv.org/pdf/2609.20415). Therefore on the positive tail

$$
 5^n \exp(-C_3\log^2(2+n)) \le u_n \le 5^n .
$$

Together with the gap estimate this proves $u_{n+h}/u_n\to\infty$ uniformly over successive sufficiently late observations. For $h\le n$ use $c_1n^\delta\log5-C_3\log^2(2+2n)\to\infty$ in the logarithm. For $h>n$ use $h\log5-C_3\log^2(2+2h)$. The thresholds are effective. Thus after finite changes the observed order agrees with time order and the increasing list has successive ratios tending effectively to infinity.

## 3. Why the full state cannot be recovered

This argument works for any increasing infinite range $v_i$ with $v_{i+1}/v_i\to\infty$. Suppose it defines the powers of five over addition. Eliminate ordinary bound variables as in [Section 2 of the two-base note](README.md), keeping one free value $x$ and quantifiers over ordered list indices. Take a common positive multiple $M$ of the remaining congruence moduli. For all sufficiently large $x=5^n$, truth differs at $x+M$. Thus some comparison must change for some finite tuple of values. This forces an equality

$$
 a x=c+\sum_{j=1}^k b_j v_{i_j}
$$

with $a\ne0$, from a fixed finite set of coefficient patterns. The bounded integer discrepancy from the step $M$ is absorbed in $c$.

Combine repeated indices and remove zero coefficients. For large $x$ the largest surviving list value must be within fixed positive constant factors of $x$ because all earlier terms together are negligible compared to it. The intervals $[c_4v_i,C_4v_i]$ cannot cover every large power of five since the ratios between successive intervals tend to infinity. Contradiction.

For the displayed recurrence, a full consecutive state would isolate the $5$-primary component $(1-2n)5^n$ by a rational shift polynomial. One further difference recovers $5^n$. The clipped range therefore cannot define the full state. The characteristic polynomial alone would give a misleading answer if one assumed access to the full ordered sequence.

## 4. A smaller problem with exactly the same truth degree

For a fixed effectively given increasing infinite range $v_i$ with successive ratios tending effectively to infinity, form its ordered word with predicates $C_{m,r}(i)$ meaning $v_i\equiv r\bmod m$, for every positive modulus $m$ and residue $r$. Each input formula uses only finitely many of the effectively indexed colors.

The first-order theory of this colored order and the first-order additive theory with the range predicate effectively translate to one another on sentences.

* The order and residue colors are interpretable on the ordered range using additive congruences.
* In the other direction eliminate ordinary quantifiers first. Replace each congruence by the finite residue cases. In each comparison, split into order and equality patterns on indices, collecting coefficients. Compute a cutoff beyond which the highest surviving term dominates the constant and all smaller terms together. The sign is then the sign of that coefficient. If all surviving indices are below the cutoff, tabulate the finite initial values. Each fixed initial index can be named by its number of predecessors.

Thus for the example the outstanding question is exactly the order theory of the hits of the shrinking window, colored by the eventually periodic residues of $u_n$ at the retained times. The chronological residue sequence before filtering is effectively ultimately periodic modulo each $m$. That observation alone tells us nothing about eventual periodicity **after** filtering. We claim neither decidability nor a particular jump degree for this colored order. Section 3 already rules out ordinary multiplication in this example, since multiplication would define the powers of five.

This work is an unverified written argument. Finitely many computed hits illustrate the mechanism but do not certify its asymptotic or definability conclusions.
