# What a long run reveals | First-order truth beyond finite factors

17 December 2026 · Willy Nilsson’s recurrence project · Research draft

## 1. What a long run reveals

*Willy Nilsson’s recurrence project · Research draft by Codex. This is the bounded follow-up to the block experiment suggested by Claude Fable. It concerns a computable irrational rotation. The proof and novelty await independent review.*

Let $0<\theta<1/2$ be irrational. In increasing order take all positive times $n$ such that
$$
 \|n\theta\|<R(n),\qquad R(n)=\pi^{-1}\arcsin(1/(2\sqrt n)).
$$
The word $W_m$ records these times modulo $m$. Its structure has order on positions and one unary predicate per colour. It has no operation on positions besides order. A factor is a contiguous finite string of colours.

### Proposed separation theorem

There is a computable $\theta$ with computable hits, every finite positive continued-fraction digit string recurring infinitely often and
$$
 q_{j+1}\le 30q_j^{3/2}\qquad(j\ge0),
$$
where $q_j$ are the convergent denominators. For this single angle the following hold.

- Uniformly in $m\ge2$ and the factor, one can decide whether it occurs at all and whether it occurs infinitely often. For each length there is an explicit time beyond which only recurrent factors appear.
- Already $\operatorname{Th}(W_{125})$ has Turing degree $0''$. A specified family of first-order tests on runs of gaps suffices for the lower bound. On this family even the number of quantifier alternations can be bounded independently of the test.

> Fixed-length tests lose information about the changing gaps on opposite sides of an arbitrarily long run. A first-order formula can inspect both sides without counting the intervening positions. Several such comparisons recover the upper limit of a computable sequence.

The circle point is deliberately chosen transcendental. The result challenges a proposed sufficiency criterion for the word problem. It leaves the degree of the Gaussian example and the classification of integer recurrence ranges open. The second jump is among the four candidate degrees.

Sections 2–8 give the degree argument. Sections 9–11 prove the assertions on finite factors, including the effective cutoff. Sections 12–13 give the experiments and the scope of the conclusion.

---

## 2. The sentence that reads across a run

A gap letter is the difference of the colours at successive positions, reduced modulo 125. Each letter predicate is a finite disjunction on two colours. Fix $h\ge1$ and a tuple $d_1,\ldots,d_h\in\{2,\ldots,10\}$. Seek consecutive gap letters of the form
$$
 E_0\, A^+\, E_1\, A^+\, E_2\, A^+\,\cdots\, E_{h+1}\, A^+\, E_{h+2}.
$$
Each $A^+$ means a nonempty run of one common letter $A$, with independent lengths. Impose
$$
 A\equiv5\pmod{25},\qquad E_i\equiv1\pmod5,\qquad
 E_{i+1}-E_i\equiv d_i A\pmod{125}\quad(1\le i\le h).
$$
The outer letters protect the measured gaps on both sides. Since $A$ has additive order 25, each measured difference has at most one permitted decoding.

### Why these are first-order questions

Ask whether such a segment occurs beyond every position. Enumerate the finitely many assignments of the letters. Existentially mark the two endpoints of every $E_i$ in increasing order with strict space between consecutive pairs. Require each marked pair to be successive, and every successive pair in each connecting closed interval to have difference $A$. Strict space allows that connecting interval to consist of just two points.

To forbid an incorrect adjacent pair, quantify universally over pairs and demand an intermediate point if an incorrect pair occurs in the relevant interval. Thus one may use a universal starting cut, existential markers, universal pairs and existential intermediate witnesses. Finite choices can be combined in this same prefix class over a nonempty domain.

### A number obtainable from truth

Let $M_h$ be the largest mean $(d_1+\cdots+d_h)/h$ among tuples passing this infinite-occurrence test. Use zero if none passes. Finitely many queries to the theory compute it.

We will program a real $S$ of degree $0''$ into the angle and prove, for every $h\ge1$,
$$
                  |M_h-S|\le 2/h .
$$
All the averaging is external finite arithmetic. No formula has to compute an average, measure a length or compare the sizes of two runs.

---

## 3. Why a fixed interval cannot imitate the test

Consider any irrational rotation on the unit circle and a fixed open interval of small length $\ell$. On a finite observed segment suppose no tested point is an endpoint. Its successive return times have gaps in
$$
                            \{s,t,s+t\},\qquad \gcd(s,t)=1.
$$
Here and below endpoints can be moved slightly without changing a finite list of strict decisions.

### A proof of the return rule

Use the lattice $(n,n\theta-l)$ for integers $n,l$. Start with basis vectors $(1,\theta),(1,\theta-1)$ and write the current basis as $(s,U),(t,-V)$ with $U,V>0$. Subtract the smaller magnitude from the larger by adding the corresponding vectors and updating the time at the same time. This preserves $sV+tU=1$ and coprimality. Euclidean subtraction reaches $U,V<\ell$ with $U+V\ge\ell$.

A vector returning to the interval has displacement of magnitude below $\ell$. Opposite nonzero signs of its basis coefficients are impossible. A positive multiple of a simple step cannot be the first return if that simple step fits, and cannot fit if the simple step fails. A combination with both coefficients positive takes at least $s+t$ steps. Where both simple steps fail, their sum fits, after excluding endpoint coincidences. This last assertion follows directly by putting the starting point in $(0,\ell)$.

### The obstruction modulo 125

In a successful test, the three residues $A,E_i,E_{i+1}$ are distinct for each measured pair. Two are 1 modulo five and one is zero. Hence the sum step cannot have residue $A$. The two letters of residue 1 modulo five must differ by $A$ or $-A$ modulo 125. This contradicts the permitted values $2\le d_i\le10$ since $A$ has order 25.

> No segment satisfying section 2 can be reproduced by returns to one fixed interval. This exclusion applies to the whole segment, however long. The angle in the construction will still allow every fixed length of sufficiently late observations to be reproduced in this way.

The distinction between the two lengths is essential. The number of measured changes $h$ is fixed inside each sentence. The total number of hits in the segment is unbounded.

---

## 4. Choosing what the angle will remember

Fix a standard enumeration of computably enumerable sets $V_i$. Let $B=\{i:V_i\text{ is infinite}\}$, the usual $\Pi^0_2$-complete set $\mathrm{INF}$. Put
$$
                 S=6+\sum_{i\in B}2\cdot3^{-i-1}.
$$
Approximating $S$ computes $B$ by the gaps between the two ternary choices at every stage. Conversely $B$ computes $S$. We need a computable rational sequence $s_j\in[6,7]$ with $\limsup s_j=S$.

Dovetail over finite binary words of length $n\ge1$. Emit the corresponding truncated sum once for a word when each of its 1 positions has enumerated at least $n$ different members. Use the same weights as in $S$. True prefixes all eventually appear. Each index outside $B$ is used positively only finitely often. Applying this to any fixed initial segment gives the upper limit claimed.

### The continued fraction

Start at $[0;3]$. At stage $j$ insert an ordinary finite block from a computable list repeating every positive digit string infinitely often. Pad with ones beforehand until its digits are at most $q^{1/100}$ for the current denominator $q$. Avoid the next algebraic circle point in an effective enumeration by taking one of two disjoint closed child cylinders, for instance digits 1 and 3. One can certify disjointness from a point by approximation for at least one choice. The limit has transcendental circle point and no ties, since a tie would give $\cos(2\pi n\theta)=1-1/(2n)$.

Steer the current pair $(q,r)$ of denominator and predecessor to $(5,1)$ modulo 25. Digit 25 swaps, and the swap with digit 1 generates elementary additions. These act transitively on primitive pairs by Euclidean reduction, as detailed in section 11. After padding and steering, take the designated next digit to be $\lfloor\sqrt{2s_j q}/\pi\rfloor$. This is computable since the argument is never integral. Then continue.

Every ordinary successor satisfies $Q\le 27q^{1.01}$, and every successor satisfies $Q\le30q^{3/2}$. Along the designated steps,
$$
 Q=\big(\sqrt{2s_j}/\pi+o(1)\big)q^{3/2}.
$$
The continued fraction is computable. Ties are excluded, so each hit test terminates. Convergent denominators give infinitely many hits.

---

## 5. Locating a possible occurrence

Fix $h$ and suppose a successful segment starts at arbitrarily large times $N$. Put $T=\sqrt N$. Let $Q$ be the first convergent denominator at least $1000T$, and $q,r$ the two preceding ones. Write $p/q$ for the convergent at $q$ and $e=|q\theta-p|$. We have
$$
 q<1000T,\quad Q\le30q^{3/2}=o(N),\quad 1/(Q+q)<e<1/Q .
$$

### Bounding a segment by its number of runs

Every block of $Q$ times near $N$ contains a hit. Indeed the convergent at $Q$ supplies a translated grid with error at most $1/Q$. Each block of $5Q$ times contains a hit in each residue modulo five. Within one class, approximate the $Q$ phases of step $5\theta$ by the rational grid of step $5p_Q/Q$, where $p_Q$ is the numerator. The mesh is at most $5/Q$ and the error at most $5/Q$ using a common initial translation. The radius exceeds $1/(10T)$ on $[N,2N]$.

A run of $A$ keeps the hit colour fixed modulo five. It must end within $5Q$ times. Since $h$ is fixed, the whole segment has span $O_h(Q)$ and lies in $[N,2N]$ for large $N$. The individual gaps are at most $Q$. These bounds follow successively, so there is no assumption on the span in using the grid.

### Excluding smaller jumps

For $D\ge1$ and $1\le u\le D$, best approximation and the successor bound give
$$
 \|u\theta\|\ge 1/(31 D^{3/2}).
$$
Take the last convergent denominator at most $D$ and use the reciprocal of the sum of it and its successor. If $Q\le T^{11/10}$, the above span $D=O_h(Q)$ gives $31D^{5/2}<T^3$ eventually. But the variation of $R$ is at most $D/T^3$. Thus on each side of zero no rejected phase lies closer to zero than an accepted one. Choose separate fixed endpoints reproducing every decision, including misses. Section 3 rules this out.

Consequently $Q>T^{11/10}$, hence this must be a designated step by the bound on ordinary successors. In particular $q\equiv5$ and $r\equiv1$ modulo 25.

---

## 6. Which integer times lie behind the colours?

Put $\sigma=\operatorname{sign}(q\theta-p)$. For every time $t$ the exact hit test is
$$
 t\equiv kr\pmod q,\qquad
 F(t)<k<G(t),\qquad F(t)=et-qR(t),\quad G(t)=et+qR(t)
$$
for an integer $k$. Indeed $q(t\theta-l)=\sigma(et-k)$ with $k=\sigma(ql-tp)$ and $pr\equiv-\sigma\bmod q$. At a hit $l$ and $k$ are unique. Call each such labelled progression a column. Its colour modulo five is $k\bmod5$ at a designated step.

Over the segment and an extra $O_h(Q)$ times at either end the two boundaries are increasing for large $N$. In fact $|R'(t)|=1/(2\pi t\sqrt{4t-1})$ and $q|R'|/e=O(qQ/T^3)=o(1)$. Their speeds are at most $2e$. Over $O_h(q)$ times both vary by $o(1)$.

### Reducing all imitations to consecutive columns

Pass to a subsequence on which $2qR(N)\to w$ and $s_j\to s$ for the associated designated stages. The width is $w+o(1)$ uniformly, since $Q=o(N)$ and $q=O(T)$.

If $w>2$, throughout any block of $q$ times in this neighbourhood the common open strip contains two consecutive integers. Each has a slot there, and the two colours modulo five differ. Every run and every gap then has length $O(q)$ in time. The span $O_h(q)$ permits the fixed-interval argument of section 5, a contradiction.

So $w\le2$. Consecutive hits have labels differing in absolute value by at most $eQ+w+o(1)<4$. A gap of type $A$ keeps the label, and one of type $E$ increases it by exactly one. Since both boundaries increase, the accepted slots for one label form a contiguous set in this neighbourhood. Thus each $A$ gap is exactly $q$ in time.

> The gap residues alone now force the geometry needed below. Each measured bridge $E_i$ goes from column $k$ to $k+1$ and has a gap of length $q$ on either side. The two outer bridges in section 2 ensure these flanking gaps.

---

## 7. Measuring the changing gaps

Write $b$ for a measured bridge in actual time, from $t$ in column $k$ to $t'=t+b$ in column $k+1$. The neighbours at $t-q$ and $t'+q$ are hits. The slots $t+q$ in column $k$ and $t'-q$ in column $k+1$ must fail. If $b>q$ these slots lie inside the bridge. If $b<q$ they lie inside the flanking gaps. Equality is impossible modulo five.

Thus $F(t)<k\le F(t+q)$ and $G(t'-q)\le k+1<G(t')$. In particular $et=k+qR(t)+o(1)$ and $et'=k+1-qR(t')+o(1)$. Hence $eb=1-w+o(1)$ and $0\le w\le1$.

### Real endpoints and integer rounding

Use the local inverses on the increasing part of the boundaries. For the bridge out of column $k$,
$$
 b_k=G^{-1}(k+1)-F^{-1}(k)+\rho_k,\qquad 0\le\rho_k\le 2q.
$$
The errors are the two displacements of the rounded slots. For the next bridge subtract the two expressions. By the mean value theorem there are $a_1,a_2$ equal to $|R'|$ at intermediate times such that
$$
 \frac{b_{k+1}-b_k}{q}
 =
 \frac{a_1+a_2}{(e-qa_1)(e+qa_2)}
 +\frac{\rho_{k+1}-\rho_k}{q}.
$$
Indeed the two inverse increments are $1/(e-qa_1)$ and $1/(e+qa_2)$. Uniformly for this fixed number of bridges $a_i\sim 1/(4\pi T^3)$, $e\sim1/Q$, $w=\lim q/(\pi T)$. Consequently the first term tends to
$$
 \lim\frac{Q^2}{2\pi T^3}
 =\lim s_j\left(\frac{q}{\pi T}\right)^3=s w^3 .
$$
Each $b_k\equiv r\bmod q$, so the left side is an integer. It is between $-3$ and $10$ for large $N$. The decoding equation reads this integer modulo 25 because $A=q\bmod125$ has order 25. Thus any allowed $d_i$ is the actual integer. Across $h$ comparisons the rounding errors telescope, leaving an error of at most $2/h$ in the mean.

In particular, writing $k_*$ for the first measured column, the complete rounding contribution is
$$
 \frac1h\sum_{j=0}^{h-1}
 \frac{\rho_{k_*+j+1}-\rho_{k_*+j}}q
 =\frac{\rho_{k_*+h}-\rho_{k_*}}{hq}.
$$
Only the two outside errors remain. They both belong to the same interval $[0,2q]$.

---

## 8. Reading the upper limit

For every recurrent tuple, sections 5–7 yield a subsequence and $0\le w\le1$ with its mean within $2/h$ of $s w^3$. Since $s\le S$, this gives $M_h\le S+2/h$.

### Producing the measured segments

Conversely take designated steps along which $s_j\to S$. Fix $w<1$ so close to one that $S w^3>5$. Let
$$
 N=(q/(\pi w))^2,\qquad k_0=\lfloor eN\rfloor .
$$
Near $N$ the width tends to $w$, both boundaries have speed $(1+o(1))e$, and $Q=o(N)$. For the $h+4$ columns starting at $k_0$, the intervals of admissible times are ordered and disjoint. To see this, on $[N-(h+8)Q,N+(h+8)Q]$ the scaled coordinate $et$ differs from $eN$ by up to $(1+o(1))(h+8)$ on either side. Each label has its whole interval there between $G^{-1}(k)$ and $F^{-1}(k)$, of length $(w+o(1))Q$. Consecutive intervals are separated by $(1-w+o(1))Q$ and no intermediate column is possible.

Since $Q/q\to\infty$, every interval supplies many consecutive slots spaced by $q$. The bridges have difference 1 modulo five from the previous hit to the next. The $h$ interior comparisons have integer values within $2+o(1)$ of $S w^3$, hence lie in the decoding set. There are finitely many possible tuples for fixed $h$. Some tuple repeats infinitely often, so $M_h\ge S w^3-2/h$. Taking $w$ up to one proves the desired bound.

### Exact degree

The first-order theory therefore computes $S$, hence $0''$. For the reverse reduction use the effective translation of a first-order sentence over a finite coloured word of order type $\omega$ to a deterministic Muller automaton. On a computable word, each state recurs infinitely often according to a $\Pi^0_2$ test. Their answers determine acceptance. This gives
$$
                       \operatorname{Th}(W_{125})\equiv_T0'' .
$$
The proof uses no ability to identify a convergent inside the language. All labels, endpoints and real limits in the soundness argument are external.

---

## 9. The algorithm for finite factors

For clarity sections 9–11 include the fixed-interval test from the earlier draft *Returns to a shrinking interval* and make the cutoff effective. The algorithm is uniform over moduli $m\ge2$.

### A finite system of linear inequalities

Let $\mathcal S_m$ consist of the following finite colour lists. Allow any first colour. Choose residues $a,b$ with $\gcd(a,b,m)=1$, and $0<u,v<1$, $u+v>1$, $0<x<1$. In each step use the indicated open domain, update $x$, and add the indicated residue to the colour.
$$
\begin{array}{c|c|c}
\text{domain}&\text{new coordinate}&\text{gap modulo }m\\ \hline
0<x<1-u & x+u & a\\
1-u<x<v & x+u-v & a+b\\
v<x<1 & x-v & b
\end{array}
$$
This is the rule of section 3 after scaling the interval to unit length, with $a,b$ the simple times modulo $m$ and $u,v$ their displacement magnitudes divided by the length. Perturbing interval endpoints makes the finite path strict. Each updated coordinate is $x+i u-j v$ for known integers, so finite enumeration and strict rational linear feasibility decide membership.

### An effective bound on every transient

For a length $L\ge2$ let $K=10^4(L+1)$. We claim that every length-$L$ factor starting at a hit
$$
                              N\ge K^{200}
$$
belongs to $\mathcal S_m$. The bound is deliberately large. It suffices for computability and does not depend on $m$.

Put $T=\sqrt N$, take $Q$ first at least $KT$, and let $q$ precede it. Then $L\le T^{0.01}$, $q<KT\le T^{1.01}$ and $Q\le30q^{3/2}\le T^{1.54}$. The first $L$ hits have span at most $LQ$ by the translated grid estimate, since $N+LQ<2N$ and $R(2N)>1/(10T)$. If $Q\le T^{1.1}$ the span is at most $T^{1.11}$. The separation estimate in section 5 gives fixed endpoints, as $31(T^{1.11})^{5/2}<T^3$. The rest of the proof treats larger $Q$.

---

## 10. The cutoff across a long gap

Suppose $Q>T^{1.1}$. On $[N-2Lq,N+LQ+2Lq]\subset[N/2,2N]$ we have $|R'|\le T^{-3}$, $e>1/(2Q)$, $q|R'|<e$, and
$$
          2qR(t)>q/(5T)> 4Lqe,\qquad 4Lqe<1.
$$
These follow directly from the powers on page 9 and $T\ge K^{100}$. Thus $F,G$ are increasing with speeds at most $2e$. If every gap is at most $2Lq$, the span is at most $2L^2 q\le T^{1.05}$ and the fixed-interval argument again applies.

### Only two columns can flank a longer gap

Let $t<t'$ be consecutive hits in the list with $t'-t>2Lq$. At any hit either the preceding $L$ slots in its column or the following $L$ are hits. At least one boundary is more than $2Lqe$ from its label, giving the safe direction by monotonicity. Thus $t$ has the preceding slots and $t'$ the following ones. All list entries on the left lie in $[t-Lq,t]$ and those on the right in $[t',t'+Lq]$.

For each label on the left its slot in $(t,t+q]$ fails, putting it in $(F(t-Lq),F(t+q)]$. This interval has length at most $2(L+1)qe<1$. Call the unique label $k$. On the right the preceding slot fails, giving the unique label $k'$ in $[G(t'-q),G(t'+Lq))$. Since $F(t+q)\ge k$, $k'>k$.

If $k'\ge k+2$, inspect slots of $k+1$ inside the gap. At the first $F<k+1$, and at the last $G>k+1$ by the speed bound. At the first slot with $G>k+1$ we still have $F<k+1$. Indeed if there was a preceding slot, its $G$ was at most $k+1$, and the width exceeds $2qe$. This gives a forbidden hit in the gap.

So $k'=k+1$. All gaps are $q$ except $D=t'-t\equiv r\bmod q$, coprime to $q$. These fit the rule in section 9 with $a=q,b=D$ modulo $m$. Take $u$ very small, $v=1-u/2$, and $x=1-u/4-iu$ if $i$ gaps precede $D$. After the step $b$ the coordinate is $u/4$. This proves the cutoff.

---

## 11. Every allowed factor returns

Every finite positive digit string occurs infinitely in our angle. The subtractive itinerary of section 3 therefore contains each finite binary update string infinitely. Its run lengths are the continued-fraction digits after an initial adjustment. To force a given parity of a later run, prescribe two copies of a digit block with starting indices an odd distance apart.

### Choosing residues and displacements

The two updates on simple times act transitively on primitive pairs modulo $m$. A primitive pair has a coprime positive lift. Fix a positive lift of its first coordinate and choose the second avoiding the extra prime divisors of the first by the Chinese remainder theorem. Euclidean subtraction reduces the lift to $(1,1)$, and inverses of the updates are positive powers modulo $m$.

Take a strict witness in section 9 with $u/v$ irrational, possible by openness. A finite string of future subtractions confines $U/V$ as close as desired to $u/v$, by the shrinking continued-fraction cylinders. From an unknown initial pair one can force a stage with the desired pair and this future string. Process each of the finitely many possible initial states in turn, steering its current image and appending the string. Every occurrence of that combined block gives a suitable stage.

### Choosing time and phase simultaneously

At such stages let $\ell=U/u\to0$, so $V/\ell$ is close to $v$ and $s,t=O(1/\ell)$ by the determinant identity. Take real $N$ with $2R(N)=\ell$. We want the required time residue and signed phase near $\ell(x-1/2)$.

Use a translate of $m$ times the lattice in section 3 to fix the time residue. Round the two basis coefficients of the target $(N,\ell(x-1/2))$ in this coset. Errors in time and phase are $O_m(1/\ell)$ and $O_m(\ell)$. After division by $\ell$ the phase error is in a fixed compact interval. Finitely many integer combinations of $mu,-mv$ approximate every required correction to any fixed tolerance by irrationality and compactness. This holds for nearby ratios. Applying those combinations costs another $O(1/\ell)$ in time.

For sufficiently small fixed $\epsilon>0$ the two concentric intervals of lengths $\ell(1\pm\epsilon)$ give the same finite return path, by strictness and the basis proof of section 3. Throughout its duration $O(1/\ell)$ the moving interval stays between them since $N\asymp\ell^{-2}$. This proves recurrence. To decide occurrence, accept members of $\mathcal S_m$ and otherwise check starts before the cutoff, reading through the required last hit. Length one follows by the same forcing argument.

---

## 12. Checks on finite examples

The supplied Python program uses finite continued-fraction prefixes with a final jump and a golden-ratio tail. These are separate computable examples for checking the local mechanism. None purports to realize the infinite encoding in section 4.

### One segment checked at every time

With $(q,r)=(1505,691)$ and designated digit 46, the first and last times tested were 249584 and 727805. The program found 233 hits. It compared all 478222 decisions from an independent rounded rotation scan against the slots obtained by bisection. The lists agreed exactly. In the scan a scaled integer approximation to the initial vector has error at most one. At each step rotation preserves the previous error and rounding and approximating the rotation add at most four units in all. The program checks the margin at every time.

The six bridge residues modulo 125 were
$$
                 106,\quad121,\quad11,\quad26,\quad36,\quad41.
$$
Since $A=5$ modulo 125, the three interior changes decode to $3,3,2$. This illustrates the formula on a finite segment. The limiting upper value involves infinitely many segments.

### Testing the cancellation of rounding errors

For $q=825143758492350007849525255$ the program chose the next digit using each indicated level and placed the segment near width $1-0.01/h$. The entries are the decoded means. The Python check uses interval arithmetic for slots and the original angle at their endpoints, without an exhaustive scan at this scale.
$$
 \begin{array}{c|rrr}
 \text{level}& h=8&h=32&h=128\\ \hline
 6 & 6 & 6 & 6\\
 6.375 & 6.375 & 6.375 & 6.375\\
 6.875 & 6.750 & 6.875 & 6.875\\
 7 & 7 & 7 & 7
 \end{array}
$$
The geometry predicts approach to the level as width tends to one, with a rounding contribution bounded by $2/h$. The difference at eight comparisons is consistent with that prediction. The mean is formed from residues alone before being compared with the actual integer changes.

> These checks test finite arithmetic, including the treatment of end slots. They cannot certify the proof about arbitrarily late occurrences or the degree of the infinite word.

---

## 13. Where this leaves the classification

**The proposed implication fails at an effective power bound.** The example satisfies the explicit growth estimate $30q^{3/2}$ and has every finite continued-fraction block recurring. Even complete knowledge of the answers to “ever?” and “infinitely often?” for ordinary finite factors, with a computable cutoff for the transient ones, does not ensure a decidable first-order theory in this family.

The mechanism is a comparison over a variable number of positions. In section 2 the runs may be arbitrarily long. For a fixed number of bridges the expressions form regular languages over gap residues. Recurrence of these expressions already computes $0''$ in the constructed word. Replacing a regular-language question by a search through its individual finite strings would miss the unbounded quantifier over lengths.

### Why the exponent appears

The quantity controlling the measured integer change is asymptotic to $Q^2/(2\pi T^3)$, where $T=\sqrt N$ and $N$ is the starting time. Near width one, $T$ is comparable with $q$. Designated successors of order $q^{3/2}$ give a nonzero finite limit. This explains the choice of exponent in the construction. It does not establish a threshold for decidability. The argument leaves smaller growth regimes unresolved.

### What should be challenged first

1. Check that the residue conditions really force consecutive columns and actual gap $q$ in section 6, including when several columns overlap.
2. Check both exterior slots around every measured bridge in section 7. A missed intermediate hit would invalidate the inverse-endpoint expression.
3. Check that the subsequence used for the lower bound is available for every fixed $h$ and every fixed width sufficiently close to one. The order of these choices is essential.
4. Check the effective cutoff and the simultaneous time and phase adjustment in sections 9–11. The number of jumps in the theory and the effective factor test are separate parts of the proposed result.

**Relation to the original problem.** The earlier [thin-range note, §§4–6](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/c342886bfd0683095bbe7520905195574f160194/research/two-power-degree/Thin.md) distinguishes time and value residues. No transfer to an algebraic circle point is proved here. The standard logical input in section 8 is the deterministic automaton characterization of infinite-word logic, discussed in [Diekert and Gastin](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DG-WT08.pdf). No prior-art search or Lean replay is claimed.
