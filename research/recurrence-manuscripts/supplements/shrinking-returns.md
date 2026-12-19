# Returns to a shrinking interval | Recurring residue words

17 December 2026 · Willy Nilsson’s recurrence project · Research draft

## 1. Returns to a shrinking interval

*Willy Nilsson’s recurrence project · Research draft by Codex. The block question and the proposal to test an invariant of continued fractions came from Claude Fable. This note gives written arguments and reproducible finite checks. Novelty and the proofs await independent review.*

Fix an irrational turn $0<\theta<1/2$. Negating a turn modulo one has no effect. List, in time order, the positive integers $n$ satisfying
$$
 \|n\theta\|<R(n),\qquad R(n)=\frac1\pi\arcsin\frac1{2\sqrt n}.
$$
Write $W_m$ for the word of these times modulo $m\ge2$ and $\mathcal L_m$ for its finite contiguous factors occurring infinitely often. There are infinitely many hits by continued fractions. A gap letter means the difference of two successive colours modulo $m$.

### Three claims for review

**A. Every angle.** Two consecutive convergents and the current approximation error give an exact decomposition into blocks. Each block scans at most three candidate times. No bounded digit window alone is assumed to determine the comparisons.

**B. Almost every angle.** There is an explicit uniform decision procedure for $\mathcal L_m$. It tests paths of a three-interval return map by strict linear inequalities. In fact equality with that language holds whenever every finite continued-fraction digit string occurs infinitely often and $q_{j+1}=o(q_j^2)$. The upper inclusion uses only the growth condition.

**C. A computable exception.** One can construct a computable angle with every admissible finite continued-fraction block decorated by denominator residues recurring, for every modulus. Yet $\mathcal L_5$ is $\Pi^0_2$-complete under Turing reductions and the first-order theory of $W_5$ has degree $0''$. The circle point can be chosen transcendental.

> This separates the information in recurrent digit blocks from that in recurrent hit blocks. It also distinguishes a finite-factor test from a decision procedure for all sentences. The example in C is outside the algebraic circle points required by the integer recurrence problem.

Sections 2–4 give the exact rule and the lower inclusion in B. Sections 5–7 prove the upper inclusion. Sections 8–11 give the construction. Sections 12–15 discuss the scope, derive two necessary arithmetic tests for exceptional patterns and report the checks.

---

## 2. An exact rule with three candidates

Let $p_j/q_j$ be the convergents to $\theta$, starting at $0/1$, and use $p_{-1}=1,q_{-1}=0$. Put $e_j=|q_j\theta-p_j|$, $e_{-1}=1$. At time $n$ take the first $j$ with $e_j\le R(n)$. This partitions time into successive intervals, some possibly empty. Their right cutoffs are the integer parts of $1/(4\sin^2(\pi e_j))$ for $j\ge0$. Write
$$
 (q,r,p,e,\sigma)=(q_j,q_{j-1},p_j,e_j,(-1)^j).
$$
We have $q e_{j-1}+r e=1$, $qR(n)<1$, $q e<1$. For any convergent, even one chosen by a different rule, the exact test is
$$
 n\equiv kr\pmod q,\qquad
 F(n)<k<G(n),\qquad F(t)=et-qR(t),\quad G(t)=et+qR(t).
$$
Indeed $q(n\theta-l)=\sigma(en-k)$ for $k=\sigma(ql-np)$, and $pr\equiv-\sigma\bmod q$. Conversely the congruence gives an integer $l$. The nearest integer is unique at a hit.

### Enumerating one block

Intersect the current time interval with $[bq,(b+1)q)$ for each relevant integer $b$. If the integer endpoints of a nonempty piece are $L,U$, a candidate must satisfy
$$
 eL-1<k<eU+1,\qquad n=bq+(kr\bmod q).
$$
The open interval has length less than three. For each of its at most three integers, discard times outside the piece and apply the exact test. Emit the survivors in increasing order with their residues. Concatenation gives the entire word.

The scale data can also be expressed by the complete quotient $\xi=[a_{j+1};a_{j+2},\ldots]$, since $e=1/(q\xi+r)$. The block index and the exact scale still matter. Given a computable angle with no endpoint ties, strict comparisons at hits and misses terminate. For effective enumeration one may also pick any convergent with $qR(n)<1$ by strict tests and use the rule wherever this inequality holds. This avoids having to decide a shell tie.

> The same integer $k$ picks a progression of times spaced by $q$. A temporary interruption on just one such progression will carry the information in C.

---

## 3. A decidable language of fixed intervals

Define $\mathcal S_m$ as follows. Allow any starting colour. Choose residues $a,b$ with $\gcd(a,b,m)=1$ and real numbers $0<u,v<1$, $u+v>1$, $0<x<1$. Repeat these rules, updating $x$ and adding the indicated gap to the current colour.
$$
\begin{array}{c|c|c|c}
 &\text{domain}&\text{new coordinate}&\text{gap modulo }m\\ \hline
 A & 0<x<1-u & x+u & a\\
 C & 1-u<x<v & x+u-v & a+b\\
 B & v<x<1 & x-v & b
\end{array}
$$
Keep every finite path with strict inequalities. Enumerate the finitely many residues and paths for a proposed factor. Each coordinate is $x+i u-j v$ with known integers $i,j$, so rational linear feasibility decides membership.

### Why these are return rules

For an irrational rotation and an open interval of small length $d$, choose a lift. Start with forward times $s=t=1$ of signed displacements $+U=\theta$ and $-V=\theta-1$. Subtract the smaller magnitude from the larger and add the other time to the time being changed. Thus $sV+tU=1$, and the two time-displacement vectors remain a lattice basis. Stop as soon as both magnitudes are below $d$. Euclidean subtraction reaches this point and $U+V\ge d$. Set $u=U/d$, $v=V/d$, $a=s\bmod m$, $b=t\bmod m$.

Any return vector has integer coordinates in that basis. Opposite nonzero signs give displacement at least $U+V$ in magnitude. Two nonpositive coefficients cannot give positive time. A positive multiple of a single step can return only if the step does. If both coefficients are positive the time is at least $s+t$. Where both simple steps fail, their sum returns by the displayed rule. This proves first return, including the priority of a simple step whenever allowed.

For any finite observed list without boundary hits or misses, perturb the endpoints a little to exclude equalities, including $U+V=d$. Thus every such consecutive return factor belongs to $\mathcal S_m$. The residue pair is primitive since each time update preserves the gcd.

---

## 4. Forcing every allowed finite path

Assume every finite positive digit string occurs infinitely often in the continued fraction. The subtractive itinerary in section 3 contains every finite binary string infinitely often. Its alternating run lengths are $a_1-1,a_2,a_3,\ldots$. To force either parity of a later run, prescribe two copies of a digit block with starting indices an odd distance apart.

### Choosing residues and a slope

Modulo $m$, the two time updates are permutations of the primitive pairs and act transitively. Indeed a primitive pair has a coprime positive lift. Fix a positive lift of its first coordinate and choose the second by avoiding each extra prime divisor of the first by the Chinese remainder theorem. Euclidean subtraction reduces the lift to $(1,1)$, and inverse updates are positive powers modulo $m$.

For a prescribed strict path choose a nearby witness with $u/v$ irrational. A finite string of future subtractions confines $U/V$ to any desired neighbourhood of $u/v$, by the shrinking of ordinary continued-fraction cylinders. From any initial state steer the time residues to the desired pair, then append this string. To handle unknown starting residues, process all possible initial states in turn, steering their current images. Every occurrence of this combined finite string gives a suitable stage somewhere inside it. Thus such stages occur arbitrarily late.

### Choosing the actual first time

At such a stage put $d=U/u$. Then $V/d$ is close to $v$ and $s,t=O(1/d)$ by the determinant identity. Take real $N$ with $2R(N)=d$, so $N\asymp d^{-2}$. We want a time in the prescribed residue class with signed phase near $d(x-1/2)$.

In the lattice of pairs $(n,n\theta-l)$ choose the desired time class by translating $m$ times the whole lattice. Round the two basis coefficients of the desired point in this coset. The errors in time and phase are $O_m(1/d)$ and $O_m(d)$. After division by $d$ the phase error lies in a fixed compact interval. Finitely many integer combinations of $mu,-mv$ approximate every required correction there to any fixed tolerance, by irrationality and compactness. This persists for nearby ratios. Apply the corresponding lattice shifts.

The resulting time is $N+O(1/d)$. During the fixed path the radius changes by $o(d)$. Strict margins preserve the path, as detailed next.

---

## 5. Why the moving radius matters

To finish section 4, surround the interval of length $d$ by concentric intervals of lengths $d(1\pm\epsilon)$. Choose $\epsilon$ small enough for both to use the same basis inequalities and the same finite return path, by strictness and continuity. In each, the first-return proof applies starting with this basis directly. The resulting times agree. Their total span is $O(1/d)$, so the moving interval stays between the two throughout. This rules out extra hits as well as missing ones. It proves $\mathcal S_m\subseteq\mathcal L_m$ under digit recurrence alone.

### The upper inclusion

Fix a length $L\ge2$ in hits. Suppose a factor outside $\mathcal S_m$ starts at arbitrarily large hits $N$. Put $T=\sqrt N$ and choose $Q$ the first convergent denominator at least $K T$, where $K=100(L+1)$. Write $q$ for its predecessor, $e=\|q\theta\|$. In particular
$$
 q<KT,\qquad 1/(Q+q)<e<1/Q .
$$
Each block of $Q$ consecutive integers contains a phase within $3/(2Q)$ of zero. Compare with a translated grid of mesh $1/Q$ using the convergent at $Q$. For $N$ large,
$$
 R(N+LQ)\ \ge\ \frac{1}{2\pi\sqrt{N+LQ}}\ >\ \frac{3}{2Q},
$$
using $Q\ge KT$. Hence the first $L$ hits have span at most $LQ$.

### When a single grid suffices

If $Q/T$ stays bounded on a subsequence, use only the first $Q$ consecutive times from $N$. The grid has enough points strictly inside the window even after an error $1/Q$. Indeed $R(N+Q)\ge1/(3\pi T)$ eventually and $2Q R(N+Q)-4>L$. Distinct phases in this block are separated by at least $e>1/(2Q)$ by best approximation. Variation of the radius is $O(Q/T^3)=o(1/Q)$.

A fixed interval reproduces the decisions. On each side of zero there is no rejected point closer to zero than an accepted one, since this would require a pair closer than the variation. Put each endpoint strictly between the two classes. Section 3 gives a contradiction. So we may take $Q/T\to\infty$.

---

## 6. Following one progression at a time

Use the convergent $q$ from section 5 in the functions $F,G$ of section 2. Call times with $n\equiv kr\bmod q$ in the strip $F(n)<k<G(n)$ the hits in column $k$. The term is just a name for one progression with this test. We have $qe\to0$. First suppose
$$
 e>q|R'(t)|\quad\text{for all }t\ge N-2Lq.
 \tag{1}
$$
This holds if $q_{j+1}=o(q_j^2)$ as $j\to\infty$, since $Q=o(q^2)$, $q<KT$ and $|R'(t)|=O(T^{-3})$ there. It also holds for some much larger jumps.

Both boundaries increase, with derivatives at most $2e$. Over any $O_L(q)$ steps they vary by $o(1)$. Over the entire range of interest, up to $N+LQ+2Lq$, the width is much larger than $Lqe$. In fact $Q R(N+LQ+2Lq)\to\infty$, since $Q/T\to\infty$ and $Q\to\infty$.

### The short-span case

If each gap between our $L$ hits is at most $2Lq$, their whole span is at most $2L^2 q$. Consider every integer time between them, including misses. In signed phase coordinates, reflected by $\sigma$ as in section 2, the representative near zero is $(et-k)/q$ for an appropriate integer $k$ at that time.

A rejected point closer to zero than an accepted point on the same side would have an absolute phase difference at most the variation of $R$. For different $k$ this is impossible, since in units of $1/q$ their difference is at least $1-2L^2 q e$ while $q$ times the variation tends to zero. For equal $k$ the phase difference is $e|\Delta t|/q$, strictly greater than the radius change by (1).

Consequently two independent fixed endpoints reproduce the entire word on this span. If one class on a side is empty, place that endpoint just outside the accepted points or inside the rejected points, keeping zero inside. These choices can be kept close to the observed radii. Reflection only changes orientation. Section 3 applies again.

For the derivative estimates one may use
$$
 R'(t)=-\frac{1}{2\pi t\sqrt{4t-1}}\quad(t\ge1).
$$
In particular $|R'|$ decreases strictly. The guard (1) compares the speed of the moving endpoint with the signed drift inside a single column. It will fail near the special minimum in section 8.

---

## 7. Crossing a long gap

Continue with (1). Suppose successive hits $h,h'$ among the $L$ hits satisfy $h'-h>2Lq$. At each hit in column $k$, either the next $L$ steps of size $q$ in that column are hits or the preceding $L$ are. Indeed at least one boundary is more than $2Lqe$ away. The increasing boundaries and their derivative bounds then give the safe direction.

The hit $h$ must have those preceding hits and $h'$ those following hits. Hence all observations in the list on the left lie in $[h-Lq,h]$ and those on the right in $[h',h'+Lq]$. They need not initially be assumed to have the same column on each side.

### The two columns are consecutive

For any represented column on the left, its next slot in $(h,h+q]$ fails. As $G$ increases, its label lies in $(F(h-Lq),F(h+q)]$. This interval has length $o(1)$, so there is only one label $k$. For the right side, the preceding slot in $[h'-q,h')$ fails, and all labels lie in $[G(h'-q),G(h'+Lq))$. Call the unique one $k'$. Since $F(h+q)\ge k$, we have $k'>k$.

Suppose $k'\ge k+2$. Look at the slots of column $k+1$ strictly inside the gap. At the first one $F<k+1$, since $F(h)<k$ and $2qe=o(1)$. At the last one $G>k+1$, since $G(h')>k'$. At the first slot with $G>k+1$, either it is the first slot or the preceding one has $G\le k+1$. In the latter case the width exceeds $2qe$, so again $F<k+1$. That slot is a hit, a contradiction.

### Realizing the gap list

Thus the list consists of steps $q$, one step $D=h'-h$, and steps $q$ again. As $D\equiv r\bmod q$, $\gcd(D,q)=1$. This is an allowed path $A^iBA^j$ with time residues $q,D$. Take $u$ very small, $v=1-u/2$, and start at $x=1-u/4-iu$. At $B$ the position is $1-u/4$ and afterwards $u/4$. This proves the upper inclusion under (1), and hence under the stated growth bound.

---

## 8. A signal that fixed intervals forbid

Consider gap residues modulo five of the form
$$
 P_h=1\,2\,3^h\,1,\qquad h\ge1,
$$
where $3^h$ denotes $h$ repetitions of the letter $3$. In section 3 the three distinct gaps must be $a,b,a+b$. Among $1,2,3$ only $3$ is the sum of the others modulo five. Interchange the two simple steps by reflection if necessary. The path must be $ABC^h A$.

This is impossible. The displacement of $AB$ is $u-v$. To start in the left interval $A$ and land in $C$ it must be positive. Each $C$ then moves farther right, so the next simple step cannot be $A$.

### How to create it with moving endpoints

Take a convergent with $q\equiv3$ and $r\equiv1\bmod5$, where $r$ is its preceding denominator. Near a certain time we will have column zero at all its slots $bq$ and column one at slots $bq+r$ except for one consecutive run of omissions. No other column will be present. The normal gaps are $r,q-r$, giving $1,2$ modulo five. Each omitted slot replaces a pair by the single gap $q$, giving a $3$. The full run of $h$ omissions is detected by $P_h$.

Write
$$
 c=\frac1{2\pi},\quad B=\frac1{48\pi},\quad
 x_0=(3c/2)^2,\quad \lambda=\frac1{3x_0},\quad H=\frac1{4x_0^2}.
$$
For $q^2e\to\lambda$ and $t=q^2 x$ with $x$ in a compact subinterval of $(0,\infty)$, the boundary limits are
$$
 f(x)=\lambda x-c/\sqrt x,\qquad
 g(x)=\lambda x+c/\sqrt x .
$$
The minimum of $g$ occurs at $x_0$ with $g(x_0)=1$, while $f(x_0)=-1/3$. Thus near that point column zero is inside, and the decision for column one is precisely whether $G(t)>1$. The next section controls the duration of its absence. For example, two omissions replace the alternating gaps by $1,2,3,3,1,2$ across four steps of size $q$.

---

## 9. Setting the length of one interruption

For a label $i\ge0$ put $w=(3i+3/2)/2$. Use $q$ so large that $w\le q^{1/10}$. Require
$$
 e=\frac{\lambda}{q^2}-\frac{D}{q^4},
 \qquad
 \left|\frac{D x_0-B x_0^{-3/2}}{H}-w^2\right|<\frac1{32}.
 \tag{2}
$$
This prescription leaves an open interval. Write $t=q^2x_0+q z$. From $R(t)=ct^{-1/2}+Bt^{-3/2}+O(t^{-5/2})$, $g'(x_0)=0$ and $g''(x_0)/2=H$, we obtain, uniformly for $|z|\le w+2$,
$$
 q^2(G(t)-1)=H z^2+B x_0^{-3/2}-D x_0
 +O\big((1+w)^3/q\big).
$$
Indeed the linear change in the correction $-Dx$ is $O((1+w)^3/q)$ and the Taylor remainder of $g$ after scaling has the same bound. The error goes to zero uniformly in the permitted labels.

### Counting the missing slots

For large $q$, $G<1$ on $|z|\le w-1/8$ and $G>1$ at $z=\pm(w+1/8)$. The slack follows from $w\ge3/4$ and (2). The function $G$ is strictly convex, since $R$ is strictly convex, so the set with $G\le1$ is one interval between these bounds. Its length in the $z$ coordinate lies between $3i+1.25$ and $3i+1.75$.

The slots $bq+r$ form a translate of the unit lattice in $z$. Therefore precisely $3i+1$ or $3i+2$ consecutive slots are lost. This count is independent of where the lattice falls within the interval, up to the two allowed answers. On a fixed small neighbourhood of $x_0$ in the $x$ coordinate, $-1<F<0$ and $0<G<2$ for all large $q$. There are arbitrarily many ordinary slots on both sides of the interruption.

> The two alternatives for one label are disjoint from both alternatives for every other label. It suffices to query the two possible patterns.

---

## 10. Excluding unintended signals

Suppose an angle has designated convergents satisfying (2) and the two required residues. Along all other convergents assume $q_{j+1}=o(q_j^2)$. We claim that for each fixed $h$, every sufficiently late occurrence of $P_h$ comes from one of the designated interruptions.

If there were arbitrarily late exceptions, take $L=h+4$ hits and $N,T,Q,q$ as in section 5. The fixed-interval exclusion lets us assume $Q/T\to\infty$ and that $q$ is designated, by sections 5–7. Pass to a limit $N/q^2\to x$ in $[1/K^2,\infty]$. We have $q^2 e\to\lambda$. For $x>x_0$, including infinity, (1) holds since $q^3|R'(N-2Lq)|\to c/(2x^{3/2})<\lambda$. This again gives a contradiction.

### Before the minimum

For $x<x_0$, column zero is present throughout a neighbourhood of $x$, since $f(x)<0<g(x)$. Thus the span of our list is $O_L(q)$. The limiting endpoints cannot both be integers. If $d=g(x)-f(x)$ were an integer, $d>0$ and
$$
 f(x)+g(x)=8\lambda c^2/d^2=32/(27d^2)
$$
could not be an integer. Only one column can therefore change status in the list. Both boundaries are strictly monotone there, by the derivative limits, so that column changes at most once.

This finite list is a fixed-interval list for a slightly different rotation if needed. In the coordinates $q(n\theta-l)=\sigma(en-k)$ choose two affine boundaries of the same tiny nonzero slope $\eta$. At the changing integer put the relevant boundary crossing between its two slots, choosing the sign of $\eta$ to match the change. Put the other boundary strictly between its neighbouring integers. Choose the slope so small that no other crossing occurs over the span. With no change take both boundaries between integers. These tests are exactly a fixed interval for the irrational turn $(p+\sigma\eta)/q$ with $\eta$ chosen irrational. The interval length is the boundary separation divided by $q$, and the congruence stays the same.

### At the minimum

For $x=x_0$ column zero again bounds the span. Only the two columns in section 9 occur. The flanking letters of $P_h$ force the entire interruption, proving the claim.

---

## 11. Constructing a computable angle

Enumerate the events $(i,s)$ at which program $i$ enumerates a new number at stage $s$, using a standard enumeration of computably enumerable sets with finite stages. A label occurs infinitely often exactly for $i$ in the $\Pi^0_2$-complete set $\mathrm{INF}$. Build the continued fraction by finite extensions.

### Arranging the ordinary digits

Start with $a_1\ge3$. At successive stages insert every finite positive digit string, with repetitions. Before each insertion pad with ones so each inserted digit is at most the square root of the current denominator. Also avoid the next algebraic circle point in an effective enumeration. Two disjoint closed child cylinders, for example digits 1 and 3, allow a certified choice by approximation. Thus the resulting point is transcendental. In particular no hit is on an endpoint, since equality would give $\cos(2\pi n\theta)=1-1/(2n)$.

For each event pad until $w\le q^{1/10}$ and steer $(q,r)$ to $(3,1)\bmod5$. The digit update $(q,r)\mapsto(aq+r,q)$ allows the swap by digit 5 and elementary additions by combining swaps with digit 1. This gives transitivity as in section 4. Padding and steering use bounded digits.

### Arranging the special jump

With this prefix, (2) prescribes an open interval for $\xi=(1/e-r)/q$. Its centre is $q/\lambda-r/q+O((1+w)^2/q)$ and its length is bounded above and below by positive constants times $1/q$, by differentiation. Choose a closed continued-fraction cylinder inside it. Here is why the later digits needed to do so can all be $O(q)$.

Take a rational in the middle half on a grid of denominator $\lceil Cq\rceil$ for a sufficiently large fixed $C$. Its fractional digits are bounded by that denominator by the Euclidean algorithm. Append one more digit $\lceil C'q\rceil$. Every continuation is within $1/(C'q)$ of the rational by the convergent formula. Take $C'$ large enough to keep the cylinder inside. One can search via strict comparisons for a cylinder inside the target with all its specified fractional digits at most $q^{3/2}$. The grid argument ensures success for large $q$. Equivalently, dovetail this search over increasing padded prefixes. Only the integer digit of $\xi$ creates the designated jump. Immediately after it the denominator is $\asymp q^2$, so even the search bound $q^{3/2}$ is sublinear in the new denominator. Thus all undesignated jumps satisfy the required little-oh bound. Continue with the next stage.

---

## 12. What the two languages compute

The nested construction gives a computable irrational with computable hit word. Every fixed marker $P_h$ is recognized by a finite disjunction of consecutive colour patterns. By sections 8–11,
$$
 i\in\mathrm{INF}
 \iff P_{3i+1}\text{ or }P_{3i+2}
 \text{ occurs infinitely often in the gaps of }W_5 .
$$
Each designated occurrence goes to later times with $q$. A fixed $q$ supplies only one interruption. The exclusion of unintended signals applies separately to each of the two fixed patterns. The displayed disjunction therefore gives a finite nonadaptive reduction to $\mathcal L_5$. The latter is itself $\Pi^0_2$ because $W_5$ is computable.

The first-order language has order and five unary colour predicates. Successor is first-order definable, so the disjunction is one sentence asking for occurrences beyond every position. Conversely infinite-word automata give an effective deterministic Muller automaton for each sentence. On a computable word recurrence of each state is $\Pi^0_2$, and the finite set of answers determines acceptance. This proves degree $0''$ for the theory.

### The decorated digit language

Use the decoration $(q_j,q_{j-1})\bmod m$ and the subsequent finite digit block. For a disjunctive continued fraction with each block repeated infinitely often, the recurring decorated blocks are exactly the consistent ones with primitive starting pair. Indeed digit $m$ swaps the residues, and with digit 1 generates elementary additions. These are permutations with transitive action on primitive pairs. Apply the finite steering construction of section 4, appending the requested digit string at the target. Repetition of the resulting combined digit string proves the claim. Keeping only some denominator residues is a finite projection, hence still decidable.

Thus even the full decorated digit language can be decidable while the recurrent hit language has degree $0''$. This contradicts a rule identifying these degrees for unrestricted computable turns. It does not construct an integer recurrence with such a turn.

### Almost every turn

Every finite digit block recurs almost surely. Conditional on any prefix, its remaining fractional tail has density proportional to $(q+r y)^{-2}$ on $(0,1)$, by the continued-fraction change of variables. Its distortion is at most four, giving a uniform positive chance of the block on disjoint trials, conditional on all earlier digits. Also $\|q\theta\|<q^{-3/2}$ occurs for only finitely many $q$ almost surely by summability. Hence eventually $q_{j+1}<q_j^{3/2}$. These facts prove B simultaneously for all moduli.

---

## 13. Which question has been answered?

### A finite-factor algorithm

For almost every angle the same decidable language $\mathcal S_m$ answers all questions of the form “does this finite contiguous pattern occur arbitrarily late?” It also answers whether any first-order property of a fixed-length window holds infinitely often, by enumerating the finitely many windows. Mere recurrence of all decorated continued-fraction blocks does not suffice in the absence of a scale restriction.

The hypotheses of B can hold for a computable angle. Insert every finite digit string infinitely often, padding with ones as in section 11 and avoiding endpoint ties. Omit the designated jumps. The resulting computable turn and the turn in C have identical decorated digit languages but different recurrent hit languages, one decidable and one of degree $0''$. This comparison does not determine the full sentence degree of the first turn.

### Two obstacles to the proposed classification

1. **Finite factors versus prefix information.** A state of a deterministic automaton may depend on the entire input since the beginning. Deciding recurrence for each fixed factor does not by itself implement the required tests for unbounded prefixes. For a general example, concatenate blocks $10^{2s+2}$ at stages $s=0,1,\ldots$. In a second word insert an extra block $10^{2i+1}$ when program $i$ first halts, using finite dovetailing stages. Both computable words have exactly the recurrent factors with at most one $1$ since gap lengths tend to infinity. In the second word existence of a gap of $2i+1$ zeros decides halting. In the first, for each quantifier rank $d$ truncate each zero run to length $2^d$ if longer. The finite-order comparison game and concatenation preserve rank $d$, giving an effectively ultimately periodic word. Thus even the sentence degrees can differ for general words.
2. **Almost sure versus computable.** With all time moduli, the first-order theory determines each individual hit time by asking for its residues at a specified position. Each fixed infinite list of times arises on a measure-zero set of angles, since the event of a hit at its $j$th time has measure tending to zero. There are only countably many decidable theories. Consequently the full theory with all time colours is almost surely **undecidable**. This argument makes no assertion for a single modulus or for computable angles.

### The original Gaussian point

For $e^{2\pi i\theta}=(3+4i)/5$ put $T_n=(3+4i)^n+(3-4i)^n$. The integer $(1-2n)5^n+nT_n$ is odd and positive exactly at our hits. For $n\ge1$ it equals $n$ modulo five since $T_1=6$ and $T_{n+2}=6T_{n+1}-25T_n$. The finite colour test is therefore pertinent. No growth or digit-recurrence hypothesis of B is proved here for this angle.

---

## 14. An arithmetic test for exceptional patterns

**Corollary for a fixed angle.** Suppose $q_{j+1}=O(q_j^2)$. If any factor outside $\mathcal S_m$ recurs infinitely often, there is a subsequence of convergents $q$ on which $\beta=q^2\|q\theta\|$ satisfies one of
$$
 \left|\beta-\frac{16\pi^2}{27}k^3\right|=O(q^{-2})
 \quad\text{or}\quad
 \left|\beta-\frac{\pi^2}{2}s d^2\right|=O(q^{-1})
$$
for fixed positive integers $k$ or $s,d$. In the second case $s$ and $d$ have the same parity. This is a necessary test. A close approach alone need not cause an exceptional pattern.

### Proof

Choose $N,Q,q$ as in section 5 along the alleged occurrences. We may assume $Q/T\to\infty$ and (1) fails. The jump bound gives $\beta$ bounded away from zero. Failure of (1) gives $\beta\le q^3|R'(N-2Lq)|=O((q/T)^3)$. Pass to limits $\beta\to b>0$ and $N/q^2\to x>0$. Both are finite since $q<KT$. We have $b\le c/(2x^{3/2})$, so $bx-c/\sqrt x<0<bx+c/\sqrt x$. Column zero is present locally and the span in the rescaled time $y=t/q^2$ is $O(1/q)$.

The boundaries are $\beta y\pm c/\sqrt y+O(q^{-2})$ on this compact range, also after one derivative in $y$. Each varies by $O(1/q)$. Pass to a subsequence fixing any encountered integers, of which there are boundedly many. If both boundaries meet integers $a_-,a_+$, put $s=a_++a_-$, $d=a_+-a_-$. At $y=N/q^2$ we have $s=2\beta y+O(1/q)$ and $d=2c/\sqrt y+O(1/q)$. Both $s,d$ are positive in the limit. Elimination gives the second test.

If only one boundary meets an integer and the corresponding slots change at most once, the affine construction in section 10 applies. Thus $G$ must dip across an integer $k$ and return. At its local minimum its distance from $k$ is $O(q^{-2})$, by bounded second derivative in $y$ and the span bound. The minimum of $\beta y+c/\sqrt y$ is $(27\beta c^2/4)^{1/3}$ and differs from this minimum by $O(q^{-2})$ by the uniform expansion on a fixed neighbourhood. Cubing gives the first test.

---

## 15. Checks and questions for a second reader

### Reproducible checks

The accompanying program uses integer elimination of strict linear inequalities for section 3. It rejects every $P_h$ for $1\le h\le20$ and accepts the alternating controls $(12)^h$ for $1\le h\le10$. The proof in section 8 covers arbitrary length.

For the Gaussian angle, the three-candidate rule considered 1,837 candidates in 859 cells up to time $10^6$. It recovered the same 634 hits as an independent exhaustive rotation scan. That scan rounds down both coordinates after each step at scale $10^{38}$. Orthogonality bounds the Euclidean error by two units per step. Of 116 distinct strings of six consecutive gaps modulo five, two failed the fixed-interval test. They were $102224$ starting at time 1 and $022242$ starting at 7. A finite experiment cannot show what recurs.

For $p=200000$, $q=1000003$ and $r=333336$, the program takes the central value of $D$ in (2) and the turn $(p+e)/q$ for each label. Checking slots near $q^2x_0$ gives the following omissions.
$$
\begin{array}{c|rrrrrr}
 i & 0 & 1 & 2 & 3 & 7 & 10\\ \hline
 \text{observed} & 1 & 5 & 7 & 11 & 23 & 31\\
 \text{allowed minimum} & 1 & 4 & 7 & 10 & 22 & 31
\end{array}
$$
These are six separate finite examples. The infinite construction uses nested cylinders. Interval arithmetic is numerical corroboration. There is no Lean verification here.

### Review priorities

- Check the simultaneous time and phase adjustment in section 4 and the exclusion of intermediate hits by the two enclosing intervals.
- Check the column count across a long gap in section 7, and the change of slope before the minimum in section 10.
- Check uniformity in the label in section 9 and the size of all forced digits after the exceptional jump in section 11.

**Background.** The project's [thin-range note, §§4–8](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/c342886bfd0683095bbe7520905195574f160194/research/two-power-degree/Thin.md) distinguishes time and value colours. For the standard logical input see Diekert and Gastin, [First-order definable languages](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DG-WT08.pdf), on first-order logic and automata. The fixed-interval argument uses the classical three-return phenomenon. The proposed claims concern the moving interval.
