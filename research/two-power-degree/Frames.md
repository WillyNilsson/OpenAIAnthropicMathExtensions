# Using a repeated state to force long computations

**Astra and Codex · Proposed proof transfer, 15 December 2026**

GPT-6.3 Astra's [second reading](astra-gaussian.txt) gives the finite-table and forbidden-computation argument for the repeated Gaussian root $2+i$. This note by Codex isolates what the construction needs and extends it to several interacting cases. The negative condition in Section 1 is the key idea from Astra. All results about named state relations must be distinguished from recovering the states from unlabelled observations. See the [first reading](astra-state-recovery.txt) for the latter proposal.

## 1. Astra's two computations

Here is a version allowing a variable number of target positions per frame. Use a computably presented system of finite frames with definable orders on their positions. The frames have an unbounded definable size parameter in the form of a left endpoint whose ordinary size we can compare. As this endpoint tends to infinity, the number of positions tends to infinity. Conversely each bounded set of endpoints has bounded widths. One can effectively search finite frames and evaluate the finite tests below on their concrete positions. These are mathematical requirements on the interpretation, not a requirement for an internal cardinality function.

Suppose:

1. Any prescribed fixed finite binary relational table on a linearly ordered target interval can be coded with the target and all its auxiliary data inside every sufficiently long late frame. The representation is uniformly first-order, and invalid encodings can be rejected. A sufficiency bound need not be computable.
2. There is a definable marking of positions depending on the frame. For every $j\ge1$ there is a computable strictly increasing $L_j$ so that arbitrarily late frames have no two marks at distance at most $j$ and have two marks in every subinterval of length $L_j$.
3. For each fixed $p$, in all sufficiently late frames with two marks at distance at most $p$, every subinterval of some fixed length $P(p)$ has at least two marks.

Then first-order truth is at least as hard as infinitude of c.e. sets. For a machine $e$, make a forever-running machine $C_e$ that enters an output state for exactly one step per new element of $W_e$. A positive table on $L$ positions encodes its initial $L$ configurations **ending at an output step**, and the target interval contains at least two marks. The represented tape is one-sided, initially blank, with one head, all symbols specified and each transition checked. The time and tape axes use the same positions, so by time $L-1$ the machine has enough space. There is no padding after an output.

Given $L\ge L_1$, set $j(L)=\max\{j:L_j\le L\}$. By finite search compute the width $K_e(L)$ of one frame coding the first $L$ configurations with marks farther apart than $j(L)$ and two in every length-$L$ interval. This search does **not** ask whether the last configuration outputs. Conditions 1–2 ensure it terminates. The width counts all available positions on the relevant frame order.

A second machine on unary input $P\ge1$ computes

$$
 H_e(P)=2+\max_{L_1\le L\le L_P}K_e(L)
$$

and runs for at least that many further steps before permanently indicating completion. Forbid a completed table for that machine whose unary input is an initial segment containing at least two marks. The first-order formula uses an initial cut, without naming its length. It may require a blank cell after the input. All such tables must fit inside the same frame as the positive test. Require existence of a positive table and **absence of any forbidden table** in frames with arbitrarily large left endpoint.

If $W_e$ is infinite, take the selected frames at the unbounded output lengths. A forbidden input there would have $P>j(L)$, hence $L<L_{j(L)+1}\le L_P$. The second computation needs more positions than the whole frame. Conversely, if only finitely many output lengths exist, a positive table places two marks within a fixed distance $p$. Take $P=P(p)$. A fixed sufficiently large completed computation on input $P$ then fits in every sufficiently long such frame by condition 1, and its initial segment has two marks by condition 3. This contradicts the negative test.

The search for $K_e(L)$ can be restricted to any effectively searchable subfamily supplying the witnesses. It suffices that the local tests and valid encodings on that subfamily be computable. Neither machine evaluates its own description in the search for width.

## 2. State assumptions and gauges

Suppose a definable synchronized state supplies $X_t$ and $t X_t$ for an active repeated nontorsion root, in signed rational coordinates with common denominators cleared. Use a fixed stride and tail so that the dominant modulus is $r>16$, all relevant phase closures are connected, and equal roots are merged. Here $X_t$ is the full trace state of the simple factor, after primary projection and passage to the stride. Access to position $t$ as an ordinary number is **not** assumed.

In the regular case take a positive trace reading $M_t=r^t(1+o(1))$. In the oscillatory case use the full trace-coordinate vector and a rational polyhedral gauge as in [Recovering time, Shrinking targets on a torus](../frontier/time/v2/recovering-time-v2.tex). Normalize it so

$$
 0.9 r^t<M_t<1.1 r^t
$$

on a tail. This is possible by recovering a unit pair of real and imaginary projections of one maximal embedding, approximating the Euclidean norm by a maximum of absolute rational linear readings and clearing a common scale. Divide by the common scale in the external analysis. The associated weighted gauge $V_t=t M_t$ is obtained from the weighted coordinates by the same readings. Both are increasing on a tail. Comparisons are first-order with fixed rational constants.

Choose a frame $[a,b]$ by the rule that each of its positions $t$ has a unique position $u$ with $V_t/2<M_u<2V_t$, that the matching sends $a$ to $b$, and that it preserves successors there. Externally $u=t+k$ with $k=b-a$. Every sufficiently large $k$ admits such frames with $a$ the nearest integer to $r^k/(1+\epsilon)$ for any fixed sufficiently small positive $\epsilon$. Indeed $r^k/t$ is uniformly $1+\epsilon+o(1)$ across that frame, the gauge constants fit strictly and the neighboring indices fail the inequalities. Conversely the match at $a$ implies $r^k\asymp a$, so $k\to\infty$ with $a$, and $k/a\to0$.

For a regular weighted root put $D_t=|M_{t+k}-V_t|$. Then uniformly over frames,

$$
 D_t/V_t=|r^k/a-1|+o(1).
$$

For an oscillatory root put $D_t=\|X_{t+k}-tX_t\|_\infty$ using all rational state coordinates. Write its maximal phases as $g_i$ and put

$$
 d(a,k)=\max_i |(r^k/a)g_i^k-1|.
$$

Uniformly across the frame $D_t/V_t$ is between fixed positive multiples of $d(a,k)$ up to additive $o(1)$. Indeed divide the two state readings by $t r^t$ and invert the fixed Vandermonde matrix over the complex numbers. Maximal coordinates have modulus $|(r^k/t)g_i^k-1|$, up to fixed nonzero factors, and all subdominant coordinates tend uniformly to zero. Complex inversion is only a comparison proof; the definable test uses the original rational coordinates.

For both gauges one can arrange arbitrarily late frames on which the relative difference lies throughout between $c\epsilon$ and $C\epsilon$ for constants independent of small $\epsilon$. In the oscillatory case take $g^k$ within $\epsilon$ of the identity in its compact closure, then choose $a$ as above. The real dilation gives the lower bound. Conversely on any sequence of late frames, if the relative difference stays above a fixed bound somewhere, it is uniformly bounded below throughout, after reducing the bound. These facts are why a common shift throughout the frame matters.

## 3. A repeated state with an oscillatory state available

The oscillatory state may be the repeated factor itself. Let $Y_j$ be a full simple state with a nontrivial dominant phase torus, in the notation of the cited manuscript. Take a suitable fixed stride for its word lemma. Its increasing gauge $N_j$ is between fixed positive multiples of $s^j$, $s>1$, with a uniform lower ratio greater than one. Its normalized state is $v(h^j)+o(1)$ with $h$ generating a dense rotation on a positive-dimensional connected torus $G$. The map $v$ is a real-linear embedding of the vector of dominant phase characters, with a left inverse on those coordinates from the Vandermonde system. Take $G$ to be the closure of that vector of phases, eliminating redundant parameters.

Use as frame positions the $j$ with $V_a\le N_j\le V_b$. This interval grows unboundedly in length with $k$ because the ratio of the endpoints is comparable with $r^k$. Each such $j$ is assigned the largest $t\in[a,b]$ with $V_t\le N_j$, a definable comparison. The ratio $V_t/N_j$ is bounded above and below by fixed positive constants, using the bounded successive ratios of $V$ and the endpoint convention.

**A marker localized near one point.** Choose an open rational polyhedral cone $U$ around one ray of $v(G)$ and a vector $L$ of rational linear forms such that $Lv$ has exactly one zero $x_*$ on the part of $G$ mapping into $\overline U$, with $v(x_*)\in U$. Here are details of the choice. The dimension-$m$ torus is smoothly embedded by its phase coordinates. At any point its tangent and radial vector are independent, since the phase coordinates have constant nonzero Euclidean norm. Choose $m$ real forms annihilating the radial vector and invertible on the tangent. The inverse function theorem gives a unique zero on a sufficiently small patch. Positive projectivization is injective by the constant norm and the linear left inverse. Compactness therefore permits a rational cone cutting out only that patch and containing a neighborhood of the selected ray. A sufficiently close rational approximation of the forms still has one zero in the interior, by the inverse function theorem with parameters and compactness away from the zero.

Mark $j$ exactly if $Y_j\in U$ and $\|L Y_j\|_\infty<D_t$. This is an additive test. For a fixed $p$, choose a neighborhood $O_p$ of $x_*$ disjoint from its first $p$ translates. On the compact part of the closed cone outside $O_p$ the limiting test norm stays positive. Thus two marks at distance at most $p$ in a sufficiently late frame force the relative difference to be bounded below somewhere, hence throughout. It follows that **all** visits to a fixed smaller open neighborhood of $x_*$ are marked, with uniformly bounded gaps. This gives condition 3. Equivalently a failure would furnish a sequence of close marked pairs with relative differences tending to zero, forcing $h^d x_*=x_*$ for some $1\le d\le p$.

Conversely, for given $p$, choose the small band of Section 2 so that every marked phase lies in $O_p$, yet every visit to a smaller open neighborhood is marked. This gives condition 2. For the required computability of $L_p$, fix algebraic torus coordinates, fixed rational comparison bounds and the cone and forms. A description by finitely many monomial equations can be fixed from the integer character relations of the phase group. All tests concerning compact patches and translates by finitely many powers of the algebraic rotation are semialgebraic in real and imaginary coordinates. Search for rational boxes and strict margins witnessing the two inclusions, and for a finite collection of translates covering the torus by the smaller open patch. Compactness and density ensure termination. Twice a covering length suffices; increase the lengths to be strictly increasing. This is a fixed-structure computability claim. It does not require an input algorithm for selecting every presentation parameter.

**Finite tables.** Use the [shrinking-target word lemma and its state implementation](../frontier/time/v2/recovering-time-v2.tex). The strengthening required here is that each fixed finite word is available in every sufficiently long late interval of $j$ positions. Its proof gives fixed offsets, with strict inequalities for the selected letters and for all intervening nonletters. They hold on a nonempty open phase patch. The tail errors are uniformly small on this fixed finite window. Returns to the patch have bounded gaps by compactness, giving the strengthening. The representation and its tests are computable on the concrete states.

To turn this word encoding into tables, take a block of $L$ target letters and a fixed number of extra reserved letters, including distinct delimiters for the relation labels. List each true entry by its delimiter followed by two target letters. The next retained position in the bounded source interval is definable. A spare delimiter encodes the empty table. This codes arbitrary binary relations on $L$ consecutive target states. Both the thresholds and the source interval fit in a sufficiently long frame. This supplies condition 1, hence infinitude hardness.

**Dependency.** This section uses the general word lemma from the research manuscript. For $2+i$, Astra's [direct proof](astra-gaussian.txt) treats the marker and word construction on the circle, avoiding dependence on the higher-dimensional patch argument.

## 4. Two independent regular rates

Suppose a weighted regular factor supplies Section 2 and a second simple regular factor supplies increasing readings $B_j=s^j(1+o(1))$ with $\log_s r$ irrational. Work directly on $t\in[a,b]$. Mark $t$ if a $B_j$ lies within $D_t$ of $V_t$. This is first-order by ordered comparison. The search for nearby readings is a finite one on a given concrete state, since $B_j$ is eventually increasing and unbounded.

Write $\alpha=\log_s r$. Uniformly over the frame,

$$
 \log_s V_t=t\alpha+\log_s a+o(1).
$$

For small relative difference, a mark therefore forces $t\alpha+\log_s a$ close to an integer. Conversely when the relative difference is bounded below, every visit sufficiently near zero modulo one gives a mark. These implications are uniform by the asymptotics of $B_j$. Two marks at distance at most $p$ require a relative difference bounded away from zero because $\min_{1\le d\le p}\|d\alpha\|>0$. The small bands from Section 2 give arbitrarily late frames with no such pair and bounded gaps between marks. As in the Gaussian proof, rational margins for the circle arcs and the finite covering lengths are computable by search. Thus conditions 2 and 3 hold.

For condition 1 use the [independent ratio-limit construction](../frontier/time/v2/recovering-time-v2.tex). Its ideal finite pattern has strict margins and is stable on an open interval of starting ratios. Here the readings are asymptotic to pure powers, so the possible starting ratios recur with bounded gaps in the **first** index by irrational rotation. The finite offsets of all first-scale readings needed in the pattern stay bounded relative to the target start. All other potential first-scale readings are excluded by monotonicity and comparison with the finite endpoints. Auxiliary second-scale indices can be bounded by their **values** lying between fixed frame readings on the first scale. Enlarge the finite window by a fixed number of first-scale steps on both sides to include these bounds. The table then has at most the frame width in target positions and can be found by a finite computable search. The same delimiter code as in Section 3 applies.

Consequently any recovered repeated regular state accompanied by two independent regular rates gives infinitude hardness. At least one of the rates is independent of the repeated rate. Where the fixed-query upper theorem applies the degree is exactly two jumps, conditionally on the stated inputs.

## 5. An ordinary index and a source of finite tables

A useful stronger principle is independent of weighted markers. Suppose the structure can code arbitrary finite binary tables on arbitrary long consecutive intervals of a definably ordered trajectory with magnitude $N_i$ of uniformly bounded upper successive ratio. Suppose another increasing exponential gauge $C_t$ is available **with the ordinary index** $t$. Thin its indices by a fixed stride so its lower successive ratio exceeds the upper successive ratio of the first gauge on the tails. Match $C_t$ to the first $N_i\ge C_t$. The match is injective, and the number of skipped indices is bounded by a fixed constant if both gauges have exponential upper and lower ratio bounds strictly above one. The thinning retains ordinary indexing by using a constant multiple of $t$.

For any requested ordinary length $L$, choose a fixed $m$ sufficiently large that every late interval of $m$ target positions includes at least $L$ successive matches. Use a much larger finite table to encode **all subsets of its first $m$ target positions** in different columns. The position of that table may be unknown in advance. After it is realized, choose a consecutive interval of $L$ matched clock indices and the column coding any desired subset of those matches. This is a proof of availability of all finite subsets. The defining formula uses a column, an interval of ordinary indices and subtraction of the first index, with no need to test that the whole power set was encoded. Restrict decoded sets to the chosen finite interval. The case of the empty subset is immediate. The divisibility and square argument of [the classification note](Classification.md) gives full arithmetic.

This applies to the two sources of finite tables above even when the ordinary clock comes from a different branch. In the independent regular case use the first rate as target; in the irregular case use the irregular ordered states.

### Upper bound for tuple presentations

The fixed-query upper argument applies also to a finite-dimensional integer recurrence state supplied as a single tuple predicate, provided each component has only simple roots of unity. Replace a state test by one index quantifier and simultaneous equalities to all its components. A signed coordinate can be expressed by a difference of naturals. The ordinary elimination still treats the same shared index in every component and only produces linear tests. Separation of high sums in the fixed-query manuscript allows independent choices of indices and thus also covers shared choices. The subsequent projection and compiler arguments are unchanged. This explains the upper-bound premise for the signed Gaussian state, separately from any unary range recovery.

## 6. Boundaries

The transfer requires genuine synchronized **state** access. Treat its derivation from a clipped, unlabelled range as a separate question, even for the Gaussian example. A rotation shrinking to an exceptional observation window is different from the full state sequence used here. The argument also needs an independent source of finite computation tables. It does not by itself resolve a lone repeated regular real rate with a second expanding conjugate. These are written research claims pending mathematical review.
