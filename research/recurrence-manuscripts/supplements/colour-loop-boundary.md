# How far can a first-order test see?

**A proposed boundary for the square-root rotation word.** Research note by Codex for Willy Nilsson, 17 December 2026. Written argument for review. No independent verification, literature survey, or Lean check is claimed.

## 1. The question and the result

For an irrational turn $\theta$ let $W_m$ list, in time order, the residues modulo $m\ge2$ of the positive integers $n$ such that
$$
 \|n\theta\|<R(n),\qquad R(n)=\pi^{-1}\arcsin(1/(2\sqrt n)).
$$
The norm denotes distance to the nearest integer. A factor is a nonempty finite contiguous segment of the word. A language **occurs** if some factor belongs to it. It **recurs** if such factors have arbitrarily late starting positions. Their lengths may vary without bound.

Assume that the convergent denominators satisfy, eventually,
$$
 q_{j+1}\le C q_j^\kappa,\qquad
 1<\kappa,\qquad \kappa(1+\kappa)<3. \tag{G}
$$
In particular $\kappa=5/4$ works, and $q_{j+1}=q_j^{1+o(1)}$ suffices for (G). For effectiveness take rational bounds and a starting index, or enlarge $C$ to cover the finite initial exceptions. For one fixed word those constants can be hard-coded if they exist.

**Proposed theorem.** Suppose also that every finite string of positive continued-fraction digits occurs infinitely often. Given a finite automaton and $b\ge1$, one can decide whether its language recurs on factors that split into at most $b$ consecutive pieces, each missing at least one colour. Different pieces may miss different colours. The result is uniform in $m,b$ and the automaton. If the hits are computable and the bounds in (G) are supplied, one can also decide occurrence and provide a cutoff in the nonrecurring case.

This permits arbitrarily long runs. In particular it covers the gap tests of *What a long run reveals*, sections 2–3. For those particular tests we get the sharper conclusion of **only finitely many starting positions** under (G) alone. The digit hypothesis is unnecessary for that exclusion.

The proof below addresses one rotation word. None of the hypotheses on the continued fraction is asserted for the Gaussian angle $\arg((3+4i)/5)/(2\pi)$.

## 2. A graph test before doing any number theory

Restrict the automaton to states both reachable from the initial state and able to reach an accepting state. Use letter transitions, eliminating empty transitions first. There is a uniform bound $b$ for all accepted words exactly when each strongly connected component lacks at least one colour among its internal edges.

Indeed an accepting path passes through each visited component once, in the order of the acyclic component graph. Internal subpaths and individual intercomponent edges give at most $2s-1$ nonempty pieces for $s$ useful states. An empty language is immediate. Conversely, in a useful component containing every colour internally, join representative edges of all colours into a closed walk. Arbitrary powers of the walk can be inserted into an accepting path. Every copy requires a cut strictly inside it. Thus no bound works.

For a supplied $b$ the restriction on factors is itself regular. Guess the cuts and a missing colour per piece. The theorem applies to any regular language after intersecting with this restriction.

## 3. Short in time, even when long in the word

Consider a qualifying factor whose first hit is $N$. Put $T=\sqrt N$, $K=1000m$, and take the first convergent denominator $Q\ge KT$, with predecessor $q$. By (G), $Q\le C(KT)^\kappa$. For fixed $m,b$ put $D=bmQ=o(N)$.

Every block of $mQ$ consecutive times within $[N,2N]$ contains a hit of each colour. For a fixed residue, use the $Q$ successive phases of step $m\theta$. From the convergent with denominator $Q$ they are within $m/Q$ of a translated grid of mesh at most $m/Q$. The target radius is at least $1/(10T)$. The grid works regardless of where the block begins.

Consequently the elapsed time in the factor is at most $D$. To see this without first assuming the endpoint is below $2N$, start at the first hit of each piece. Its missing colour must occur within $mQ$ times. The next piece, if any, must start no later than that occurrence. The last piece ends before its missing colour occurs. Iterate using $D<N$.

By best approximation, for $1\le u\le D$,
$$
                  \|u\theta\|\ge\frac{1}{(1+C)D^\kappa}.
$$
Use the last denominator at most $D$ and its successor. Meanwhile the variation of $R$ is at most $D/T^3$ since $|R'(t)|=1/(2\pi t\sqrt{4t-1})$. At late starts
$$
                 (1+C)D^{1+\kappa}<T^3
$$
by (G). This is an effective inequality with the indicated data.

On either side of zero no rejected phase can be closer to zero than an accepted one. Such a reversal would require two phases closer together than the separation bound. Choose the two endpoints independently and strictly between the appropriate hits and misses, keeping their magnitudes below $2/T$. This reproduces the entire factor with a **fixed** interval. It includes all intermediate misses. One can perturb the endpoints to avoid finite ties.

In the earlier long-run test each repeated $A$ gap preserves the colour modulo five. Between the finitely many exceptional gaps the factor therefore splits into finitely many pieces missing colours of the alphabet modulo 125. A fixed interval has gaps among $s,t,s+t$ for two coprime simple return times, by the elementary two-vector proof in section 3 of that draft. Three distinct observed gap residues $A,E_i,E_{i+1}$ with residues $0,1,1$ modulo five would force $E_{i+1}-E_i=\pm A$ modulo 125. The old decoding conditions exclude this. Hence those tests cannot recur under (G).

## 4. Why a fixed-interval description can be searched effectively

Fixed intervals alone would leave an unbounded search through word lengths. Here a bound on the number of arithmetic progressions removes that problem.

Let $p/q$ be the convergent before $Q$, let $r$ be the denominator before $q$, and write
$$
 e=\|q\theta\|,\qquad \rho=r/q,\qquad V=\|r\theta\|/e.
$$
Work late enough that $q>r>1$. The consecutive convergent vectors are an integer lattice basis. After reflecting the phase coordinate if necessary their signed errors are $e,-Ve$, and $e(qV+r)=1$. Translate the first time of the factor to zero and translate its phase to zero. A candidate offset $n$ and integer lift of its phase have the form
$$
 n=qz+rk,\qquad \text{signed phase}=e(z-kV),\qquad z,k\in\mathbb Z .
$$
The fixed interval becomes $L<z-kV<H$ with $L<0<H$ and endpoints bounded in magnitude by $4/(eT)$. Write $n_*$ for the last offset. Throughout $0\le n\le n_*$ every possible label satisfies
$$
 k=\frac{n/q-(z-kV)}{V+\rho},\qquad |k|<bm+4K+1,
$$
using $n_*\le D$, $eQ<1$ and $q<KT$. The same bound holds if the normalized error varies over the whole interval at any real time between the endpoints. Fix $J=bm+4K+2$.

### A finite decision procedure

Use variables $\rho\in(0,1)$, $V>1$, $L<0<H$, and guess the initial colour and the residues of $q,r$ modulo $m$ with $\gcd(q,r,m)=1$. These residues are constants in each branch. Guess $k_*\in[-J,J]$ and take $z_*$ integral for the last hit. Require
$$
 z_*+k_*\rho\ge0,\quad L<z_*-k_*V<H,\quad
 H<(J+1)(V+\rho),\quad z_*+k_*\rho-L<(J+1)(V+\rho).
$$
The last two inequalities exclude every unlisted label throughout the span. For a singleton use $z_*=k_*=0$. Otherwise require strictly positive duration.

For each listed $k$ choose integral endpoints $a_k,b_k$ by
$$
 a_k-1<L+kV<a_k,\qquad b_k<H+kV<b_k+1 .
$$
This gives exactly the eligible integer slots $a_k\le z\le b_k$, including the possibility of none. We may impose strict comparisons by the earlier finite perturbation. Guess $f_k=\lfloor k\rho\rfloor$ and the ordering of the fractional parts $k\rho-f_k$. For $k=0$ the fractional part is zero. For nonzero $k$ require it strictly between zero and one and all fractional parts distinct. In the original problem this holds eventually since $q>2J$ and $\gcd(q,r)=1$.

Sort slots by row $i=z+f_k$ and then by this fixed order. Only rows from zero through $z_*+f_{k_*}$ are needed. Clip the last row after its last hit. Column $k$ is active on just one integer row interval. Guess the ordering and coincidences of all row starts, ends plus one and clipping boundaries. Between these boundaries the active columns are fixed. The emitted colour from column $k$ in row $i$ is the initial colour plus
$$
                     (i-f_k)q+kr \pmod m .
$$
It depends only on the row modulo $m$. Handle the last clipped row separately, also when it is the first row.

On each of boundedly many row intervals the output is periodic with period $m$ rows. A finite automaton reading repetitions of a fixed block has an eventually periodic transition relation as a function of the repetition count, by finiteness of binary relations on its states. Consequently its acceptance test is Presburger in the integer row endpoints. Include the missing-colour restriction in the automaton.

All remaining conditions are linear in integer and real variables. For instance $kV$ and $k\rho$ have fixed integer $k$ in each branch. Eliminate the real variables by rational linear elimination with strict inequalities, then decide the integral conditions by Presburger arithmetic. There is no variable times variable. This is a decision argument, with no practical complexity claim.

## 5. Realizing a feasible solution arbitrarily late

Fix the integer witnesses of an accepting branch. The real constraints are open after the singleton convention. Choose a witness with irrational $V$ and irrational $\rho$. The finite word is locally constant under small perturbations.

For the actual rotation, the backward continued fraction $r/q=[0;a_j,\ldots,a_1]$ and forward complete quotient $V=[a_{j+1};a_{j+2},\ldots]$ can be forced into the two indicated neighbourhoods by prescribing a finite digit block on either side of the cut. The denominator residues can be forced too. The digit update $(q,r)\mapsto(aq+r,q)$ acts by a permutation modulo $m$. Digit $m$ swaps entries, and together with digit 1 generates elementary additions. These act transitively on primitive pairs. For example lift the first coordinate positively, choose a coprime lift of the second by avoiding any extra prime divisors of the first by the Chinese remainder theorem, and apply Euclidean subtraction. Inverses are positive powers modulo $m$.

For an unknown incoming pair, process the finitely many initial possibilities in turn. Steer the current image of each to the predecessor state required for the fixed digit block, then append that block. Every occurrence of this combined finite string gives a desired cut somewhere inside it. The digit hypothesis gives arbitrarily late such cuts.

It remains to place the first time, including its residue. At a suitable cut put $\lambda=(H-L)/2$ and $X=-(H+L)/2$. Choose real $N_0$ with $R(N_0)=\lambda e$, so $N_0\asymp e^{-2}$. We want the first time $N$ to have the prescribed residue and signed phase near $eX$.

Round the coefficients of $(N_0,eX)$ in a translate of $m$ times the two-vector lattice above, fixing the desired time class. This costs $O_m(1/e)$ in time and $O_m(e)$ in phase, with constants allowed to depend on the chosen neighbourhoods. The scaled phase error therefore lies in a fixed compact interval. Integer combinations of $m,-mV$ are dense for the chosen irrational $V$. Finitely many such corrections approximate every error in the compact interval to any fixed tolerance. This remains true for sufficiently close actual quotients. Applying a correction costs another $O(1/e)$ in time and preserves the colour.

The finite list has time span $O(1/e)$, with constants depending on the fixed integer witnesses. Throughout that list the change of radius from $R(N_0)$ is $o(e)$. The strict margins, including the two inequalities excluding outside columns, preserve both hits and misses. Thus the same word occurs arbitrarily late. This proves the equivalence between feasibility and recurrence. In fact every affirmative instance has one fixed accepted word that recurs.

For occurrence, if feasibility fails, section 3 and the column bounds give a computable cutoff on starts. For each earlier hit compute a prefix extending beyond the first occurrence of every colour from that hit, and iterate this operation $b$ times. No valid segment from that hit extends further. All colours recur by the grid argument. This finite check completes the algorithm.

## 6. The link to the full first-order theory of one word

For a fixed computable word on a finite alphabet, consider the two questions “ever?” and “arbitrarily late starts?” for **all first-order definable finite-word languages**. Their joint oracle has exactly the degree of the first-order theory of the infinite word. The easy direction relativizes to an interval. Here is a proof of the other direction, using the standard effective counter-free deterministic Muller automaton characterization of first-order infinite-word languages.

For a sentence take such an automaton. The finite-word transformations have an aperiodic transition monoid. The language giving any chosen transformation is first-order by the finite-word theorem. Find a transformation $f$ of smallest image size among those occurring arbitrarily late. All transformations of smaller image size disappear after a common cutoff. Find it by asking the occurrence question with $j$ arbitrary letters prepended, increasing $j$. This tests existence of a factor starting at or after $j$.

Read the computable word to a copy of $f$ beyond that cutoff. All such copies end in the same actual state $p$. Indeed compare two disjoint copies with intervening word $v$. The factor consisting of both copies and the middle has rank at least that of $f$. Reading $v$ and then the second copy therefore permutes the image of $f$. By aperiodicity the permutation is the identity. Compare overlapping copies to one later disjoint copy.

A state $s$ recurs in the run exactly if arbitrarily late factors consist of a copy of $f$ followed by a word sending $p$ to $s$, allowing an empty suffix. These are first-order finite-word languages. Test each and use the Muller condition. This proves the reduction.

Consequently the remaining problem for words under these hypotheses can be confined to automata with a useful component carrying every colour, with no a priori bound on the number of traversals. Having such a component is only a way to survive the graph test. It gives no hardness by itself.

## 7. A concrete obstruction at the next level

Fix $m=5$. Assume only the digit recurrence hypothesis. There are arbitrarily late time intervals of length comparable to their starting times on which every colour occurs repeatedly, yet **no two successive hit colours are equal**. In fact there are unboundedly many disjoint subintervals each seeing every colour.

Use the steering argument in section 5 to obtain consecutive denominators $q,r$ with $q\equiv r\equiv1\bmod5$ and $q/2<r<q$. To arrange the ratio prescribe the last digit 1 and steer to the required predecessor pair before it. Prescribe forward digits $1,21$ so that $1<V<1.05$, and then sufficiently many fixed ones that a later denominator $Q'$ is between $10^4q$ and $10^5q$. One may stop at the first such crossing since the ones give successive ratios below two. There are arbitrarily large such $q$.

Take the interval of times where
$$
                        0.69e\le R(t)\le0.74e .
$$
Here $1/e=qV+r$ is comparable to $q$. The inverse radius is $1/(4\sin^2(\pi R))$, so both the duration and initial time are comparable to $q^2$. The grid at $Q'$ ensures each block of $5Q'$ consecutive times inside this interval sees all five colours. Hence the number of disjoint complete blocks tends to infinity.

At a hit let $y$ denote its signed phase in units of $e$ with the orientation of section 4. We have $|y|\le0.74$. If $y\le-0.4$, the step $q$ gives $y+1$ of magnitude at most $0.6$. If $y\ge0.4$, the step $r$ gives $y-V$ of magnitude below $0.65$. Otherwise the step $q+r$ gives $y+1-V$ of magnitude below $0.45$. Thus between successive hits both inside the interval the gap is at most $q+r$. Indeed if it were longer, the indicated step would give an intervening hit.

Write the gap vector in the oriented basis as $(aq+br,e(a-bV))$. Opposite nonzero signs of the integers $a,b$ give magnitude at least $e(1+V)>1.48e$, impossible for the difference between the two errors. Positive time therefore forces $a,b\ge0$. Since $r>q/2$ and $aq+br\le q+r$, we have $1\le a+b\le2$. Thus the gap is 1 or 2 modulo five, proving the assertion.

This matters even under (G). With a fixed missing colour, the time bound at $N$ was $O(N^{\kappa/2})$. With just one missing adjacent pattern it can be of order $N$. A natural next observable is the sequence of colours at positions where a colour equals its successor. Those marks are first-order definable, and their absence can span a macroscopic time interval. No complexity lower bound follows from this example alone.

### One numerical check

At the continued fraction $[0;3,2,4,3,4,5,5,1,1,21,1,1,\ldots]$ with a final all-ones tail, use the consecutive denominators $q=13961$ and $r=11706$. The interval runs from time 32026618 through 36836327. A direct scan of all 4809710 times found 265 hits and 50 disjoint groups containing all five colours. Among the 264 gaps, 82 equalled $q$, 74 equalled $r$ and 108 equalled $q+r$. None was divisible by five. The script below reproduces the finite check with Python and mpmath 1.3.0. It uses a single illustrative turn, which does not itself have the digit recurrence hypothesis.

```python
from mpmath import iv as I
from collections import Counter
I.dps=70
p,q,b,r=4049,13961,3395,11706
assert p*r-q*b== -1 or p*r-q*b==1
V=1+1/(21+(I.sqrt(5)-1)/2)
e=1/(q*V+r)
angle=(p*V+b)*e
def last(rho):
    z=1/(4*I.sin(I.pi*rho*e)**2)
    n=int(z.mid)
    assert n<z<n+1
    return n
L,H=last(I.mpf('0.74'))+1,last(I.mpf('0.69'))
def nearest(x):
    j=int(x.mid+I.mpf('0.5'))
    assert abs(x-j)<I.mpf('0.5')
    return j
# Use exact integer comparisons with an enclosing angle.
M=10**33
P=nearest(M*angle)
hits=[]
bound=int((e*M).mid)+2
assert bound>e*M
for n in range(L,H+1):
    y=n*P%M
    y=min(y,M-y)
    if y-n>bound:continue
    R=I.atan2(I.mpf(1),I.sqrt(4*n-1))/I.pi
    if y+n<M*R:hits.append(n)
    else:assert y-n>M*R
assert H<10**8
spans=Counter(n-m for m,n in zip(hits,hits[1:]))
seen=set()
groups=0
for n in hits:
    seen.add(n%5)
    if len(seen)==5:groups+=1;seen.clear()
print(L,H,H-L+1,len(hits),spans,groups)
assert (H-L+1,len(hits),groups)==(4809710,265,50)
assert spans==Counter({q:82,r:74,q+r:108})
```

## 8. A decision about further work

The current argument eliminates the earlier long-run mechanism under (G). A bounded experiment would examine the ordered list of successive equal-colour marks from section 7. The test is whether a single finite rule, expressed in the hit word, can recognize changes of consecutive continued-fraction bases or whether there are unavoidable false identifications. It must not be given the turn, denominators or actual elapsed times as extra predicates.

A useful stopping point would be either a reduction covering all remaining first-order automata, or a mechanism shown to work for an algebraic circle point inside a genuine recurrence range. A fifth degree would additionally require proving the degree lies outside the proposed four. A lower bound of $0''$ alone cannot do this.

This note builds on the project drafts *Returns to a shrinking interval* and *What a long run reveals*. The logical input in section 6 is discussed in Diekert and Gastin, [First-order definable languages](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DG-WT08.pdf). This is an exploratory proof, with no new Lean verification or literature review.
