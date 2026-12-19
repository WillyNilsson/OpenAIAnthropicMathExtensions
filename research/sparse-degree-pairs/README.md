# Which pairs of decision problems can one list of powers of two encode?

**Research note · 15 December 2026 · Written proof proposed for scrutiny**

Willy Nilsson directed this work and asked how far the fixed-query phenomenon extends. Claude Fable suggested a classification problem for recurrence ranges. Codex developed the construction and argument below. Neither prior publication of this result nor novelty has been established. The note has no independent expert review or Lean verification. It concerns a larger class than linear recurrences.

## A concrete consequence

There is a list of powers of two with polynomial-time membership in binary for which a single ordinary program decides **every existential sentence** about addition, order and list membership, even with arbitrary Boolean combinations in the matrix. Yet the following question, as the positive integer coefficient $c$ varies, has exactly the difficulty of the halting problem.

> Are there only finitely many list entries $x$ for which $cx$ also occurs?

Each $cx$ abbreviates a fixed sum of copies of $x$ in its own sentence. Variable multiplication is absent. The whole first-order theory has that same degree. Every fixed formula with numerical input variables has an ordinary decision program.

Even the first two levels of questions can be prescribed together. This gives many intermediate examples once one allows computable selections of powers. Whether the same variation can occur among linear recurrence ranges is a separate question.

Here is how a computable list can carry information about an endless computation. Give a program its own ratio $c$. As long as the program has not been seen to halt, keep making pairs of list entries in that ratio. Once it halts, stop making those pairs. The difficulty is to prevent accidental pairs from appearing, and to make sure that more complicated questions about the list cannot extract extra information. The construction below addresses both problems.

## Statement

Work on $\mathbb N$ including zero, with the language $0,1,+,<,P$. Write $E(P)$ for existential sentence truth with arbitrary quantifier-free matrices, $S(P)$ for truth with a prefix $\exists^*\forall^*$, and $T(P)$ for all first-order sentence truth. Empty blocks are allowed. A compiler takes a formula with free variables to an index of an ordinary total program deciding it on all assignments. The compiler may have an oracle, but the output program has none. Say its exact cost is degree $\mathbf d$ if precisely the oracles computing $\mathbf d$ can implement some such compiler.

**Degree-pair theorem.** Let $A$ be computably enumerable (c.e.) and let $B$ be c.e. relative to $A$. Uniformly from an enumerator for $A$ and an oracle semidecider for $B$ with oracle $A$, one can construct a polynomial-time decidable $P\subseteq\{2^n:n\in\mathbb N\}$ such that

$$
E(P)\equiv_T A,\qquad
S(P)\equiv_T T(P)\equiv_T A\oplus B .
$$

Every fixed query is computable. The exact compiler cost is $\deg_T(A\oplus B)$. In fact the following two coefficient problems have degrees $\deg_T A$ and $\deg_T(A\oplus B)$ respectively, for the very same $P$.

1. Is there an $x$ with $P(x)\land P(cx)$?
2. Are there only finitely many such $x$?

Since the first lower bound uses a positive existential sentence, the positive existential fragment also has degree $\deg_T A$. For the second assertion about the join, use the additional repeated tags for $A$ specified below. All degrees here are Turing degrees. No polynomial bound on the size of the formula produced by a reduction is intended.

**Why these pairs exhaust the possibilities for the first two fragments.** For any computable predicate, $E$ is c.e., $E\le_T S$, and $S$ is c.e. in $E$. Indeed, search for the first existential tuple, using the $E$ oracle to rule out a counterexample to its universal part by inserting numerals. For any admissible pair of degrees, choose $A$ in the first degree and $B$ in the second, c.e. in $A$. Then $A\le_T B$, so the displayed join has the required second degree. Our examples realize each pair while keeping full truth and compilation at that second degree. This last equality is an attainment statement, not an upper bound by $S$ for arbitrary predicates.

For the concrete example choose $A$ computable and $B$ the ordinary halting set. Choosing $A$ equal to the halting set and $B$ its jump reproduces the first and second jumps at the level of these fragments. Different examples result from choosing a c.e. degree strictly between computability and the halting degree.

## 1. Producing a computable sequence of labels

Take a neutral symbol $*$, a one-time symbol $a_e$ for each $e$, and repeatable symbols $b_j$ for $j\in\mathbb N$. Put $C=A\oplus B$, with the even column for $A$. It is c.e. in $A$. The repeatable symbols encode $C$ by **finite** occurrence. This includes a second copy of the $A$ information and proves the join claim for the second coefficient problem.

Fix an oracle machine halting on exactly $C$ relative to $A$. A certificate $r$ for input $j$ describes a finite halting transcript, including a finite enumeration stage justifying each affirmative oracle answer. Check the finite computation and affirmative witnesses directly, and refute any negative answer if its queried number ever enters $A$. Malformed certificates are refuted immediately. Hence invalidity is uniformly c.e., validity is decidable in $A$, and $j\in C$ exactly when some certificate is valid.

Enumerate by a computable coding all requests $(w,h)$, where $w$ is a finite word on $*$ and the $b_j$, and $h$ an arbitrary copy number. Each code $i$ denotes at most one request. Every word has infinitely many distinct codes. For example, encode both fields by a self-delimiting binary code using unary letter indices and skip malformed codes. A request at code $i$ may print once, after all certificates $r<i$ for every $j$ occurring in its $b_j$ letters have been refuted. The empty set of required refutations imposes no delay.

At stage $s=0,1,\ldots$ do the following.

- Print $*$.
- Print each previously unprinted $a_e$ with $e\le s$ seen within $s$ steps of the enumeration of $A$.
- In code order, print each previously unprinted eligible request with $i\le s$, word length at most $s+1$, and letter indices at most $s$. Require that the respective refutation procedures have succeeded within $s$ steps. Keep each word contiguous.

The sequence is infinite and computable without an oracle. At letter position $t$, counted from zero, its subscript if present is at most $t$. Its first $n$ letters are computable in time polynomial in $n+1$ for the fixed presentation. It suffices to simulate $n$ stages, with polynomially many bounded simulations on polynomial-size data, and stop after $n$ letters. In particular use a single fixed ordinary refutation program simulated for at most $s$ machine steps per test.

Two properties will be used.

* **Disappearance.** A repeatable symbol $b_j$ occurs finitely often exactly if $j\in C$. Given $A$ as oracle, this positive case can be recognized by a terminating search for a valid certificate $r$. Then only requests with $i\le r$ can ever print a word containing $b_j$. Their eventual eligibility is decidable with $A$ by testing finitely many certificates. Simulate until every eligible one of them has printed to obtain an explicit cutoff. The one-time symbol $a_e$ occurs exactly once if $e\in A$ and otherwise never. With $A$ its cutoff is also computable.
* **Richness.** For any finite set of repeatable letters whose indices lie outside $C$, every finite word on them and $*$ occurs contiguously infinitely often. All copy requests for the word eventually print. In particular every such repeatable letter really occurs infinitely often.

The first cutoff procedure is partial with oracle $A$ on arbitrary repeatable letters. Waiting for all the finite letters to identify themselves would be an error in the existential upper bound. Section 4 handles this asymmetry.

## 2. Turning labels into a list

At position $t$ put $m_t=2t+10$, $u_t=2(m_t!)$, and $v_t=u_t+d_t$ where

$$
d_t=\begin{cases}
(2e+3)! & \text{for }a_e,\\
(2j+4)! & \text{for }b_j,\\
2(t+4)! & \text{for }* .
\end{cases}
$$

Include precisely $2^{u_t}$ and $2^{v_t}$ in $P$. The start of each pair is independent of the labels. Always $0<d_t<m_t!$, so $v_t<3m_t!$. For any earlier pair its exponents are below $3(m_t-2)!<m_t!$. Every cross-pair positive difference ending in pair $t$ therefore belongs to $(m_t!,3m_t!)$, which contains no factorial. The neutral gap is not a factorial either. The odd and even factorial arguments for the two data types never coincide.

Membership of a binary integer of length $n$ is decidable in polynomial time. Reject any input with other than a single one bit, extract its exponent $h<n$, and generate pairs up to the first $u_t>h$. At most $n+1$ letters are needed. All factorial arguments are $O(n+1)$ and the computations may also be capped at $n+1$. There is no need to write out the represented list entries.

For $c=2^{(2e+3)!}$ there is exactly one successful pair if $e\in A$ and none otherwise. For $c=2^{(2j+4)!}$ the solutions are finite exactly when $j\in C$. These are effective reductions. Finiteness is the $\exists\forall$ sentence

$$
\exists z\,\forall x\ \bigl(x\le z\ \lor\ \neg P(x)\ \lor\ \neg P(cx)\bigr).
$$

This proves both lower bounds, including the claim for actual coefficient problems. The coefficients can be extremely large.

## 3. What a finite automaton can see

Use the binary word $W$ whose bit at position $h$ is $1$ iff $2^h\in P$. All bit positions are read least significant first. We record two standard effective translations to make the scope of the upper bounds precise.

* Given an existential sentence, construct a deterministic finite automaton accepting some finite prefix of $W$ exactly if the sentence is true. Guess the witnesses on parallel binary tracks, padded with high zeros. Give every relevant term its own track, with exact finite addition, constants, equality and order checked by finite automata. Enforce all term equations with no final overflow, including terms inside negations. A $P$ test requires a single one on the term track at a position where $W$ has a one. This is a regular test and can be complemented. Evaluate the Boolean matrix, project out the tracks and determinize. Every witness and all its terms fit some finite prefix. Conversely any accepting finite encoding supplies genuine witnesses. Use nonempty prefixes as needed.
* Given any first-order formula, construct an effective deterministic Muller automaton on $W$ and the free number tracks. Number tracks are finite sets of bit positions, encoded by eventually zero tracks. Addition is checked by binary carry. Order, constants and the one-bit test are as above. Quantification over finite sets of positions is expressible in monadic second-order logic on the ordered word by requiring a bound on the set. Apply the effective Büchi and McNaughton theorems. Acceptance depends on the set of states seen infinitely often. For the finite-prefix question we can likewise keep an absorbing bit indicating whether acceptance has ever occurred, including at the initial position.

Once numerical input tracks have ended, all additional tracks are zero. At each pair boundary $u_t$ the word up to the next boundary is

$$
1\,0^{d_t-1}\,1\,0^{u_{t+1}-u_t-d_t-1}.
$$

Summarize a block by the function taking each starting state to its ending state and the set of states visited, including endpoints. These summaries form a finite monoid by composition and union along the run. Powers of the summary for a zero are effectively ultimately periodic. Compute a threshold $H$ and positive period $p$ by iterating to the first repetition. This is a statement about visited states as well as endpoints.

Choose a computable threshold $T$ for $t$ and a finite set of exceptional letter types $F$ as follows.

1. For $t\ge T$, both $u_t$ and $u_{t+1}$ are multiples of $p$, the second zero run has length at least $H$, and the neutral distance is divisible by $p$ with $d_t-1\ge H$. These hold eventually by the factorial bounds, independently of the actual letters.
2. Keep as exceptional every data type whose distance is not divisible by $p$ or whose first zero run is shorter than $H$. There are effectively only finitely many, since factorial arguments beyond $\max(p,H+2)$ work.

Map all other types to $*$. After $T$, each projected letter determines a single block summary. For $*$ the two zero lengths are both $-1\bmod p$ and at least $H$. For an exceptional type its first length is known exactly and its second length is $-d_t-1\bmod p$ and long enough. Thus the dependence of the second run on the first introduces no hidden parameter.

The resulting finite stream, after deleting a finite prefix, uses just $*$ and the exceptional $b_j$ with $j\notin C$. Call this alphabet $D$. Every finite $D$-word occurs arbitrarily late by richness. A finite initial prefix, or the boundary at which input tracks end, cannot change this property.

**Finite graph fact.** Suppose a complete deterministic finite transition system reads a word over a finite alphabet $D$ in which every finite word occurs arbitrarily late. Its run eventually enters a bottom strongly connected component of the graph of all $D$-transitions and traverses every labelled edge there infinitely often. To prove entry, start with the set of possible current states. Pick a state outside the union of bottom components and append a word taking it to that union. Images already inside stay inside. The number of distinct possible images still outside drops strictly. Repeat to obtain a finite forcing word. It occurs in the actual tail. Within the reached component, for any target labelled edge, use the same shrinking argument on states of runs that have not yet traversed the edge. Strong connectivity gives a path to its source, then append its label. Each such forcing word occurs arbitrarily late. This proof includes a one-letter alphabet and parallel edges with equal endpoints.

Consequently the infinitely visited original automaton states are exactly the union of the visit sets on all labelled edges of the reached bottom component. The component may depend on the starting state and the actual tail. We never choose it by guessing.

## 4. Why existential truth needs only A

Simulate the prefix automaton with its absorbing success bit on the actual word. A hit certifies yes. In parallel use $A$ to enumerate genuine exclusion cutoffs for the finitely many exceptional types as in Section 1. No type is dropped before its certified cutoff has been passed.

At successive block boundaries beyond $T$, take the current state and the graph on the alphabet still allowed. If no success state is reachable, answer no. Equivalently, test whether any allowed continuation can set the success bit. This is sound because the future word only uses allowed letters. It includes a test for success inside a block through the absorbing bit.

If no hit ever occurs, eventually all disappearing exceptional letters have been excluded by the dovetailed searches. The graph then uses exactly $D$, without any need to recognize that stabilization time. By the finite graph fact the run reaches a closed component in which no success state can occur. Otherwise it would visit a success state. Now the negative test must succeed. Interleave the searches fairly with the simulation. Thus $E(P)\le_T A$.

## 5. Full truth and compilation

With $A\oplus B$, determine $D$ outright and compute a single valid cutoff for all disappearing exceptional letters by Section 1. For each formula put the automaton, cutoff, summaries and bottom-component acceptance table into an ordinary program. On any numerical inputs simulate $W$ and the input tracks to a pair boundary past both the cutoff and all marked bits. Then simulate the actual blocks until a bottom component is reached. This search always ends by the finite graph fact. Return its Muller verdict. No oracle is needed during this run. There is no claim of an effective time bound uniform in these presentations.

This proves the compiler upper bound, hence the upper bounds for $T$ and $S$. A compiler computes sentence truth by running its output with no inputs, or with an unused dummy argument. Together with Section 2 this proves the theorem.

The same proof works for a fixed base $b\ge 2$ with $P$ contained in the powers of $b$. Replace the numbers $2^{u_t},2^{v_t}$ and coefficients $2^d$ by $b^{u_t},b^{v_t},b^d$. Use parallel base-$b$ digit tracks and test for a single digit one with all other digits zero. The auxiliary exponent word is still binary and is unchanged. Conversion of a binary input to a fixed base takes polynomial time.

The distinction between two searches is essential. For an existential question either a success is witnessed or one eventually certifies that success is unreachable. For general acceptance, dropping a transition that will occur only finitely often can change the recurrent states. The second oracle tells us which transitions have this status.

## 6. Boundaries and checks

* Section 7 of [the fixed-query manuscript](../frontier/decision/v8/fixed-query-v8.tex) gives a general $0''$ compiler upper bound for computable structures in a finite effective language with every fixed relation decidable. Search for a simultaneously correct finite family of total deciders by checking their compositional semantics. The test on proposed programs is $\Pi^0_2$. This gives a Turing bound, with no automatic truth-table bound. Our construction addresses the possible variation **below** that ceiling.
* The displayed increasing enumeration of $P$ grows faster than every exponential in its rank, unlike the terms of a fixed constant-coefficient linear recurrence. The degree-pair construction uses the freedom to select powers by an algorithm. It does not settle a classification of recurrence ranges or the degree of the two full power predicates $2^{\mathbb N}$ and $3^{\mathbb N}$ supplied separately.
* A useful caution for that classification is that even the two-predicate problem can be phrased with one recurrence range. Set $f(2n)=2\cdot 2^n$ and $f(2n+1)=2\cdot 3^n+1$. The shift polynomial $(X^2-2)(X^2-3)(X^2-1)$ annihilates $f$ by restriction to the two parity classes. The two sets are recoverable by testing $P(2x)$ and $P(2x+1)$, and the reverse definition uses one existential variable and the two tags. This is an elementary reformulation. It supplies no new hardness proof.
* Run `python3 -I -S -B research/sparse-degree-pairs/check.py` from the repository root. The [checks](check.py) cover 119,420 cross-pair differences, 648 letter/certificate cases, 5,832 block comparisons, 3,234 labelled edges in bottom components, 19,683 finite-prefix tests with delayed exclusion and 204 instances of the tagged recurrence identity. They cannot establish infinite recurrence, decidability or degree lower bounds. The likely failure points to examine are the direction of certificate validity, the negative existential test, and the dependence of the second zero run on the first.
* No time bound on the generated query deciders is asserted. Membership time refers only to the constructed unary list predicate on a binary integer.

### Sources and status of the comparison

The proof uses the classical automata correspondences surveyed by Wolfgang Thomas in [Languages, Automata, and Logic](https://www.labri.fr/perso/anca/Logic/thomas96_handbook.pdf). The decidability of monadic theories of infinite words and the role of recurrence indicators have an extensive history. See Kuske, Liu and Moskvina, [Infinite and Bi-infinite Words with Decidable Monadic Theories](https://arxiv.org/abs/1712.03759), especially Section 3. Degrees of words, degrees of their theories and degrees of individual fragments are separate invariants.

The starting questions concern Hieronymi and Schulz, [A strong version of Cobham's theorem](https://arxiv.org/abs/2110.11858), and Karimov, Nieuwveld and Ouaknine, [Rich Sequences and Decidability of Arithmetic Theories](https://arxiv.org/abs/2609.20415). A preliminary web and arXiv search on 15 December 2026 covered degrees of monadic theories of computable words, recurrence indicators, existential diagrams and Presburger expansions with sparse predicates. The particular combination to compare is simultaneous realization of both fragments, the two coefficient tests, full theory and compiler cost with polynomial-time membership inside the powers of two. This search was not exhaustive. No priority claim is made.
