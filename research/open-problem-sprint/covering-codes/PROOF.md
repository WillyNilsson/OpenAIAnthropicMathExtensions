# Worst-case covering density tends to one for every fixed radius (proof candidate)

Written by ChatGPT (GPT-6.3 Astra) on 18 December 2026, reproduced as drafted. Unreviewed by a human expert.
See ../REVIEW.md for what was and was not checked. Comment 1 is conditional on a result of an
external manuscript; Comment 2 is the direct argument.

```text
── COMMENT 1 ──

THE SHORT PROOF FOR REVIEW
Hamming coverings at every length
18 December 2026 • Unreviewed AI-generated research draft

The binary question

Fix R ≥ 1 and let n grow through all positive integers. Write C(n,R) for the binomial coefficient “n choose R”. Is there a set of n-bit strings such that every string is at Hamming distance exactly R from some member, with size

    (1 + o(1)) · 2^n / C(n,R) ?

The proposed answer is yes. A fixed guess has C(n,R) strings at that distance, giving the lower bound. For “at most R”, replace C(n,R) by the sum of C(n,j) from j = 0 to R. The leading term is unchanged. Every word is covered. The o(1) describes the relative excess in the number of guesses.

This short derivation uses Theorem 6.1 of Jz-zzz123, Asymptotically Optimal Binary Linear Coverings. Theorem 6.1 prescribes which combinations of labels are allowed when summing columns. Its Section 8 identifies the question about arbitrary centers at all lengths. The longer note also gives a direct proof that does not take this theorem as an input.

1. Make one of the summands a target.

In a finite binary vector space G, suppose we have m columns and s targets. Positions are indexed, and values may repeat. Require every y in G to equal a target plus R columns from distinct column positions. All sums here are XOR.

Let Hx be the XOR of the columns at the 1 bits of x. Choose any shift w in G and take all x for which Hx belongs to the shifted target list T+w. For any input z represent Hz−w as a target plus R columns. Flip those R positions in z and the resulting word belongs to the chosen set. Average over w. For some w the set occupies at most s/|G| of all words, even if H misses part of G.

2. Obtain any desired ratio.

Put b = R+1. For a chosen real a > 0, apply Theorem 6.1 at weight b with trivial tags and two labels, “column” and “target”. Require exactly one target. Choose limiting proportions p and 1−p with

    (1−p)/p = R! / a^b.

The probability of an allowed ordered label tuple is P = b(1−p)p^R. Take redundancy r divisible by b. The cited theorem gives lists as in step 1 with D = 2^(r/b), |G| = D^b, m/(m+s) → p, and

    C(m+s,b) / D^b → 1/P.

Since P · C(m+s,b) is asymptotic to s · C(m,R), we get

    m/D → a, s/D → R! / a^R.

In particular, we can freeze one finite list as close as desired to those two ratios. D is a power of two.

3. Scale that finite list.

Let B be any power of two at least m+s. Give every position, including targets, a different field element α in the field of size B. Replace each value v by B entries with the same label, one for each field element λ, of the form

    (v, λ · (1, α, α², …, α^(b−1))).

The field has characteristic two. Its addition is binary vector addition in a basis. For every old representation the b different α values give an invertible Vandermonde matrix. By choosing the b values of λ we realize every possible suffix. This multiplies both counts by B and makes the group order (BD)^b.

4. Eliminate the gaps between good lengths.

Fix 0 < η < 1/4. Choose a finite grid on [1−η, 2] with spacing at most η/4 and both endpoints included. For each grid point a fix one list from step 2 with

    |m/D − a| < η/8, s/D ≤ R! / a^R + η.

For any requested n let U be the largest power of two ≤ n and x = n/U. Pick a grid point a between x−η and x−η/2. For every sufficiently large n, B = U/D is a power of two at least m+s for every list in this finite collection. Scale the chosen list using step 3.

Now Bm < n. Leave the last n−Bm bits free in every center. This preserves the relative size and the exact-distance guarantee. By step 1 the size of the cover, divided by the counting lower bound, is at most

    C(n,R) · Bs / U^b
    ≤ (x^R / R!) · (R! / a^R + η)
    ≤ 1 + O_R(η).

The estimate is uniform because 1 ≤ x < 2 and a ≥ 1−η. Let η tend to zero. This yields the limit along all lengths if the cited theorem holds.

Why “half” is literal

Set R = 2 and n = 2^k − 1. One ball contains V = 2^(2k−1) − 2^(k−1) + 1 words. For k ≥ 2, the largest power of two ≤ V is 2^(2k−2). A linear cover of codimension r needs 2^r ≤ V. The best possible linear size is exactly 2^(n−2k+2), achieved by two ordinary Hamming codes on separate blocks of 2^(k−1)−1 bits and one free bit. The ratio of the proposed unrestricted size to that optimum is (1 + o(1)) · 2^(2k−2)/V, which tends to 1/2.

Sources

Ben Green, 100 Open Problems, comments on Problem 40, pages 20–21.
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20

Jz-zzz123, Asymptotically Optimal Binary Linear Coverings, v1.0, 13 December 2026. The prescribed-label theorem and the question in Section 8.
https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L412
https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L601

Guillaume Baud (Norm90732), Lean source for the linear liminf result, hosted by Left to Solve.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green40.green_40.f_eq_one_for_all.lean

── COMMENT 2 ──

DIRECT PROOF OF THE BINARY CLAIM

This route does not use any theorem from the recent manuscripts. It adapts mathematical ideas from the prescribed-label paper, Baud’s proof, and a related projection construction for sparse rulers. It is a second derivation, with techniques in common. Independent review is still needed.

Here and below, O_R means that constants may depend on the fixed integer R. We keep b = R+1. Think of one target position alongside the R positions to flip. A “row” will be a particular value of the first part of the XOR sum.

A. Build lists covering almost all syndromes.

Choose a large power of two Q. For a primary length k so large that h = floor(log base Q of k) − 3 ≥ Q^(4b−1), set m = floor(k/Q^h). Thus Q³ ≤ m < Q⁴.

Let P be the largest power of two at most m · C(m,R) / Q. In particular P ≤ h. Put

    δ = Q^(−1/4),
    s = ceiling((1+δ)QP / C(m,R)),
    μ = s · C(m,R) / P.

Then m/2 ≤ s ≤ 2m for large Q. Also (1+δ)Q ≤ μ ≤ (1+δ)Q + 2Q/m. Varying the number of targets s compensates for rounding P to a power of two.

Take m column positions and s separate target positions. Sample a uniform independent g_i in a binary vector space G₀ of order P at each position. An edge is a set of R column positions and one target position.

For a fixed row y in G₀ let Z count edges whose entries sum to y. Two different edges have independent uniform sums. Condition on all entries except one position private to each of the two edges. Thus E[Z] = μ and Var(Z) ≤ μ. Chebyshev gives

    Pr[Z ≤ Q] ≤ μ/(μ−Q)² = O_R(Q^(−1/2)).

Only O_R(m^(2b−1)) pairs of edges share a position, so the expected number of intersecting pairs with both sums y is O_R(m^(2b−1)/P²) = O_R(Q²/m) = O_R(1/Q).

A good row has Q+1 pairwise disjoint edges summing to it. Markov’s inequality and averaging give a fixed assignment with bad fraction O_R(Q^(−1/2)). Select Q+1 such edges for each good row. Each selected edge occurs in only one row, since its sum is fixed.

B. Assign a plane to each good row.

Use the field F of order Q. Put V = F^(bh+1), also a binary vector space, and G = G₀ × V. Dimensions in this step are over F.

Assign each good row its own pair of coordinates of V. There is room since 2P ≤ bh+1. The Q+1 lines through 0 in that plane cover it. Assign those lines bijectively to the selected edges of that row. For each selected edge e let H_e be the hyperplane of vectors whose coordinate pair for its row lies on its assigned line. Other coordinates are free.

For each position i let U_i be the intersection of H_e over all selected edges containing i. If none contain it, take V. Because each row uses i at most once, dim U_i ≥ bh+1−P ≥ (b−1)h.

For each selected e the sum of the subspaces U_i for i in e equals H_e. To see this, work pair by pair. Each U_i is a Cartesian product over the pairs and remaining coordinates. In e’s own pair the summands all give its line. In another pair, one summand might be the entire plane or two different lines might occur. Either gives the plane. The only other possibility would put all b positions on the same assigned line in that other row. They would belong to a single other edge, also of size b, so the edges would be identical despite having different sums. Impossible.

C. Expand each position.

Independently choose uniform linear maps A_i from F^h to U_i by sampling their columns independently. Replace position i by Q^h indexed copies of the same type with values (g_i, A_i v), one per v in F^h.

For a selected edge e, sum the outputs A_i v_i over i in e. This is a linear map from dimension bh to H_e, also of dimension bh. It covers H_e if it is injective.

Fix a nonzero input tuple and let I be the positions with v_i nonzero. Its output is uniform in the sum of U_i over I, of dimension at least h|I|. For full support use step B, and for partial support use even one U_i. There are at most Q^(h|I|)/(Q−1) lines of tuples with this support. Whether a nonzero tuple maps to zero is constant on its line away from zero. A union bound over the lines, then supports, gives a failure probability at most (2^b−1)/(Q−1) for each selected edge.

Each failure costs at most 1/Q of that row since a hyperplane has that relative size. A good row has Q+1 selected edges. Counting bad rows at full cost, the expected fraction of G still missing a representation is O_R(Q^(−1/2)). Fix maps achieving that bound. The selected positions are distinct, even if some values coincide.

There are m Q^h ≤ k columns, s Q^h targets in the expanded list T, and |G| = P Q^(bh+1). Pad with zero columns to k. Let E be the remaining set of unrepresented syndromes. We have

    |E|/|G| = O_R(Q^(−1/2)),
    C(k,R) · |T|/|G| = 1 + O_R(Q^(−1/4)).

For the second line the left side, counting target repetitions, is (μ/Q) · C(k,R)/(Q^(Rh) C(m,R)). The last factor is 1 + O_R(1/m) by m ≤ k/Q^h < m+1.

D. Cover every exception.

Set θ = Q^(−1/(2b)), ℓ = floor(θ n), and k = n−ℓ. Take the construction above on the first k bits. On the last ℓ bits use a cheap cover D at distance exactly R with relative size at most (4R/ℓ)^R.

To build D, split ℓ bits as equally as possible into R blocks. For each block of length u make a parity-check map with columns including every vector in a binary space of order 2^floor(log₂ u), including zero. Its kernel occupies at most 2/u of the block. Every word reaches that kernel in exactly one flip, even at syndrome zero. The product of these kernels works, since u ≥ ℓ/(2R) for large ℓ.

Let H denote the primary check map. For a shift w in G use all centers with primary part x satisfying Hx−w in T and arbitrary last ℓ bits. In addition, for every x with Hx−w in E use all centers with that x and last ℓ bits in D.

This covers every word. When the primary syndrome has a representation, flip its R indicated primary bits. Otherwise keep the primary bits and change R reserve bits.

For a uniform w, Hx−w is uniform for each fixed x. The total expected size divided by the exact-distance lower bound is at most

    C(n,R) · ( |T|/|G| + (|E|/|G|) · |D|/2^ℓ )
    ≤ [C(n,R)/C(k,R)] · (1 + O_R(Q^(−1/4)))
      + O_R(Q^(−1/2) θ^(−R))
    = 1 + O_R(Q^(−1/(2b))).

This is a single average, so some shift achieves the combined bound. First hold Q fixed. Every sufficiently large n qualifies. Now send Q to infinity. This proves the claimed binary limit.

There is even a slow explicit rate. Choose Q to be the largest power of two at most (log₂ n)^(1/(4b)). Then log base Q of k is at least (Q^(4b)−1)/log₂ Q for large n, which suffices for the bound on h. The relative excess is O_R((log n)^(−1/(8b²))). This says little about practical lengths.

Related projection idea
https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/

Earlier bound for the limiting upper density
https://arxiv.org/abs/2605.19094
```
