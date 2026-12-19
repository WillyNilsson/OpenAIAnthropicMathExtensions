# A uniform polynomial bound for three restricted variables

Willy Nilsson directed the research. ChatGPT developed this proposed argument. The optimization below is a theoretical refinement of the [three-column table](three.md). The accompanying general compiler uses the simpler scan.

**Claim.** Given a binary integer $B\ge 2$, a system of integer linear equalities and inequalities with binary data, and at most three unknowns, each restricted to $U_B=\{nB^n:n\ge0\}$, feasibility is decidable in deterministic polynomial time in the full input length. There are no additional ordinary unknowns in this statement. More generally the running time for linear sign and congruence tests is polynomial in the binary input length and the *value* of their common modulus $q$.

## Bounding the table construction

Use the notation of the three-column proof. Sort the indices as $n+g+d,n+g,n$. The pair $(B^i,iB^i)$ modulo $q$ has preperiod $p$ and period $P$ with $p+P\le q^2$. Enumerate the first gap $d$ as before with $D=\max(p,\min\{u\ge1:B^u>2C\})$ and $0\le d<D+P$, where $C\ge1$ bounds all absolute coefficients. With $d$ fixed the sign tests become
$$
 \operatorname{sgn}\big((A(n+g)+H)B^g+cn\big).
$$
All transformed coefficients have polynomial bit length. In particular $A=aB^d+b$ and $H=aB^d d$ are easy to compute for the listed $d$. Residues always use the original rows.

Put $s=\max(1,p)$ and $N=\max(\{s\}\cup\{2|H|+1\text{ over all rows}\})$. The number $N$ can be large. We will not enumerate the integers up to it. Let $p_0,P_0$ be the preperiod and period of $B^i\bmod P$, so $p_0+P_0\le P$. Let $T$ be the bit length of $C$. Choose the least $G\ge\max(D,T+p_0)$ such that
$$
 B^G>C^2(N+P+1).
$$
Thus $G$ is polynomial in input length and $q$. For $g<G$, apply the fixed-gap affine scan. For $r$ rows it visits at most $s+(2r+1)P$ sample indices for each $g$. Their bit lengths are polynomial, since the finite interval boundaries are floors of ratios of the affine coefficients or their successors.

**Large gaps and large minima.** When $g\ge G$ and $n\ge N$, a nonzero $A$ gives $|A(n+g)+H|>n/2$ with the sign of $A$, which settles that row since $B^G>2C$. For $A=0$, positive roots are rational multiples of $B^g$ with denominators at most $C$. Their distances from zero and from distinct positive roots exceed $N+P+1$. The open intervals therefore contain every residue class above or at $N$. An integral endpoint has the form $(u B^T/v) B^{g-T}$ with $u/v$ reduced, so its residue modulo $P$ repeats after $P_0$ steps. As in the three-column proof, sample $G\le g<G+\operatorname{lcm}(P,P_0)$ and scan the affine signs only on $n\ge N$, starting the first interval at $N$. Every pattern in this region has unbounded minimum. There is no loop over the prefix $n<N$.

**Large gaps and small minima.** For $g\ge G$ and $n<N$, put $t=n+g$. Since $B^G>CN$, each sign is the sign of $At+H$, using the sign of $cn$ only in case of equality. Partition $t\ge G$ at the floors of the affine roots and their successors, so all signs of $At+H$ are fixed within each integer interval. For each bounded interval keep its last $P$ integers or all if shorter. With $t$ fixed we need
$$
 0\le n\le \min(N-1,t-G).
$$
Increasing $t$ in the same interval and residue class can only enlarge this range. The middle and top residues are unchanged since $t\ge p$. On the final ray take each residue class with a representative $t\ge G+N$, thereby allowing all $n<N$. In each range keep the individual $n<s$ and the last $P$ allowed integers with $n\ge s$, or all if fewer. These attain the maximum feasible $n$ per relevant residue and sign, including the zero case. This uses polynomially many operations on integers of polynomial bit length. Even if $t$ or $n$ is numerically huge, modular exponentiation suffices to obtain residues. No value $B^t$ is constructed in this region.

The scan enumerates realizable joint patterns only. No exponential list of formal sign assignments is needed. The number of representatives of the second gap in the large-minimum region is bounded by $P^2$, and the small-minimum region has at most $2r+1$ intervals in $t$. All arithmetic above thus has polynomial bit complexity in the stated parameters.

## From the table to feasibility

Build these tables for each nonempty subset of high coordinates. Smaller subsets use the same proof with absent leading terms zero and their gaps fixed to zero. For the original affine rows let $H_0\ge1$ bound the sum of absolute coefficients and absolute constant in every row. Choose a width $W$ by doubling from one until $2^W>H_0(1+3W)$. It is linear in the bit length of $H_0$ up to an absolute factor. Among four disjoint bands $(jW,(j+1)W]$ for $0\le j\le3$, one contains no index. At that cut each low row has magnitude less than $B^{(j+1)W}$, and the high contribution is a multiple of that power. Its nonzero sign prevails. Otherwise the low sign prevails. Residues add.

Enumerate low indices only through $jW$, using at most $(3W+1)^3$ tuples per cut and subset. Test the patterns whose cutoff exceeds $(j+1)W$. All low readings have polynomial bit length. This proves the claimed uniform bound, in particular for $q=1$. The cost of eliminating an arbitrary number of ordinary variables is outside this bound.
