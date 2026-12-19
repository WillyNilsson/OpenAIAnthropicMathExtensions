# Computing the exact table with three restricted columns

Willy Nilsson directed the research. ChatGPT developed and tested this proposed proof. The code in [three.py](three.py) uses the same table interface as the two-column algorithm. This extension has no independent human review or machine proof.

**Claim.** For any fixed integer base $B\ge 2$, write $A_n=nB^n$. Given finitely many integer linear forms on three restricted columns and a modulus $q\ge1$, one can compute every joint sign and residue pattern of the forms at $(A_i,A_j,A_k)$, together with the supremum of $\min(i,j,k)$ for each pattern. A missing pattern has cutoff $-1$. The marker `None` records infinity.

Consequently the finite-table compiler for varying right-hand sides extends to three restricted columns and arbitrarily many ordinary columns. The polynomial running time concerns target queries after the template is fixed. Preprocessing may be very large.

## Two gaps

Try all permutations of the columns, representing the three indices in decreasing order as $n+g+d,n+g,n$, with $n,g,d\ge0$. This includes ties. Put $C=\max(1,\max |a|)$ over all matrix entries. Let $p,P$ be the preperiod and period of $(B^i,A_i)\bmod q$, computed by iterating the finite-state map $(x,y)\mapsto(Bx,B(x+y))$ modulo $q$. Put $s=\max(1,p)$.

Choose $D\ge\max(1,p)$ with $B^D>2C$. For $d\ge D$ the sign of a row $(a,b,c)$ with $a\ne0$ equals the sign of $a$. Indeed the first term has magnitude at least $B^{n+g+d}(n+g+d)$ and the sum of the other magnitudes is at most $2CB^{n+g}(n+g)$. When $a=0$ the row is independent of $d$. Thus $0\le d<D+P$ suffices for signs and residues while preserving $n$.

Fix one such $d$. After dividing by $B^n$, each row has the sign of
$$
 F(n,g)=\bigl(A(n+g)+H\bigr) B^g + c n,\qquad
 A=aB^d+b,\quad H=aB^d d.
$$
For a row already dominated by its first term one can use $(A,H,c)=(0,\operatorname{sgn} a,0)$ for signs. Compute residues from the original rows throughout.

**Fixed gaps.** For each fixed $g$, every $F$ is affine in $n$. Keep $0\le n<s$ individually. Partition the rest of the nonnegative integers at the floor of every nonconstant affine root and its successor. Each sign is constant on every resulting integer interval. On a bounded interval take its last $P$ integers or all if shorter. These yield the maximum $n$ for every residue present in that interval. On the final ray take one full period and mark the resulting patterns unbounded.

## The exceptional cancellation

Choose $G\ge D$ so that whenever $AH<0$ one has $|A|G>|H|$. For $g\ge G$ and $A\ne0$, the bracket in $F$ has the sign of $A$ and magnitude at least $n+1$, so $F$ has the same sign. The only possible positive roots left are
$$
 n=\frac{-H}{c}B^g,\qquad A=0,\quad Hc<0.
$$
In lowest terms the positive fractions $u/v=-H/c$ have $v\le C$. Distinct ones differ by at least $1/C^2$, and each is at least $1/C$. A zero root is handled by keeping $n=0$ separate.

Let $T$ be the bit length of $C$, and compute the preperiod $p_0$ and period $P_0$ of $B^i\bmod P$ (also when $P=1$). If there are positive roots, enlarge $G$ so that
$$
 G\ge T+p_0,\qquad B^G>C^2(s+P+1).
$$
For $g\ge G$ these roots are distinct in the same order, after merging equal fractions. Each interval strictly between adjacent roots, including the first after zero, contains all residues modulo $P$ among integers $n\ge s$. On the ray after the last root all residues also occur.

For an endpoint $uB^g/v$ to be an integer one needs $v\mid B^g$. Every prime exponent of $v$ is at most $T$. Thus $v$ either never divides a power of $B$ or already divides $B^T$. In the latter case the endpoint equals $(uB^T/v) B^{g-T}$, so its residue modulo $P$ repeats with period $P_0$ from $G$ onward. This is the reason for a second period in the algorithm.

## Finite enumeration and exact cutoffs

Use the fixed-gap procedure for $0\le g<G$. For $g\ge G$ take representatives $G\le g<G+\operatorname{lcm}(P,P_0)$, using just $P$ representatives when no positive roots exist. For each representative apply the same procedure with one change. Every pattern seen at $n\ge s$ now receives the infinity marker.

To see why, first hold $n<s$ fixed. These indices lie below every positive root. Their signs stay fixed as $g$ advances by the chosen period, and all their residues repeat because $g\ge p$. They retain their finite values unless the same pattern appears elsewhere with a larger cutoff. For $n\ge s$, consider an open interval between successive positive roots, also allowing the initial and final intervals. Each sign is fixed throughout that interval for every gap in the progression. The length tends to infinity or the interval is already unbounded. Thus every residue class of $n$ occurs with arbitrarily large $n$. An integer root itself grows without bound, with its residue class fixed on the progression. In all cases the three original indices are beyond the preperiod, so the residues of all forms depend only on $n,g,d$ modulo $P$. This proves both that every infinity marker has unbounded witnesses and that no large-gap pattern was missed.

The same scan works for one or two columns by padding the leading coefficients with zeros and setting the missing gaps to zero. The scanned minimum remains the same. In the mixed problem ordinary variables are first removed by effective Presburger elimination. The empty-band argument of the companion paper uses exactly these tables on each subset of high coordinates.

## A test that probes the exceptional case

Force $h=m+1$ by $B A_m<A_h<2B A_m$ with $A_m>0$. Require $A_m>A_n>0$ and $A_h-B A_m-c A_n=0$ for an integer $c>0$. Setting $g=m-n$ gives $c n=B^{g+1}$. A denominator sharing unsupported primes with $B$ excludes any such solution. A supported denominator gives an infinite sequence of exact endpoints. This family tests the distinction between an open interval and an isolated integer endpoint in the table.

## Using the compiler

Run `python3 -B three_checks.py` from the directory containing [front.py](front.py), [three.py](three.py) and [three_checks.py](three_checks.py). Use Python 3.10 or later. The same tests run with `python3 -B -O three_checks.py`.

```python
from front import solver

B = 16
M = [
    [1, -B, -1, 0, 0, 0],
    [-1, 2*B, 0, -1, 0, 0],
    [0, 1, -1, 0, -1, 0],
    [0, 0, 1, 0, 0, -1],
]
accepts = solver(M, [0, 1, 2], B)
print(accepts([0, 1, 1, 2**1000]))  # True
```

This example uses $c=1$ above. The first three unknowns are $A_h,A_m,A_n$, the remaining ones are ordinary slacks. Every positive target $t$ in the last row can be reached since $n=B^{g+1}$ gives $A_n\ge t$ for sufficiently large $g$.

The front end eliminates ordinary variables from the right. A pair of opposite inequalities determines a variable directly when its coefficient is nonzero. Otherwise take a least witness $y\ge0$ and let $L$ be the least common multiple of the divisibility moduli. Either $y<L$, or lowering $y$ by $L$ violates some row $ay+R\ge0$ with $a>0$. Hence $ay+R$ lies in $[0,aL)$ in that case. Try the resulting candidate values as fractions and require integral nonnegative quotients. These tests are reversible by substitution.

Two safe optimizations reduce query time. An original equation whose coefficients have one sign bounds every variable with a nonzero coefficient in that equation by the absolute target. Include the maximum absolute target in the separation bound $H$, so none of these bounded variables can be high. For each low tuple, choose the least $j$ placing every low index at most $jD$, with $D$ here the empty-band width. Any pattern available above a later cut is already available above this one. The implementation doubles $D$ from one until $2^D>H(1+kD)$ for $k$ restricted columns. This still gives $D=O(\log(2H))$ when $k$ is fixed.
