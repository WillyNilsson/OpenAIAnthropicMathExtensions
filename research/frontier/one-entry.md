# Universal computation by varying one matrix entry

Willy Nilsson directed this work. ChatGPT developed the proof on 15 December 2026. The [second edition](https://certxiv.org/abs/certxiv:2612.00109v2) incorporates this result as Theorem 7.5 on page 16. It strengthens [Theorem 7.4](time/time.tex) in [certXiv 2612.00109v1](https://certxiv.org/abs/certxiv:2612.00109v1). Another AI reviewer checked the reduction. This corollary has no independent human review or machine verification.

Fix an integer $B\ge 2$, put $A_m=mB^m$, and put $U_B=\{A_m:m\in\mathbb N\}$, including zero. Consider linear systems over the natural numbers with the extra requirement that some specified variables belong to $U_B$. Other variables range over all natural numbers.

**Theorem.** For every computably enumerable $W\subseteq\mathbb N$ there are a fixed integer matrix $M$, a fixed integer vector $c$, a fixed subset $S$ of the columns and fixed indices $r,s$ with $M_{rs}=0$ such that, for every natural number $z$,
$$
 \exists x\in\mathbb N^d\quad (M+z e_r e_s^T)x=c,\qquad x_j\in U_B\quad (j\in S)
 \quad\Longleftrightarrow\quad z\in\{B^t:t\in W\}.
$$
Here the membership conditions are inside the existential quantifier. One may require every entry of $M$ to belong to $\{-1,0,1\}$ and every entry of $c$ to belong to $\{0,1\}$. In particular, take $W$ to be the halting set in a fixed effective enumeration. There is then one fixed system, with one varying coefficient, for which feasibility is computably enumerable complete under computable many-one reductions. The assertion includes the promise that the input coefficient is a power of two when $B=2$.

## Proof

By the [Davis–Putnam–Robinson–Matiyasevich theorem](https://doi.org/10.1070/IM1971v005n01ABEH001004), choose a fixed polynomial $p$ such that
$$
 t\in W\quad\Longleftrightarrow\quad\exists u\in\mathbb N^h\quad p(t,u)=0.
$$
Write this as a fixed arithmetic system over $\mathbb N$ using numerals, sums and products, by moving negative monomials to the other side. Include the input $t$ as a named unknown even if it is unused.

Apply the positive existential construction of Section 7 of the paper. We recall exactly the properties of that reduction used here.

* Each solution is representable by an anchor $N$, with slots for the distinct values of the variables in increasing order, including zero. The offsets are $0=a_0<\cdots<a_{k-1}$. The anchor reading $A_N$ is a sum of $k$ distinct powers of $B$. Ordered increasingly, its summands satisfy $P_i=B^{N+D+a_i}$ for some $D\ge0$. Conversely every successful assignment of the constructed tests recovers a genuine solution with those offsets.
* In each branch the slot $i$ holding $t$ is fixed, possibly $i=0$. Keep the variables $A_N,P_0,\ldots,P_{k-1}$, the tests $A_N\in U_B$ and $A_N\ge1$, and the explicit equation $A_N=\sum_j P_j$. These requirements always hold on a valid anchor. The input therefore appears as the ratio $P_i/P_0=B^t$ on every solution.
* For clarity, the positive form uses $T_m=B^m$ as a position. The pair $(T_m,A_m)$ is recognized by the origin case or the positive tests $A\in U_B$, $0<T\le A$, $B(A+T)\in U_B$. On the interval $T_N\le T_m\le P_0$ greedy digit tests give the residual $R(m)=(m-N)B^m$ and translation by any chosen offset. For $a\ge3$ the return equation at some $m$ forces $b/a\equiv 2a\pmod{B^a-1}$ with a positive integral quotient. The further bound $R(N+b)<3T_{N+b+a}$ forces $b=2a^2$. The full argument including existence of all the required positions is in Theorem 7.4. No minimization over an unknown range is used here.

Distribute the finitely many disjunctions. The polynomial and the number of slots were fixed before $z$ was supplied, so this gives a fixed finite list of branches. If the list is empty, the desired empty parameter set is given by the contradictory row $0=1$ alongside a row containing the free coefficient. Otherwise introduce fresh variables for predicate arguments. Convert strict inequalities to weak ones using $1$, then introduce nonnegative slack variables. Each branch is now a conjunction of linear equations and positive membership tests. Denote the retained anchor, first summand and input summand in branch $j$ by $H_j,L_j,R_j$, respectively. If the two summands refer to the same slot, we may use the same variable.

We next combine the branches without allowing unused ones to change the ratio. Introduce selectors $s_j\in\mathbb N$ with $\sum_j s_j=1$. In branch $j$ replace every constant term $c'$ by $c's_j$. In particular $H_j\ge1$ has become $H_j=s_j+v_j$ with nonnegative slack $v_j$. Keep membership tests positive. Every inactive branch admits the identically zero assignment, since $0\in U_B$. The active branch satisfies the original equations.

Inactivity alone need not force zero. To ensure it for the summands, place the $H_j$ at the leaves of a fixed binary tree and require each internal variable to be the sum of its children and to belong to $U_B$. For $m\ge1$,
$$
 A_{m+1}=B(1+1/m)A_m>2A_m .
$$
Thus the sum of two positive members of $U_B$ lies strictly between the larger member and its successor. At most one child can be positive. Induction shows that at most one leaf can be positive. Since the selected leaf is positive, every other $H_j$ is zero. Its unchanged anchor-sum equation and nonnegativity force all its summands to vanish, including $L_j$ and $R_j$.

Introduce two fresh variables $y=\sum_j L_j$ and $w=\sum_j R_j$ and one final row
$$
 z y-w=0.
$$
Only this row uses $z$, and only as the coefficient of $y$. The selected branch has $y>0$ and $w/y=B^t$ for a solution of $p(t,u)=0$. Conversely any such solution supplies its branch, with all inactive branches zero and internal variables equal to their subtree sums. This proves both implications, including rejection of $z=0$ and of every nonpower.

Finally split each fixed integer coefficient into a sum of signed copies of a variable and impose equality of each copy to the original by separate rows. After homogenization the only necessary nonzero right-hand side is the selector sum $1$. This gives the stated matrix form. Feasibility is computably enumerable by enumerating tuples and testing membership in $U_B$ by increasing search up to the proposed value. The map $t\mapsto B^t$ gives the many-one lower bound for a complete $W$. This concludes the proof.

## What this says about the original language

The coefficient $z$ is external input to a family of linear systems. Turning it into a quantified variable in the last row would require the product $zy$. The result therefore does not define multiplication in the fixed additive structure. The polylogarithmic boundary estimate of Section 7 still applies. The construction proves existence of a fixed finite matrix by a reduction, without optimizing its dimensions or listing the entries for a particular universal machine.
