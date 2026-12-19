# When a many-time observation is equivalent to finitely many one-time observations

Research extension, 15 December 2026. ChatGPT performed the mathematics under Willy Nilsson's direction. This separate written note uses the hypotheses of [the recurrence paper](clocks/clocks.tex). It is outside that paper's submission and has no independent verification.

The unary theory does not classify arbitrary many-time relations. A single predicate testing $m=n^2$ already defines multiplication. Here is an effective sufficient condition for the full unary classification to extend, and a converse for an important family of counterexamples.

## The criterion

Each new primitive has $k$ freely queryable nonnegative time arguments and a finite tuple of algebraic data variables. Its hidden inputs are tuples of linear recurrences, each depending on one of the clocks. Permit the same finite exponential tests as in the paper. Normalize every clock into a finite prefix and residue classes as there, and take their product. A clock frozen in the prefix is a constant on the resulting piece. Keep only the remaining clocks. On each piece this produces a constructible relation with fibers $S_g$ at points of
$$
 G=G_1\times\cdots\times G_k,\qquad
 G_i=\mathbb G_a\times\mathbb G_m^{r_i}.
$$
The orbit of the $i$th clock is $g_i(j)=(j,\lambda_{i1}^j,\ldots,\lambda_{ir_i}^j)$, Zariski dense by multiplicative independence within that clock. No independence across different clocks is needed. The product of their separately indexed orbits is dense by successive specialization.

For each axis $i$, compute the algebraic subgroup
$$
 H_i=\{h\in G_i:S_{g+\iota_i h}=S_g\text{ for generic }g\in G\}.
$$
Here $\iota_i$ is the inclusion in that factor. Apply the coefficient test in the paper in all product coordinates. The subgroup argument is unchanged. Check by field elimination whether
$$
 S_{g+\iota_i h}=S_g\qquad\text{for every }g\in G,\ h\in H_i. \tag{1}
$$
This is automatic when the equivalence relation $S_g=S_{g'}$ is Zariski closed in the parameter pair. In particular it holds for graph observations of regular maps to separated varieties, using any fixed definable encoding of their points. Condition (1) can also hold for nonclosed equivalence relations.

**Claim.** If (1) holds on all pieces and all axes, the whole system is effectively interdefinable with a finite family of unary observations obtained by freezing all but one clock at actual times. Consequently the decidability dichotomy and the definability inclusion invariant of the paper apply. For systems with no field arguments, constant fibers on each piece are forced by (1).

## Proof

Fix $i$. For a tuple $a$ of actual values of the other clocks, let $H_{i,a}$ be the generic stabilizer of the unary observation with those times frozen. These are computable closed subgroups of $G_i$. By (1),
$$
 H_i=\bigcap_a H_{i,a}.
$$
Indeed the forward inclusion follows immediately. For the reverse inclusion fix a member $h$ of every right-hand group. The set of other parameters where the equality holds generically in the $i$th factor is constructible, by the coefficient test. It contains the dense product of actual orbits. It therefore contains a dense open subset, and the fiber dimension inequality makes equality generic on the full product. Thus $h\in H_i$.

By Noetherianity a finite intersection already equals $H_i$. Enumerate actual tuples, testing the finite intersection for equality with the previously computed $H_i$ at every step. This terminates without knowing a bound for the required freezing times. A unary clock restricted to a given progression is definable by substitution with its affine reindexing. All these unary observations therefore belong to the original language.

For the converse, the finite-window decoder of the paper applied to the tuple of frozen observations recovers the orbit modulo $H_i$. More explicitly, on a sufficiently late tail a candidate $h_i\in G_i$ is required to match the actual answers for finitely many shifts by signed layer certificates. Every successful candidate is in the actual coset modulo $H_i$, and the actual parameter always succeeds. For earlier times one may instead specify that parameter directly, or translate back by the tail offset. Take such candidates for all axes separately and impose the constructible test $x\in S_{(h_1,\ldots,h_k)}$. The result agrees with the actual joint answer by (1), changing one coordinate at a time. This gives a definition in the frozen unary language. Reassemble the finitely many time pieces by Presburger conditions. If a primitive has no field arguments its generic fiber is constant, so every $H_i=G_i$ and (1) makes its answer constant on the entire piece.

## Two consequences and a failure mode

The joint graph $x=(2^n+3^m)^2$ gives the same definable relations as the two power graphs. For example subtract the answers at $m=1,0$ to get $4\cdot2^n+8$. Subtract at $n=1,0$ to get $2\cdot3^m+3$. The graph $x=(n-m)^2$ recovers integer time by taking a first difference in $n$. These conclusions use regular graphs, even though no separate output channel was assumed.

The test (1) is sufficient and can fail even in a decidable example. The predicate $n=m$ is already Presburger. All unary slices are finite and it fails (1), just like $m=n^2$. The latter defines multiplication by polarization. In fact no algorithm on unrestricted descriptions of arbitrary arity can decide whether the structure is interdefinable with its frozen unary slices. For an integer polynomial $P$ take the Boolean predicate
$$
 P(n_1,\ldots,n_s)=0\quad\land\quad m=j^2.
$$
Every unary slice is finite or constant, hence individually Presburger definable. With no nonnegative zero the full predicate is empty. With a zero it defines the square graph by fixing that tuple, so it cannot be definable even from all the unary slices combined. A decision procedure would contradict the Davis–Putnam–Robinson–Matiyasevich theorem. This obstruction uses variable arity. It does not settle the algorithmic question for arbitrary binary predicates.


## A fixed quartic family with finite proper slices

One can remove the dependence on growing arity in the last obstruction. In fact, for a single fixed arity, deciding whether **all** the frozen proper slices together suffice is impossible even if fixing **any one** time already leaves an effectively computable finite set. This statement concerns an algorithm whose input is the coefficients of the predicate. The predicate itself uses only the linear recurrence giving elapsed time and a polynomial equality.

Take a recursively enumerable, nonrecursive set $D\subseteq\mathbb N$. By the [Davis–Putnam–Robinson–Matiyasevich theorem](https://doi.org/10.1070/IM1971v005n01ABEH001004), membership $e\in D$ is equivalent to solvability of a fixed polynomial equation with parameter $e$ and nonnegative integer witnesses. Replace each witness by a sum of four integer squares. Introduce integer variables for intermediate values of its fixed arithmetic circuit. The resulting list $Q_a(e,y)=0$ consists of equations of degree at most two, and its length and number of variables are independent of $e$. Include two additional integer variables $y_j,y_m$ with the equation $y_m-y_j^2=0$. Write $d$ for the resulting number of integer variables. The new equation has no effect on solvability and allows every integer $y_j$ whenever a witness exists.

Use $d+1$ nonnegative time arguments $(u,x_1,\ldots,x_d)$. Define a single Boolean observation by the zero test

$$
 \left(u-\sum_{i=1}^{d}(x_i-u)^2\right)^2
 +\sum_a Q_a(e,x_1-u,\ldots,x_d-u)^2=0. \tag{2}
$$

The expression is quartic in the time arguments. It is evaluated on integers, where a sum of squares is zero exactly when every term is zero. Every solution of the circuit gives a solution of (2) by setting $u=\sum_i y_i^2$ and $x_i=u+y_i$, since $y_i^2\ge |y_i|$. Conversely, (2) recovers the circuit solution by differences.

On every solution $|x_i-u|\le\sqrt u$. If an $x_i$ is fixed to $N$, then $u\le 2N+2$ by $2\sqrt u\le u+1$. Fixing $u$ directly also bounds every remaining coordinate. Thus a single algorithm lists each proper slice by finite search. Each such slice is definable in Presburger arithmetic, and any first-order formula uses only finitely many of the slices.

If $e\notin D$, the observation is empty. If $e\in D$, the time formula asserting the existence of a tuple satisfying (2) together with $x_j=u+j$ and $x_m=u+m$ defines the entire square graph on nonnegative integers. Polarization defines multiplication, so the resulting theory is undecidable. In particular it cannot be interdefinable with its proper slices. In this fixed family the indices where the slices suffice are precisely the complement of $D$. They are not even recursively enumerable. No assertion about two free arguments follows.

This final strengthening was added after the draft review in REFEREE-ADDENDUM.md. It uses no height or transcendence hypothesis.
