# A witness proof of the one-jump upper bound

Let $U=2^{\mathbb N}\cup3^{\mathbb N}$. Size counts in this note are bounds for existence, with no practical time bound implied. The principal statement is [Extensions.Exact.two_powers](unified/Extensions/Exact.lean). The file [Extensions.OneJump.degree_of_gap](lean/Extensions/OneJump.lean) isolates its number-theoretic input in the older toolchain.

## 1. Why a nonuniform bound suffices

Use the repository's natural-number codes for formulas and assignments. The assignment $x$ is a stack of pairs. Pushing $y$ gives $\langle y,x\rangle$. Let

$$
T_0(x)=x,\qquad T_{k+1}(x)=(T_k(x)+1)^2+3^{T_k(x)}.
$$

The main model-theoretic assertion is that for each fixed formula $d$ some $k$ works on **every** assignment,

$$
(\exists y\; U\models d[\langle y,x\rangle])
\quad\Longrightarrow\quad
(\exists y\le T_k(x)\; U\models d[\langle y,x\rangle]).
$$

Here $U\models$ abbreviates satisfaction in the expansion of additive arithmetic by $U$. The proof will choose finite sets of types by maximality. It need not compute them from $d$.

For a proposed height $k$, evaluate every existential quantifier by search up to $T_k(x)$ on the stack at that node. Define $R_k(n,j,x)$ with a depth counter $n$, returning false at depth zero. Every child code is strictly smaller than its parent. We use $n>j$. Even a bad height yields a total computable evaluation. [BoundedEval.run_c](lean/Extensions/BoundedEval.lean) proves this by constructing finite tables. For a table key $a=\langle j,x\rangle$, every child key is at most $\langle a,\langle T_k(a),a\rangle\rangle$. Iterating this bound $n$ times suffices. Atomic membership in $U$ is decidable by bounded search.

On input $z$, ask the halting oracle whether a search finds **any** $n\le z$, $d<n$, $x,y$ such that

* $R_k(n,d,\langle y,x\rangle)$ is true, and
* $R_k(n,d,\langle w,x\rangle)$ is false for every $w\le T_k(x)$.

If no such example exists, induction on $n$ gives correctness for all $j<n\le z+1$. The existential step applies the induction hypothesis to an arbitrary witness, then the negative oracle reply to obtain a bounded witness. Conversely, choose a common height for the finitely many codes through $z$. Induction now gives correctness using the mathematical bounds, hence absence of counterexamples. The search for the first successful $k$ therefore terminates in $0'$. Specialize the ordinary evaluator to $z,k$ and depth $z+1$. Only the selection of its code uses the oracle. See [Select](lean/Extensions/Select.lean). This search is adaptive.

## 2. Arithmetic of a translated tail

[Logarithms.gap](unified/Extensions/Logarithms.lean) applies [Matveev.matveev_rat'](https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Consequences.lean) to $(2,3,x/y)$ and exponents $(m,-n,1)$. For $m,n\le 2^s$ and $1\le x,y\le 2^l$, the height of the last rational is at most $l\log 2$ and the largest exponent magnitude including 1 is at most $2^s$. After absorbing fixed factors into one natural number $C$, distinct products satisfy

$$
y3^n \le |x2^m-y3^n|\,2^{C(l+1)(s+1)}.
$$

The exponent 1 is important even when both varying exponents are zero. No independence hypothesis on the three rationals is needed.

Write $A,B$ for signed sums of binary and ternary powers of total absolute coefficient weight at most $k$. Put $V=|B|$, $D=|A+B|$ and $p_k(s)=((C+8)(s+1))^{k+1}$. Write $b(x)$ for binary length, including $b(0)=0$. [Peel.sparse](lean/Extensions/Peel.lean) proves

$$
 b(V)+k+1\le2^s \quad\Longrightarrow\quad V\le(D+1)2^{p_k(s)}.
$$

For the step from $k$ to $k+1$, assume failure. If a signed unit has magnitude less than $V/2^{p_k(s)+2}$, remove one copy. The weight drops by one. The new $V$ changes by at most that magnitude, so its binary length grows by at most one. This keeps the same $s$ valid. Applying the inductive bound to the shortened sum contradicts failure. Otherwise each subtotal is divisible by the first power of its base at or above the threshold. On division the two positive magnitudes have cofactors at most $2^{p_k(s)+3}$, since $|A|\le D+V$. If the magnitudes agree, coprimality forces the binary divisor to divide the ternary cofactor and bounds $V$. If they differ, the rational estimate applies. Both costs fit $p_{k+1}(s)$.

Taking lengths twice absorbs the appearance of $V$ in $s$. [BitBudget.loss](lean/Extensions/BitBudget.lean) obtains a monotone factor $L$ with $V\le DL(D)$ once both starting exponents exceed a fixed threshold. When $D=0$, the preceding bound makes $V$ bounded independently of the exponents and divisibility forces $V=0$. [Nested](lean/Extensions/Nested.lean) checks, using integer lengths throughout, that for fixed $a,d$ and all sufficiently large $N$,

$$
6(d+1)L\bigl(d+2dL(d2^h)\bigr)\le N\qquad (h\le aN+1).
$$

## 3. Regular cuts and returns

Choose $K\ge2$ large enough for the fixed formula. Take a positive common modulus $m$ for all divisibility atoms. Choose a common threshold $T$ for the arithmetic estimate and eventual periodicity of both power sequences modulo $m$, with common period $P$. A cut $s=(s_1,s_2)$ starts the two tails at exponents $T+s_1,T+s_2$. A tuple in a tail consists of base choices and offsets. For a signed row of cost at most $K$ (each coefficient $a$ costs $1+|a|$), record the pair $z=(A,B)$ of subtotals at starting exponents $T,T$. Its actual sum at the cut is

$$
 v_s(z)=2^{s_1}A+3^{s_2}B.
$$

Put $u=2^{2T+2}$, $S_s=u2^{s_1}$, $d_0=(K+2)u$ and $H=d_0+2d_0 L(d_0)$. A cut is **regular** if $3^{T+s_2}<S_s$ and every pair of weight at most $K$ with $|v_s(z)|\le(K+2)S_s$ satisfies $|A|+|B|\le H$. Zero is regular by the loss estimate. Powers preceding either tail have size at most $S_s$.

A near return of accuracy parameter $d$ has shifts $(h,l)$ divisible by $P$, with $X=2^h,Y=3^l$, $X\le2Y$, $|X-Y|\le X$ and

$$
3(d+1)|Y-X|L\bigl(d+2dL(dX)\bigr)<X .
$$

Increasing $d$ only strengthens this condition. It preserves signs of signed sums with original magnitude at most $d$. Regularity also persists under sufficiently accurate returns. For the latter, a small translated sum has ternary subtotal bounded by the loss estimate **at the translated scale**. Pulling back bounds the original sum, allowing a second use of the loss estimate. A comparison at the separating threshold $d_0 2^{s_1}+1/3$ cannot change sides. The strict comparison of the two tail scales is itself a signed row of weight two. See [Anchors.regular_open](lean/Extensions/Anchors.lean) and [Transport.compare](lean/Extensions/Transport.lean).

A set of cuts is persistent if at each of its members all sufficiently accurate returns remain in the set. [Approximation.simultaneousBound](lean/Extensions/Approximation.lean) and [Colours.returns](lean/Extensions/Representatives.lean) give, from any member of a persistent set, another member with both coordinates beyond $x$ and at most $T_k(x)$ for some fixed $k$. Integer pigeonholing gives $h$ bounded by a fixed multiple of $1+2^{2x+1}$ plus a fixed constant. Comparability of $X,Y$ bounds $l$ as well.

## 4. Finite descriptions and their composition

The rank-zero description of a tuple records the residues of its powers, and for each row of cost at most $K$, the sign including zero and the exact pair $z$ if $|A|+|B|\le H$. Otherwise it records an outside flag. At rank $n+1$ retain rank zero and the **set** of rank-$n$ descriptions of one-point extensions. [Colours](lean/Extensions/Colours.lean) proves finiteness for every finite tuple length and rank.

[Splice](lean/Extensions/Splice.lean) proves the following composition rule. Start at $s$ and pick an inner cut $r=s+b$ so far out that $HS_s\le S_r$. Suppose that $s,r$ and their translates by a common near return are regular. Ask for accuracy parameter $(K+H)S_r$. When the inner tuples have matching rank-$n$ descriptions, the corresponding outer tuples also match if their points below the inner cut are copied at the same offsets and their higher points come from the matching inner tuples.

For an atomic row the low part has magnitude at most $KS_r$. If the high pair is inside the box on either side, the two inner pairs agree exactly. So do the normalized outer pairs. The whole original magnitude is at most $(K+H)S_r$, so the return preserves its sign. If the high pair is outside on both sides, regularity forces the high sums to dominate the low part on each side. Their signs agree and each combined magnitude exceeds its inner scale. Neither outer pair can lie in the box. Residues agree by periodicity. At positive rank an extra low point is copied and an extra high point is matched using the extension sets, in either direction.

## 5. Choosing representatives without computing their types

Inductively maintain a nonempty persistent set $W$ of regular cuts with common rank-$n$ description of the empty tuple. At zero take all regular cuts. For a fixed finite tuple at $s\in W$, take a far inner cut $r\in W$ beyond all tuple offsets. Persistence keeps both cuts in $W$ after sufficiently accurate returns. Composition, using the inner **empty** tuples, makes the fixed tuple's rank-$n$ description locally constant under these returns.

Choose a cut where the set of one-point rank-$n$ descriptions is maximal under inclusion among cuts of $W$. Choose one representative offset and base per realized description. Restrict $W$ to cuts where those representatives still have the same descriptions. This subset contains the chosen cut and is persistent by local constancy and finiteness. Maximality excludes any extra descriptions there. This gives the common rank-$(n+1)$ description of the empty tuple and bounds the offsets of all one-point representatives throughout the subset. This is [Colours.refine_patch](lean/Extensions/Representatives.lean).

For an input bound $x$, take a cut in this subset beyond $x$ with the elementary coordinate bound from §3. Every existential index witness is either already low or replaceable by a bounded representative. [TailGame.preserve](lean/Extensions/TailGame.lean) verifies this on the actual index formulas. Bound the total numerical and low contribution by $KS_s$. In the box the matched high sums agree exactly. Outside it their signs agree and dominate the low contribution. Divisibility follows from residues. A quantified index extends the matching in either direction. A low choice can use a dummy high point to decrease the available rank. It is the **value of the power** that is bounded in [index_bound](lean/Extensions/IndexBound.lean).

## 6. Back to numerical variables

[FixedQuery.Eliminate](../frontier/decision/lean/FixedQuery/Eliminate.lean) replaces a numerical existential by finitely many trials up to the period and trials obtained from comparisons throughout the body. Under an index binder the trial search itself has an existential index. Apply the preceding bound to that actual search formula, then apply induction with the larger input bound. In a comparison trial the denominator is positive and the numerator is a fixed linear term evaluated at bounded arguments. Its absolute value bounds the candidate. A conjunction offers a choice of two searches, and negation keeps the search through its body. These operations are closed under increasing the fixed tower height.

[Witness](lean/Extensions/Witness.lean) proves the bound for coded formulas using the existing stack translation. Every entry of a stack coded by $x$ is at most $x$. This completes the missing assertion of §1. The earlier uniform halting reduction supplies the reverse inequality. The primitive recursive translations between the pooled and named languages preserve every assignment. The stronger truth-table upper bound would need a further argument.
