# A finite obstruction to nongeneric exponential points

**Scope and credit.** ChatGPT developed this written argument under Willy Nilsson's direction. It assumes the complex Schanuel inequality as stated in the [OpenAI release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean). Neither the transfer nor the analytic density input has been formally checked here.

## From density to genericity

Let $K=\overline{\mathbb Q}$ and let $V\subseteq\mathbb C^n\times(\mathbb C^*)^n$ be an irreducible $n$-dimensional variety defined over $K$. Write its coordinates as $(x,y)$. Assume that the torus projection is dominant and no nonzero integral linear form in $x$ is constant on $V$. Assume
$$
 \operatorname{trdeg}_{K}K(z,\exp z)\ \ge\ \dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{z_1,\ldots,z_n\}.
$$

**Claim.** There is an explicit proper closed subset of the torus containing the images of every nongeneric exponential point of $V$ over $K$. It is a denominator locus and finitely many monomial collisions. If the exponential points are Zariski dense, then for every finitely generated field $B\subseteq\mathbb C$ there are Zariski densely many exponential points of transcendence degree $n$ over $KB$.

**Proof.** Let $E=K(V)$, finite over $K(y)$ by dominance and dimension. In a fixed basis let $A_i(y)$ represent multiplication by $x_i$, and take a common nonzero Laurent denominator $D(y)$ for their entries. For an integer vector $m\ne0$ form
$$
 P_m(y)=\det\Big(\sum_i m_iD(y)A_i(y)\Big).
$$
It is nonzero since multiplication by $m\cdot x$ is invertible in $E$. Each support lies in the same finite set $S$, obtained by expanding the determinant with indeterminates in place of $m_i$. Cayley–Hamilton gives a polynomial identity on $V$ with variable $D(y)m\cdot x$ and constant term $\pm P_m(y)$. The identity holds everywhere by density from the function field. In particular $m\cdot x=0$ forces $P_m(y)=0$. The individual characteristic polynomials likewise show that $x$ is algebraic over $K(y)$ at every point with $D(y)\ne0$.

Now let $(z,y)=(z,\exp z)\in V$ with $D(y)\ne0$. Let $k$ be the rational rank of $z$. The lattice $\Lambda=\{m\in\mathbb Z^n:m\cdot z=0\}$ is saturated of rank $n-k$. Thus $y$ lies on the connected $k$-dimensional subtorus $H$ cut out by $y^m=1$ for $m\in\Lambda$. Schanuel and algebraicity force $\operatorname{trdeg}_K K(y)=k$, so $y$ is generic on $H$. If $k<n$, take $0\ne m\in\Lambda$. Then $P_m$ vanishes identically on $H$. Distinct characters of a torus are linearly independent. Consequently two distinct exponents $a,b\in S$ restrict to the same character on $H$. In particular $y^a=y^b$. This proves the claimed obstruction
$$
 \{D=0\}\ \cup\ \bigcup_{a\ne b\in S}\{y^{a-b}=1\}.
$$
Every piece is proper. Outside it $k=n$, so the exponential point is generic on $V$ over $K$.

For a prescribed nonempty Zariski open subset $U\subseteq V$, take $N>\operatorname{trdeg}_K KB$. Apply the obstruction to $V^N$. Freeness persists by varying one block at a time, and products of dense sets are dense. Thus one can choose $N$ exponential points in $U$ jointly of transcendence degree $nN$ over $K$. If each had degree at most $n-1$ over $KB$, their joint degree over $K$ would be at most $\operatorname{trdeg}_K KB+N(n-1)<nN$. This proves the last assertion. The same argument applies to a dense set of solutions required to escape any given ball.

## Explicit moving-fiber instance

For the quadric in *Exponential points on moving torus fibers*, put $a=y_1+y_2+y_3$, $b=y_1+2y_2+3y_3$. Then $x=(a,b,c)$ with $c^2=1-a^2-b^2$. The quadratic norm gives
$$
 (m_1a+m_2b)^2-m_3^2(1-a^2-b^2).
$$
It is nonzero for every nonzero $m$, by its constant term when $m_3\ne0$ and independence of the two linear forms otherwise. No denominator is needed. A solution for which the seven numbers
$$
 1,\ y_1^2,\ y_2^2,\ y_3^2,\ y_1y_2,\ y_1y_3,\ y_2y_3
$$
are pairwise distinct therefore has algebraically independent exponential coordinates. Existence of such solutions follows **if** the moving-fiber density argument holds. The arithmetic implication for any such solution is independent of that existence argument.

## Overlap and limits

D'Aquino, Fornasiero and Terzo, [A weak version of the strong exponential closure](https://doi.org/10.1007/s11856-021-2141-1), [preprint, Theorem 4.1 and Remark 4.2](https://arxiv.org/abs/1909.10241), already derive genericity under Schanuel for varieties with both projections dominant and use finitely many exceptional tori. The proposed refinement here uses a determinant with bounded support, requires dominance only on the multiplicative side, and takes density as a separate input. It applies to the quadric, whose additive projection has dimension two rather than three. For broader work see Martin Bays, [SEAC from EAC modulo Schanuel](https://arxiv.org/abs/2610.27963). No priority claim is made. The argument does not prove density by itself, treat general coefficient fields of definition, or resolve unrestricted strong exponential-algebraic closedness.
