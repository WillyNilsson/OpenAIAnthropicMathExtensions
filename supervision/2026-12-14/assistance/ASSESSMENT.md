# Focused supervisor assessment: exact assisted fidelity and equal cut spectra

## Scope and verdict

Inspected source: `WillyNilsson/OpenAIAnthropicMathExtensions` at
`eb1facf817a080494f8f3664497a9b78714f9cf0`, `notes/assistance.tex`, together
with `reviews/assistance.md` and the formal-scope registry. No research
repository files were changed.

This focused review found no mathematical defect in Theorem `pairlaw`, its
full-row product corollary `fullproduct`, or the three-state example
`samegraph`. An independent exact finite check supports the classical
optimization claims. This is a separate AI inspection and computation,
not independent human review, a Lean proof, or a full audit of the manuscript.

The reading record explicitly says these additions came after its reviewed
revision (`reviews/assistance.md`, final subsection). This check therefore
addresses material outside those earlier reports.

## Claims checked

For the state

\[
|\psi(p)\rangle=\sum_{ij}\sqrt{p_{ij}}|i\rangle_A|j\rangle_B|ij\rangle_C,
\]

Theorem `pairlaw` (source lines 477-553) asserts two distinct exact quantities:

\[
P_K=\min_{|I|+|J|<K}\frac{Kp(I^c\times J^c)}{K-|I|-|J|},\qquad
F_K=\max_{q\in\mathcal Q_K}\left(\sum_{ij}\sqrt{p_{ij}q_{ij}}\right)^2,
\]

where `P_K` is publicly heralded exact success, `F_K` is unconditional
squared fidelity, and `Q_K` has total mass at most one with each row and
column sum at most `1/K`.

The operational proof has four substantive steps, all checked on paper:

1. **Exact-success converse.** Refine the LOCC branches to product maps with
   only terminal output spaces. The part supported on deleted rows or columns
   has rank at most `|I|+|J|`. The squared distance of a scaled rank-K uniform
   target from rank-r matrices is its norm squared times `1-r/K`. Completeness
   applied to the retained rectangle gives the stated bound. This argument
   permits adaptive LOCC and discarded ancillary systems.
2. **Exact-success construction.** The scaled feasible flow has unit vertex
   capacities and integer total K. Replacing middle capacities by one for the
   decomposition is legitimate because vertex capacities already enforce it.
   Integral extreme points give size-K matchings; only their average must obey
   the original `p_ij` capacities. Averaging all sign choices removes off-diagonal
   entries. The helper bras divided by `sqrt(p_ij)` sum to an effect bounded by
   the identity, so the claimed finite measurement has a valid completion.
3. **Fidelity converse.** The common vector from source lines 234-250 is the
   adjoint image of the target tensored with a normalized environment vector.
   For each separating cut its operator norm is at most `1/sqrt(K)`, since
   LOCC sends every product input across that cut to a separable terminal state.
   Retaining only coefficients with helper label `(i,j)` then gives the row and
   column constraints on q. This does not require the other coefficients of the
   common vector to vanish.
4. **Fidelity construction.** Missing q-mass can be placed on K fresh disjoint
   row-column pairs, preserving all constraints. Local ancillary workspaces
   permit this embedding. The resulting normalized auxiliary state converts
   deterministically to the target. Applying that same channel to the original
   state gives at least the squared overlap by fidelity monotonicity. This
   establishes the lower bound without identifying q as a physical branch of
   the original state.

The proof of `fullproduct` (source lines 559-585) also survives the relevant
rank check: for each refined branch, the helper bras are products over the
separate groups. Each non-all-good tensor term has a column component in some
U_i, and hence lies in the orthogonal complement of the tensor product of the
U_i complements. Its dimension is at most K minus the product of the
complementary dimensions. Subsequent joint terminal maps cannot increase this
rank. The argument relies on the stated full row target K equal to the product
of row dimensions; it should not be transferred without proof to arbitrary K.

## Independent exact finite calculations

`check.py` imports no code from the research repository. It independently
constructs the three eight-row graphs and checks:

- their exact reduced density diagonals agree;
- every one-copy row/column deletion cut with `|I|+|J|<8`;
- an exact feasible flow and an equal-value upper cut for one, two and three
  copies, or a zero-valued cut;
- exact rational primal and dual bounds on the one-copy Hellinger optimization.

The common local density matrices are

\[
\rho_A=I_8/8,\quad
\rho_B=\operatorname{diag}(1/4,1/4,1/16,\ldots,1/16),\quad
\rho_C=I_{16}/16.
\]

Each supported pair is distinct, so the reductions are diagonal. Purity then
gives equal nonzero spectra across every bipartition of each three-party state.

| Graph parameter k | P_8 | P_64 | P_512 | One-copy F_8, certified interval |
|---|---:|---:|---:|---|
| 0 | 2/3 | 4/7 | 32/51 | [0.933012701892, 0.933012701893] |
| 2 | 1/2 | 1/4 | 1/8 | [0.850689101164, 0.850689101165] |
| 4 | 0 | 0 | 0 | [0.728553390593, 0.728553390594] |

The rational certificates before decimal rounding have a primal-dual gap less
than `10^-24`. Floating point proposes dual prices; all feasibility and bound
checks use exact `Fraction` arithmetic and integer square-root enclosures.
The universal dual inequality used is

\[
\sqrt t\le (a_i+b_j)t+\frac{1}{4(a_i+b_j)},\qquad a_i+b_j>0.
\]

For k=0 the closed value is `(2+sqrt(3))/4`; for k=4 it is
`(3+2sqrt(2))/8`. For k=2, symmetry reduces the optimizer to a parameter u in
`(0.13,0.15)` satisfying

\[
\frac1{\sqrt u}=\frac1{\sqrt{1/2-u}}+\frac1{\sqrt{1-u}},
\]

and therefore `20u^4-48u^3+40u^2-12u+1=0`. The scalar reduction supplies
candidate prices only; the full finite primal-dual certificate establishes
the bound over every table, without assuming the optimizer is symmetric.

## Elementary asymptotic argument

I checked the upper and lower bounds preceding the limits in `samegraph`
(source lines 659-690). With `b=n^(1/4)`, low-light-count columns number at
most `K 2^(-2b)`, so their q-mass is at most `2^(-2b)`. Cauchy-Schwarz bounds
their root-fidelity contribution by `2^-b`. The displayed lower candidate
q has rows at most `1/K` and columns at most `2^-b/K`. Rows with small
conditional tail probability lose at most `2^(-b/2)` in root fidelity.

Thus the limiting conditional tails give, respectively, a constant one half,
a uniform law on `[0,1]`, and a Bernoulli half law. Taking the expected square
root and then squaring yields the stated limits `1/2`, `4/9`, `1/4`. In the
middle case the LL-minus-HH count has variance `n/2`, and the number of HL
positions is `n/2+o(n)`, which gives the claimed standard normal argument.
No numerical convergence experiment is needed to justify this deduction.

## Scientific and verification interpretation

The result gives an exact finite operational distinction and a critical
full-dimension fidelity distinction between states with all cut spectra equal.
The example alone does not establish a separation of leading asymptotic rates.
The finite values in the table must not be confused with the limiting values.

The strongest next formalization target here is the finite `pairlaw` theorem:
it directly connects a concrete quantum input and unrestricted LOCC optimum
to two finite classical optimizations. Its dependencies include the rank
converse, matching decomposition, explicit helper POVM and fidelity monotonicity.
The current registry correctly labels `assist-flow` and the equal-marginal
example as written proofs. The scalar/matrix `CutStep.one_helper` theorem
does not establish these operational statements by itself. Source lines
3446-3450 explicitly reserve identification of slices with one physical state
and implementation of an instrument to the written argument.

This bounded check does not settle novelty against the full entanglement-of-
assistance literature and does not audit the later distribution-recovery,
growing-group or compressed-Gaussian theorems.

## Reproduction

Run `python check.py` with Python and mpmath 1.3.0. The output is `results.json`.
All independently constructed certificates use rational arithmetic. The helper
graph has only 16 edges, so this check does not rely on a large numerical search.

Attribution: ChatGPT performed this assessment and implemented the independent
checks under Willy Nilsson's research direction and orchestration.
