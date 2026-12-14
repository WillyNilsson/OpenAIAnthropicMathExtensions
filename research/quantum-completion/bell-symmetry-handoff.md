# Finite Bell symmetry and Krawtchouk reduction

## Research brief

The permutation clause and exact count-variable program are now formalized. Averaging over coordinate permutations preserves positivity and mass, contracts the exact Fourier budget, and cannot increase error against an exchangeable target. Compactness therefore gives an invariant minimizer. Boolean words with equal Hamming weight lie in the same permutation orbit, and each weight shell has binomial cardinality. The complete program reduces exactly to `n+1` shell masses. A generating-function proof evaluates the shell-character matrix as the ordinary binomial Krawtchouk matrix; a final index reversal matches the manuscript's plus-count convention exactly. Reconstruction from count variables proves feasibility in both directions. The objective includes lost mass and, for normalized targets, equals one minus the count overlap. The result is valid for all copy counts, including zero, as a statement about the finite program. The physical channel endpoint elsewhere requires positive copy count. Strict compilation and all 76 explicit theorem axiom reports passed; combined fresh replay is root-owned.

## Source and dependencies

Source: `Extensions/BellSymmetry.lean`.

Namespace: `Extensions.BellSymmetry`.

Required root import: `Extensions.BellSymmetry`.

Dependencies: `Extensions.BellProgramCompactness` (and thus `BellWalsh`), plus the pinned Mathlib finite-equivalence, powerset, polynomial-coefficient, polynomial-composition and finite-index reversal libraries. The source does not import the operational optimum or trace norm modules, preventing a cycle.

## Main result

`exists_count_minimizer` takes any real target `P : Word n → ℝ` invariant under every coordinate permutation and any resource budget `M ≥ 0`. It supplies `m : Fin (n+1) → ℝ` such that:

1. Every `m j` is nonnegative, the sum is at most one, and the exact Krawtchouk one-norm is at most `M` (`countFeasible M m`).
2. Its count error is no greater than the full Boolean-law error of **any** feasible Boolean law.
3. `lawFromPlusMass m` reconstructs a feasible Boolean law whose error equals that count error exactly.

`lawFromPlusMass_feasible_iff` proves both directions between the explicit count constraints and the full Boolean Fourier constraints. The theorem does not assume positivity of a coefficient matrix, an unproved orthogonality identity, or a proposed reduced kernel.

## Exact manuscript convention

The original Boolean shell `k` counts true/minus bits. `plusMass q j := shellMass q j.rev` instead counts plus signs. `plusKernel_coeff` proves

```text
plusKernel r j = [X^r] (1+X)^j (1-X)^(n-j).
```

`plusKernel_binomial` proves the literal formula

```text
plusKernel r j = sum_{a=0}^r (-1)^(r-a) choose(j,a) choose(n-j,r-a).
```

This is the matrix in `notes/bell-formation.tex`, Eq. `eq:krawtchouk`. `budget_plusMass` states

```text
fourierBudget q = sum_r |sum_j plusMass q j * plusKernel r j|
```

for every exchangeable law. `error_plusMass` states the exact L1-plus-lost-mass objective; `error_plusMass_overlap` converts it to

```text
error P q = 1 - sum_j min (plusMass P j) (plusMass q j)
```

whenever `P` is normalized. This conversion retains the mass-loss term and is therefore valid for subnormalized `q`.

## Proof chain

- `average_exchangeable`, `average_mass`, `average_feasible`, `error_average_le`, `exists_exchangeable_minimizer`: full permutation reduction.
- `exists_relabel_of_weight_eq`, `exchangeable_iff_radial`, `card_shell`: exact Hamming-weight orbit identification and binomial shell multiplicity.
- `lawFromMass_shellMass`, `shellMass_lawFromMass`, `lawFromMass_feasible_iff`, `exists_shell_minimizer`: invertible shell-mass parametrization and reduced program.
- `character_generating`: sum of the signed monomials equals `(1-X)^ell (1+X)^(n-ell)`.
- `shellCharacter_eq_krawtchouk`, `shellCharacter_duality`, `shellBudget_unweighted_krawtchouk`: explicit binomial matrix and cancellation of shell multiplicities.
- `plusKernel_binomial`, `lawFromPlusMass_feasible_iff`, `exists_count_minimizer`: manuscript convention and final count-program equivalence.

## Scope and verification

The finite program results include `n=0`. They do not assert per-law off-support physical completion at zero copies. Budgets may be arbitrary nonnegative real numbers for this convex program; the operational channel theorem elsewhere uses positive integer input dimension.

These results close the exact permutation/count/Krawtchouk part of the finite theorem. They do not formalize the asymptotic cost curve, the positive-polynomial approximation theorem or general operational rates.

The module compiled with Lean 4.33.1 under `-DwarningAsError=true -DautoImplicit=false`. An importing audit file printed axioms for every one of the 76 explicit named theorems; every report is a subset of `propext`, `Classical.choice`, `Quot.sound`. Root owns the combined build, fresh replay, registration and publication.

Source SHA-256: `f8fe141ba770ba4bf2d2db694416f2a00ee71b587213203e894b788f93da19ff`.

## Full explicit theorem registration list

```text
Extensions.BellSymmetry.relabel_comp
Extensions.BellSymmetry.sum_relabel
Extensions.BellSymmetry.character_relabel
Extensions.BellSymmetry.transform_relabel
Extensions.BellSymmetry.budget_relabel
Extensions.BellSymmetry.groupSize_pos
Extensions.BellSymmetry.average_exchangeable
Extensions.BellSymmetry.average_nonneg
Extensions.BellSymmetry.average_mass
Extensions.BellSymmetry.average_sub
Extensions.BellSymmetry.average_fixed
Extensions.BellSymmetry.average_abs_le
Extensions.BellSymmetry.transform_average
Extensions.BellSymmetry.budget_average_le
Extensions.BellSymmetry.average_feasible
Extensions.BellSymmetry.error_average_le
Extensions.BellSymmetry.exists_exchangeable_minimizer
Extensions.BellSymmetry.hammingWeight_le
Extensions.BellSymmetry.hammingWeight_relabel
Extensions.BellSymmetry.level_relabel
Extensions.BellSymmetry.exists_relabel_of_weight_eq
Extensions.BellSymmetry.exchangeable_eq_of_weight_eq
Extensions.BellSymmetry.card_shell
Extensions.BellSymmetry.card_shell_pos
Extensions.BellSymmetry.exists_level
Extensions.BellSymmetry.level_representative
Extensions.BellSymmetry.exchangeable_value
Extensions.BellSymmetry.exchangeable_iff_radial
Extensions.BellSymmetry.sum_by_level
Extensions.BellSymmetry.shellMass_sum
Extensions.BellSymmetry.shellMass_eq
Extensions.BellSymmetry.law_of_shellMass
Extensions.BellSymmetry.sum_radial
Extensions.BellSymmetry.shellMass_l1
Extensions.BellSymmetry.error_shellMass
Extensions.BellSymmetry.transform_exchangeable
Extensions.BellSymmetry.transform_shellMass
Extensions.BellSymmetry.budget_shellMass
Extensions.BellSymmetry.lawFromMass_exchangeable
Extensions.BellSymmetry.lawFromMass_shellMass
Extensions.BellSymmetry.shellMass_lawFromMass
Extensions.BellSymmetry.shellMass_nonneg
Extensions.BellSymmetry.lawFromMass_nonneg
Extensions.BellSymmetry.lawFromMass_mass
Extensions.BellSymmetry.lawFromMass_budget
Extensions.BellSymmetry.lawFromMass_feasible_iff
Extensions.BellSymmetry.error_lawFromMass
Extensions.BellSymmetry.exists_shell_minimizer
Extensions.BellSymmetry.hammingWeight_sum
Extensions.BellSymmetry.hammingWeight_representative
Extensions.BellSymmetry.character_generating
Extensions.BellSymmetry.shellCharacter_eq_coeff
Extensions.BellSymmetry.coeff_one_sub_X_pow
Extensions.BellSymmetry.shellCharacter_eq_krawtchouk
Extensions.BellSymmetry.shellBudget_krawtchouk
Extensions.BellSymmetry.sum_shell_character
Extensions.BellSymmetry.sum_shell_pair
Extensions.BellSymmetry.shellCharacter_duality
Extensions.BellSymmetry.weighted_shellTransform
Extensions.BellSymmetry.shellBudget_unweighted_krawtchouk
Extensions.BellSymmetry.plusKernel_coeff
Extensions.BellSymmetry.plusKernel_binomial
Extensions.BellSymmetry.plusMass_sum
Extensions.BellSymmetry.plusMass_l1
Extensions.BellSymmetry.error_plusMass
Extensions.BellSymmetry.budget_plusMass
Extensions.BellSymmetry.shellError_overlap
Extensions.BellSymmetry.error_plusMass_overlap
Extensions.BellSymmetry.lawFromPlusMass_exchangeable
Extensions.BellSymmetry.plusMass_lawFromPlusMass
Extensions.BellSymmetry.lawFromPlusMass_plusMass
Extensions.BellSymmetry.lawFromPlusMass_mass
Extensions.BellSymmetry.lawFromPlusMass_budget
Extensions.BellSymmetry.lawFromPlusMass_feasible_iff
Extensions.BellSymmetry.error_lawFromPlusMass
Extensions.BellSymmetry.exists_count_minimizer
```
