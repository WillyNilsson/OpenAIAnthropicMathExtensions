# Rare returns across different scales in integer recurrence ranges

This bundle is for mathematical review. It contains a draft proof, the TeX source and exact finite checks. The new arguments are conditional on their stated inputs. There is no independent verification of the full external developments, no Lean verification of the new work, and no claim that the four-degree conjecture has been proved.

## Reading guide

- Start with Sections 1, 7, 23 and 33. A fixed number of observations can give unusually small outputs even when no nonzero output persists arbitrarily far out.
- Sections 2–6 use the curve-period Subspace Theorem to rule out cancellation between fast affine indices and earlier exponential terms. The last paragraph of Section 6 explains the change of trial bounds required in the earlier logical reduction.
- Sections 9–15 treat polynomial readings at critical windows. The most useful places for a careful review are the differentiation argument in Section 10, the projection in Section 13 and the mixed case in Section 15.
- Sections 16–18 give a linear algebra test for persistence in rectangular windows. Sections 27–30 give the related geometric test for arbitrary semialgebraic centres with sufficiently large local boxes. In particular Section 29 uses an exact sum constraint on both times and lifted phases.
- Sections 19–22 and 31–32 treat multiplication. The last proof uses only a definable unary set of polynomial values on the specified windows. Being able to obtain some such values as arbitrary signed sums alone gives a weaker conclusion.
- Sections 25–26 on effective offsets are separate and use many-term abc. No computable cutoffs are asserted for the period estimates.

## External dependencies

The links here point to upstream files. The identifiers below are Git blob IDs for particular files, not repository commits. Proof entry points call deeper results. The comparator statements alone are insufficient evidence of proofs.

- OpenAI [family 382](https://github.com/openai/math/blob/main/lean/docs/382.md) and [ApproximationAndSubspace.lean](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean), blob 39015677d52b776faaa865abecef822794b4f269. Look for projective_subspace and integer_subspace. The separate algebraic independence claim for logarithms is only needed to discharge the angle independence hypothesis for several independent rotations.
- Alpöge, anonymous collaborator and Claude [ManyTermAbc.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/further/statements/ManyTermAbc.lean), blob 640fa964999bfa24eba8bd4991960a3374bb1b61. See also [CCComputable.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/SubspaceTheoremEstimates/CCComputable.lean), blob f6bb57ae46622911992081587f634625e740de73, declaration manyTermAbc_computable.
- Links to other recent preprints and classical results are in Sections 33–34.

## Reproduction

Run in a writable copy with Python 3.10+ and SymPy (tested with 1.14.0), and a TeX installation with AMS, Latin Modern and microtype packages.

    python3 check_period.py
    pdflatex -halt-on-error -interaction=nonstopmode period-windows.tex
    pdflatex -halt-on-error -interaction=nonstopmode period-windows.tex

The Python script rewrites examples.json. Compare its terminal output with checks.txt. Every listed quadruple [a,b,c,d] stands for a-b+c-d. For linear_union the first difference uses the first angle and the second uses the other. For curve all four indices are hits of the curved condition. Each index can be obtained from two actual observations. The checks use the finite interval 1000 through 3000 for these two examples. Finite successes do not imply persistence.

The quotient checks enumerate coordinate projections in small degrees and test extra seeded rational projections over a rational function field. They do not prove the lemma for all algebraic projections. The sample with output 61 checks the exact identity and signs. It does not assert a global lower bound.
