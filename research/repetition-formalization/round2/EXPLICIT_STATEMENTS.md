# Explicit flagship theorem statements

**Date:** 2026-12-14.
**Scope:** Supplementary display and internal AI readability review of compiled theorem types. This is not a new mathematical proof or a fresh kernel replay.

## Why this supplement exists

Lean's ordinary `Meta.ppExpr` display can hide implicit arguments that distinguish two mathematical objects. In the primary register, `Extensions.RepetitionLaw.real_even_repetition` consequently displays both copy operators as `copies Y`, although their actual copy indices differ.

The [supplementary auditor](../tools/ExplicitStatements.lean) reads the actual imported `ConstantInfo.type` for all **17 flagship declarations** selected by the two `flagship_declarations` arrays in [REGISTRY_INTEGRATION.json](REGISTRY_INTEGRATION.json). It imports the existing `Extensions.RepetitionAudit` from the compiled combined snapshot and changes no proof declaration or primary verification script.

The resulting [explicit-statements.json](explicit-statements.json) contains, for every theorem:

- `statement`: the ordinary display, matching its primary register row exactly;
- `explicit_statement`: all implicit and instance arguments, universes, fully qualified names, binder types and hypotheses, with notation disabled;
- `type_expr_repr`: Lean's structural representation of the exact compiled type;
- the declaration name, source module, universe parameters and recursively collected axioms.

The [raw output](explicit-statements.txt) and [execution receipt](explicit-statements-receipt.json) are retained. The original 753-row register is unchanged. All 17 selected module/name/ordinary-statement/axiom rows agree with it exactly, and none of the explicit renderings contains a truncation ellipsis.

## Reading the formerly hidden arguments

The actual type of `Extensions.RepetitionLaw.real_even_repetition`, written here with ordinary arithmetic notation for readability, states:

```lean
support (copies (K := Fin (2 * n)) Y) =
  support (copies (K := Fin 2) Y) ^ n
```

The fully explicit rendering exposes these as the second arguments of `@Extensions.RepetitionPrefactor.copies L ...`. Because notation is disabled, the left index's multiplication appears as an explicit `@HMul.hMul ... 2 n` application inside `Fin`; the right index is `Fin` applied to the numeral 2. Both are present in the structural type representation as well. The theorem retains positivity of `Y` and the hypothesis `Matrix.transpose Y = Y`, while the matrix entries remain `Complex`.

The output review also confirmed the following distinctions:

- Mixed tensor theorems retain independent local families `H` and `G` and their product family `fun l => Prod (H l) (G l)`; they do not silently identify the two dimensions.
- General complex root convergence and the operational control chain have positivity assumptions and no transpose-equality assumption. The real-score equalities retain their explicit transpose-equality hypothesis.
- General finite-index tensor powers expose their actual index `K`; the operational all-copy bounds expose `Fin n`.
- The half-exponent bound uses real exponentiation: `@HPow.hPow Real Real Real ...` with the real cast of `n` divided by the real numeral 2. This is not natural-number division.
- Concrete-state bounds retain membership in `separableStates` on the grouped local spaces `Fin n → H l`.
- The finite relative-entropy tail theorem retains `0 ≤ M`, `M ≤ 1`, the actual separable-state hypothesis, and `0 < support M < t ≤ 1`. Its copy count can be zero. The separate zero-support theorem retains `0 < n`, `0 < t` and `support M = 0`.

All seventeen declarations have no free universe parameters, so their `universe_parameters` arrays are empty. Universe levels of constants are still printed explicitly, for example `Matrix.{0, 0, 0}`. The empty arrays are not suppressed universe information.

## Execution and preservation

The successful display command ran from:

```text
/workspace/scratch/ec5bde2533fa/repetition-round2-verified/source
```

With `LEAN_PATH` unset and `LEAN_NUM_THREADS=2`, the command was:

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true /workspace/scratch/ec5bde2533fa/lean-specialist-ii/research/repetition-formalization/tools/ExplicitStatements.lean
```

It ran from **19:28:46 to 19:28:53 UTC on 2026-12-14**, exited **0**, and reported **17** statements. The successful command took 6.608 seconds. A preliminary auditor-only attempt used the nonexistent `Options.setNat` API; it exited 1 and was corrected to `Options.set`. Its [raw failure log](explicit-statements-attempt1.txt), command, auditor hash and exit status remain recorded in the receipt. No frozen proof input changed in either attempt.

Before and after execution, all **145 primary source/configuration inputs**, including **142 Lean files**, matched both their repository and compiled-snapshot copies against the primary input manifest. The primary 753-row theorem register, the packet claims register, `verify.py` and `seal.py` also remained byte-identical.

The proof checkpoint is [`19d94001873ab44b8525d5d090843b60299c9afa`](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/19d94001873ab44b8525d5d090843b60299c9afa), as supplied by the coordinator and recorded in the integration proposal. This supplement records the exact input mapping but does not independently re-query the remote Git objects. The primary verifier's local checkout metadata still names its original checkout head; the published proof checkpoint and exact-source binding are separate records. The new display tool has its own hash and is not claimed to have existed in that earlier proof checkpoint.

| Artifact | SHA-256 |
|---|---|
| `tools/ExplicitStatements.lean` | `718eecddb1fc5904e4bd3e598500a4587297c463f81d0309952f03930fa8817a` |
| `explicit-statements.json` | `64fe824ca800308a42192afab9eb651271b9f670a8abd0ff06c3f0c73b13c0cd` |
| `explicit-statements.txt` | `e0e9c0352b1f6341d645f5028fc280caa09c9eed9fac2affc915e5a3fef2aca0` |
| `explicit-statements-receipt.json` | `fb22408f62598f9ea5cb3c6c9ee156ae84c0c7fa90be1e83f148e0894cc0e224` |

The only recursive axioms observed are `propext`, `Classical.choice` and `Quot.sound`. The primary fresh replay was running when this supplement executed. A successful statement display does not assert that the separate complete verification has finished; that result belongs to its own receipt and seal.

## Selection-record preservation

The integration proposal acquired completed verification and hosted-run metadata after this supplementary audit. `explicit-statement-selection.json` preserves the exact earlier selection-file bytes and matches the SHA-256 already recorded in the unchanged original receipt. `explicit-selection-binding.json` records that match and verifies that all 17 flagship names remain identical in the current proposal. The theorem data, auditor and original receipt are unchanged.
