# OpenAI Anthropic Math Extensions

[![Research checks](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/verify.yml/badge.svg)](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/workflows/verify.yml)

Independent research directed by Willy Nilsson, with mathematical development, formalization, implementation and drafting by ChatGPT/Codex. This repository is unaffiliated with the named labs and researchers. It investigates consequences of public work, with specific credit to each source.

The first [working manuscript](notes/tree.tex) studies the cost of preparing a known pure quantum state when vertices can be supplemented by arbitrary relays. It proposes a finite-fidelity reduction and a joint second-order law. These are written research claims. [Lean](Extensions) checks the finite inequalities used in the reduction. The measurement and limit arguments are outside those declarations. No priority claim or independent human review is implied.

## Replay

From a clean checkout with elan and Git installed:

```sh
bash tools/lean-ci.sh
python3 -m unittest discover -s tests -v
```

The script restores the locked Mathlib imports, builds this repository, audits compiled constants and runs Lean's kernel on the combined module with `--fresh`. The [optional second reader](docs/referee.md) cannot mark a result verified.
