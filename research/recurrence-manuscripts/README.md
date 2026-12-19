# Recurrence ranges and shrinking rotations

**Three research drafts for public review · Willy Nilsson · 18 December 2026**

What arithmetic can one recover from a set of values when the times that produced them are hidden? The first paper gives a way to define multiplication. The second studies the information in the order of visits. The third gives a degree bound under an explicit condition on signed sums. The classification of arbitrary recurrence ranges remains open.

| Manuscript | Files | Where to start |
| --- | --- | --- |
| Multiplication from polynomial values at hidden rotation times | [PDF](hidden-indices/manuscript.pdf) · [TeX](hidden-indices/manuscript.tex) · [BibTeX](hidden-indices/references.bib) · [Metadata](hidden-indices/metadata.json) | Theorem 1 and the pair of order-17 recurrences in §12 |
| First-order information in shrinking rotation targets | [PDF](shrinking-rotations/manuscript.pdf) · [TeX](shrinking-rotations/manuscript.tex) · [BibTeX](shrinking-rotations/references.bib) · [Metadata](shrinking-rotations/metadata.json) | The decoder in §§2–7, the algebraic example in §§9–13 and the separation in §14 |
| Signed sums and computational degrees of linear recurrence ranges | [PDF](recurrence-ranges/manuscript.pdf) · [TeX](recurrence-ranges/manuscript.tex) · [BibTeX](recurrence-ranges/references.bib) · [Metadata](recurrence-ranges/metadata.json) | Part I, Theorem A for the dichotomy, Part II for coefficient tests and Part III for the degree-105 annihilator and residue word |

## Evidence and open issues

The proofs are written arguments. Independent specialist review, a priority search and formalization of the new theorems remain open. The [replay](replay/) reproduces specific finite computations. The TCB-2 entry in each metadata file is a proposed computational check tier. It records no award or submission. These drafts extend the [earlier recurrence project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/c342886bfd0683095bbe7520905195574f160194/research/recurrent-degrees). They carry no verification status from earlier papers.

The separation for constructed angles uses transcendental circle points. It does not produce an integer recurrence of intermediate degree. The transfer for an explicit integer recurrence identifies a word of the same degree. Computing that degree is a further problem.

[Supporting notes](supplements/) preserve the earlier rotation experiments, conditional sparse geometry arguments and exact examples. [Review handoff](HANDOFF.md) records the source version and specific questions for readers.

## Reproduction

From this directory, use Python 3.12 with TeX Live and Poppler.

```sh
python3 -I -S -B build.py --check
cd replay
python3 -I -S -B verify_hidden_indices.py
python3 -I -S -B verify_shrinking_rotations.py
python3 -I -S -B verify_recurrence_ranges.py
```

The build uses two passes of pdfLaTeX without shell escape. The references are typeset inline and the BibTeX files supply separate metadata. The check compares the text extracted with layout preserved. Fonts and line breaks may vary across TeX distributions. Omit `--check` to regenerate the PDFs.

For a separate computational replay, export the **contents** of [replay](replay/) at the repository root. This project’s main branch has its own manifest for earlier work. The articles in this directory have separate sources and are candidates for intake. They do not modify any existing publication or proof status.

## Contributions

Willy Nilsson chose the problems and directed the project. Codex developed the mathematical arguments, prepared the drafts and implemented the checks. Claude Fable contributed ideas and criticism. The papers identify the external mathematical inputs used in the arguments.
