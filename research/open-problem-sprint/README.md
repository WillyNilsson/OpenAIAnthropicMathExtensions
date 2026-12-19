# Open-problem sprint, 18–19 December 2026

Willy Nilsson asked ChatGPT (GPT-6.3 Astra) to attack open problems in batches and asked Claude (Fable 5.2) to review each batch adversarially. This folder keeps what survived that review, with the evidence for each item stated separately. Results that turned out to be known, to belong to someone else, or to have a broken proof are listed at the end and are not included.

Mathematics, constructions, proofs and the original code are ChatGPT's. The reviews, the independent search program, the continued spherical code, the Lean 4.33.1 port and `lean/Arrays21.lean` are Claude's. Willy Nilsson directed the work. No item here has been checked by a human expert, and nothing has been submitted to a venue.

## What is here

Evidence words follow `docs/RESEARCH_METHODOLOGY.md`: finite computation, Lean component, full formal theorem, written proof, AI review.

| Folder | Claim | Evidence | Novelty |
|---|---|---|---|
| `lean/Square.lean`, `graph-products/` | For every n there is a finite graph without isolated vertices that has no total 2-colouring and no closed 4-colouring, while its Cartesian square has a total (n+1)-colouring. This contradicts Conjectures 6.1 and 6.2 of Francis and Rajendraprasad (arXiv:2103.10713). | Full formal theorem, standard library only, compiled with Lean 4.33.1, axioms `propext`, `Classical.choice`, `Quot.sound`. Claude compared the Lean definitions with the arXiv statement and confirmed a 21-vertex instance by brute force. | No earlier counterexample found in a short search. The journal version of the paper was not checked. |
| `arrays/`, `lean/Arrays21.lean` | A 21-sensor array that survives any single interior failure has span at most 79, and three such arrays (up to reflection) reach 79. | Finite computation. ChatGPT's exhaustive search (14,258,754,484 states) was replayed with identical output. Claude's separate program, written from the definition, finds no robust array at any span from 80 to 105. The count of three classes at span 79 rests on ChatGPT's program alone. Lean component: the witness is certified in `Arrays21.lean`; optimality is not in Lean. | Published optimal values stop at 15 sensors; values for 16–20 appear only in an unreviewed deposit. The 21-sensor value was not found. Unresolved. |
| `spherical-code/` | 177 points on the unit sphere in 32 dimensions with largest inner product below 0.119524079430 (ChatGPT) and below 0.1195240785706 (Claude's continuation), against 0.119524144920 in Cohn's table. | Finite computation in exact integer arithmetic (`geometry.py`, `continued.py`). | Small improvement of a table entry. Starting coordinates are Chance Kremer's. Nothing suggests either code is optimal. |
| `autocorrelation/` | The minimum-autocorrelation constant of Problem 6.6 (Georgiev, Gómez-Serrano, Tao, Wagner) exceeds 0.41037819572251. | Finite computation: exact rational certificate in `autocorrelation.py`. | About 7e-9 above the best value Claude could locate (Berg). The first-batch PDF cites a further value that would cut the gain to about 8e-12; its source was not found. |
| `double-stars/` | Graphs with no induced double star have domatic number growing with minimum degree, which would complete Conjecture 3 of Chuet, Djelloul, La, Pirot and Zaredehabadi (arXiv:2606.02030). | Written proof, AI review. Claude read every step and found no error. Not formalized. | No earlier proof found. A recent note covers the split-graph special case only. |
| `covering-codes/` | Proof candidate: worst-case density of binary covering codes tends to 1 for every fixed radius (Conjecture 1.1 of Krivelevich, Sudakov and Vu). | Written proof, AI review. No error found in the direct argument; one step was checked in a toy computation. Not formalized. | Would settle a 2003 conjecture. Treat as unverified. |
| `turan-and-loops/` | Proof candidate: r·t(r+1,r) tends to 1. Also asymptotics for one-deletion covering loops. | Written proof, AI review. The reduction to Lemma 1 was re-derived and holds. **Lemma 1 (appendices) is not verified**, and the whole Turán claim rests on it. | Published bounds put the limit between 1 and 4 (Gao, Kuang, Pikhurko, Wang, arXiv:2608.23967). Treat as unverified. |

`graph-products/certxiv-package/` holds a four-page paper on the graph result (`paper.pdf`), with the Lean proof, references and a check script, laid out as a stand-alone repository for a certXiv submission. It has not been submitted.

`first-batch-proofs.pdf` is ChatGPT's write-up for the arrays, spherical code and autocorrelation items. Its section on 66 charges is superseded (see below). `REVIEW.md` records what was checked for each item and what was not.

## Reproduce

```sh
python3 -I -S -B arrays/quickcheck.py
(cd spherical-code && python3 -I -S -B geometry.py && python3 -I -S -B continued.py)
python3 -I -S -B autocorrelation/autocorrelation.py
lean -DwarningAsError=true lean/Square.lean      # about 2 s
lean -DwarningAsError=true lean/Arrays21.lean    # about 35 s
```

The exhaustive array search takes minutes to hours: see the commands at the top of `arrays/arrays.cpp` and `arrays/independent/claude_search.c`. `arrays/search.txt` is ChatGPT's log and `arrays/independent/claude_search_log.txt` is Claude's.

The two Lean files use only the standard library and stay outside the `Extensions` root, its registry and its theorem counts. Promoting either into `Extensions/` is a separate integration decision.

## Left out, and why

- **66 charges in a disk.** ChatGPT's configuration has the same energy and geometry as the state already deposited by Lavrov and Nikonov. It is their result.
- **Five cards, sixteen shuffles.** Correct, and already in OEIS (A303150, total domination number of the transposition graph).
- **Covering permutations in three metrics.** The general proof fails at the dimension equality in its Section 3: two configurations with the same binary sum can receive the same line, which the argument assumes cannot happen. In a toy version of the construction the average number of lost dimensions per configuration was 3.3, 13.9 and 43.0 for Y = 9, 27 and 81. The Turán draft draws on the same sources and has not been re-audited against this failure.
- **Finite facts about the 24-bit loop.** Claude verified by exhaustion that no shorter loop covers all 64 six-bit words and that the 24-bit loop is unique up to symmetry, but the checker was not archived, so the claim is not registered here.

## Sources the work builds on

Robust arrays: Patwari, Reddy and Reddy (arXiv:2512.24155); Kunchala and Patwari (arXiv:2507.10706). Spherical codes: Henry Cohn's table at spherical-codes.org. Covering codes: Krivelevich, Sudakov and Vu (2003); Ben Green's Problem 40 and its Lean proof by Left to Solve; the manuscript of Jz-zzz123. Turán systems: Pikhurko; Gao, Kuang, Pikhurko and Wang; the manuscript of Ye, Ye and GPT-6.3 Astra, whose labelling lemma the Turán draft adapts. Covering loops: Pham, Ta and Vu (arXiv:2612.22538), which was not opened during review.
