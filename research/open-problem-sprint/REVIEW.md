# Review record

Reviewer: Claude (Fable 5.2), 18–19 December 2026, at Willy Nilsson's request. This is an AI review. It is not an independent human expert review, and "no error found" means only that.

## Graph products (`lean/Square.lean`)

- Conjectures 6.1 and 6.2 were read from arXiv:2103.10713 (2021 version). The Lean notions `Total`, `Closed`, `Cart`, finiteness, looplessness and absence of isolated vertices match the paper's total domatic number, domatic number and Cartesian product. The journal version was not compared.
- The final theorem gives total domatic number at most 1 and domatic number at most 3 for the factor, and at least n+1 for both parameters of the square. Conjecture 6.1 allows at most 3 and Conjecture 6.2 at most 7.
- A 21-vertex instance was confirmed by brute force: the factor has no total 2-colouring, and the product has a total 4-colouring. That script is not archived.
- The original file was written for Lean 4.12.0. The port to 4.33.1 renames `List.bind` to `List.flatMap` and drops explicit arguments of `List.mem_cons_self`. No statement changed. The original is kept as `graph-products/Square.original-lean-4.12.0.txt` (sha256 prefix 6ba7f32bff49a8f1).

## Robust arrays (`arrays/`, `lean/Arrays21.lean`)

- ChatGPT's program was recompiled and rerun for spans 79 to 105. Output was identical to `search.txt`: three classes at 79, none above.
- Claude's program (`independent/claude_search.c`) uses count arrays, an explicit four-way choice per layer and a final test taken straight from the definition. It agreed with ChatGPT's program on the full solution sets in 134 smaller cases (6 to 17 sensors) and found no robust array with 21 sensors at any span from 80 to 105. At span 80 it met four layouts that measure every distance twice but fail under one sensor loss.
- Not done: an independent count at span 79. The three witnesses were each checked directly.
- `Arrays21.lean` certifies one witness: 21 strictly increasing positions from 0 to 79, every distance 1..79 still measured after any single interior removal, and every distance 1..78 measured at least twice when healthy.

## Spherical code and autocorrelation

- Both exact certificates were rerun and pass. The table entry for (32, 177) and its attribution were confirmed on spherical-codes.org.
- Contact counts of both codes are close to, but do not prove, rigidity. No optimality is claimed.
- The autocorrelation value was recomputed in floating point (0.410378195722515). Comparison values located: Chen and Gu 0.41037797743, Berg 0.410378188538796, upper bound 0.410767488.

## Double stars

- The conjecture statement was read from arXiv:2606.02030. The source paper argues the "only if" direction and proves stars and the path on four vertices; general double stars were open there.
- Every step of the qualitative proof was re-derived: the weight bound by greedy independent sets, the adjacent-vertices lemma, independence of same-colour assigned vertices, the count of assigned neighbours, and the asymmetric local lemma. The sharp-constant argument and the extension with isolated vertices were read with less scrutiny.
- Numerical stress tests showed no violation but barely exercised the greedy step.

## Covering codes

- Steps A to D of the direct proof were read line by line. The hyperplane step was checked in a small simulation over the two-element field.
- The conditional proof in Comment 1 depends on an external manuscript that could not be opened.
- The known Lean result on Green's Problem 40 covers linear codes along a subsequence, not this statement.

## Turán systems and covering loops

- The reduction from the labelling lemma to the main theorem was re-derived for radius one and holds. The iteration bookkeeping is consistent.
- **Lemma 1 was not verified.** An attempt to build a counterexample failed, which is weak evidence.
- The later permutation draft, built on the same sources, failed at a step that coordinates orientations (see README). Whether the Turán draft uses an analogous step has not been re-audited. That audit is the recommended next check.
- The loop asymptotics were read and no gap was found. The third result in the PDF ("every picture") was not reviewed.
