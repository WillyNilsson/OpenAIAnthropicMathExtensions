# Can local prime data detect a global divisor?

**Research handoff, 15 December 2026.** Willy Nilsson directed this investigation. ChatGPT performed the mathematical, computational and writing work. This is an exploratory written argument. No external submission, expert review, formal verification or priority determination has taken place for this work.

[Read the argument and the finite-grid appendix](CONVERSE.md) · [Run the exact controls](check_windows.py) · [Expected output](controls.txt)

The location of a zero, its multiplicity and whether it is a pole are different questions. The two December results on Artin functions suggested testing how much of that distinction can be recovered using prime powers alone, together with the archimedean completion. The proposed converse starts with the logarithmic derivative on its original right half-plane. It asks for two smoothed measurements made with a single fixed function and its convolution square.

| Observable | Proposed information |
|---|---|
| Exponential growth rate of the weighted negative part | Distance to the rightmost zero or pole, truncated below at zero, for continued quotients of order at most one |
| Scaled negative part on the symmetry line | Pole measure under the signed spectral hypotheses |
| Violation of the integer packing inequality | Diffuse mass and nonintegral multiplicities, with an explicit limiting defect per atom |
| Vanishing of both defects along an unbounded sequence of grids | Entire continuation, reflection symmetry and all zeros on the central line, under the initial growth assumptions |

The converse is an equivalence with infinitely many tests. The finite grid at one scale cannot establish a limiting assertion. The example with local polynomial $1-T^3$ shows why checking positivity alone fails without an independent continuation assumption. The proof does not give a new family satisfying the generalized Riemann hypothesis. The links to the two December inputs and related earlier criteria are in the argument. All references there are used at statement level.

## Replay and next review

From this directory run `python3 -I -S -B check_windows.py | diff -u controls.txt -`. The controls use exact rational bounds for a specific compact spline. They distinguish a continuous measure, a fractional atom, a pole, a double zero and a pair away from the symmetry line. None checks the general contour argument.

The next reviewer should try to falsify the weighted variation limit for accumulating signed masses and check the contour recovery at the origin and the grid tail estimate. For a new arithmetic application the missing estimate is uniform control of the signed prime sums in a family whose continuation or divisor location is unknown. The research supervisor owns any future decision on a scientific edition. The repository's existing papers and claim statuses are unchanged.
