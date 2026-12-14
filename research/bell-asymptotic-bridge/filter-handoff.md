# Actual Bell count filter: component handoff

The two modules `BellFourierFilter` and `BellFilterConstruction` strictly compile and their 58 public theorem declarations have an actual printed-type/axiom audit in `filter_audit.txt`. All axioms observed are the permitted standard axioms. The exact source hashes are in `filter_verification.json`. The combined fresh replay belongs to the root integration gate.

## Definitions and completed statements

`BellFourierFilter.complexBudget` is the sum of norms of the literal unnormalized complex Walsh transform. `complexBudget_realLift` identifies it with the existing real Bell budget. Multiplication by a character permutes the actual Fourier coefficients. Finite products of affine characters and finite trigonometric combinations have their norm bounds proved from finite sums. The plus count is `sum_i (if s_i then 0 else 1)`, matching false as the plus sign.

The actual modulation `exp(i theta J)` obeys both the exact trigonometric factor `(abs(cos(theta/2))+abs(sin(theta/2)))^n` and `exp(n abs(theta)/2)`.

`BellFilterConstruction.dirichletMean q x` is `q^(-1) sum_(k:Fin q) exp(i k x)`. `countFilter q r theta j0 j` is its norm to the power `2*r`, evaluated at `theta*(j-j0)`. It is nonnegative, at most one, and equals one at the center when q is positive. Its finite-frequency expansion is proved using pairs of actual q-valued r-tuples. The sum of coefficient norms is exactly one and every frequency has magnitude at most `abs(theta)*r*(q-1)`.

The resulting unnormalized and normalized Walsh-budget bounds are proved for the actual filtered law. With theta=pi/N, n<=N and positive N, the cost is at most `exp(pi*r*q/2)*B(mu)`, divided by the actual normalizer Z when Z>0. This includes the manuscript's exponent-16 filter at r=8 and the varying-r filter.

The geometric sum and Jordan sine bound prove the actual tail estimate

`countFilter q r (pi/N) j0 j <= (N/(q*abs(j-j0)))^(2*r)`

for q>0, N>0 and `0<abs(j-j0)<=N`. A uniform window version replaces the distance by any positive lower bound W. Centers and count arguments are real, so integer/natural counts use their canonical casts.

## Composition boundary

These components supply the full concrete Fourier-cost and pointwise-tail parts of the mean-to-product construction. They do not alone establish the probabilistic central-atom argument, clipped-reserve coupling, binomial smoothing estimate, every-length asymptotic diagonal choice, or the potential-theory extremal curve. Those interfaces must be composed with their actual proofs and checked at integration.

Willy Nilsson directs this research. ChatGPT performed the mathematical formalization and component audit. No independent human review or scientific priority conclusion is asserted.
