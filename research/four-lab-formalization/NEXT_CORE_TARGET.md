# Next bounded target: the same coded four-laboratory cores

This is a proof plan, not a verification claim. Source: Theorem 67 and Section
`codedphase` of `research/observation-thresholds/observation.tex` at
`0ea48977eb5831fd03b8fa08d5ce628e680fb21a`. It follows the completed-source
rational-label actual-state observation bridge in this directory.

## Acceptance target

Define the manuscript's actual matrices on the explicit four laboratory
bases. Prove positive semidefiniteness, trace one, equality after discarding
each one of the laboratories, and global unitary equivalence of the two cores.
Instantiate `ObservationFourLabBlindness.tagged_haar_blindness` on those exact
matrices, keeping the label at laboratory C. The same matrices must then be
used for the first-difference witness and Bell-fidelity proof.

Also identify the Fourier expression below with the manuscript's preparation:
the uniform mixture over binary strings `y` of the phase-Bell projector indexed
by `Hy`, tensored with the helper records `(I + (-1)^y_j Y_T)/16`. This ties the
matrix definition to the preparation later used by the decoder. Positivity,
normalization and equality of the C-discard reductions can be proved for an
arbitrary binary linear map if convenient; full row rank should be used only
where its stronger consequences are needed.

For `n >= 1`, let `G = (Z/2Z)^n`, `d = |G| = 2^n`, and let `H` be an `n` by
`l` binary matrix of full row rank. The transpose map from `G` to binary
`l`-strings is injective. Each of C and D carries one flag and one data qubit
per raw coordinate, so both helper dimensions are `4^l` and their combined
dimension is `L = 16^l`. Define the actual one-coordinate involutions

\[
Y_0=Z\otimes Z\otimes I,\qquad
Y_1=Z\otimes Z\otimes F,
\]

where the two Z factors act on the two flags and F swaps the two data qubits.
The order of these factors must be reindexed explicitly into C and D. Set

\[
R_{T,u}=\bigotimes_{j=1}^lY_T^{(H^{\mathsf T}u)_j},\qquad
W_T=\frac1{dL}\sum_{a,b\in G}|a,a\rangle\langle b,b|\otimes R_{T,a+b}.
\]

No density matrix, representation law, helper-partial-trace identity or
code injectivity result may be supplied as an unexplained scientific premise.
The full-rank binary code is the stated input; its needed consequences must
be proved.

## A direct route for positivity, normalization and spectra

First derive from the actual flag/data operators that each `R_T` is a unitary
representation of the binary additive group. The matrices are self-adjoint
because every group element has order two. Define the rectangular matrix

\[
V_Tv=\frac1{\sqrt d}\sum_{a\in G}|a,a\rangle\otimes R_{T,a}v.
\]

Orthogonality of the terminal basis gives `V_T† V_T = I`; the representation
identity gives `W_T = V_T V_T†/L`. These two actual matrix identities prove
positivity and trace one. They also identify the flat nonzero spectrum, but
an explicit unitary equivalence can avoid a separate spectral multiplicity
development.

For that equivalence, use the controlled unitary on the full joint basis
whose helper block at terminal A value `a` is
`R_1,a R_0,a†`, with the identity on terminal B. It maps `V_0` to `V_1`, hence
conjugates `W_0` to `W_1`. This is a global unitary statement used only to
prove isospectrality; it is not asserted to be an allowed local conversion.

## Proper reductions and observation instantiation

For nonzero `u`, injectivity of `H^T` provides an active raw coordinate. Its
flag Z has trace zero, so tracing out C or D annihilates that `R_T,u` term.
Tracing out A or B instead kills the off-diagonal terminal terms. In each
case the remaining diagonal identity expression is independent of T. Prove
these as entrywise partial-trace equalities on the actual four-factor basis,
then derive the other proper-subset reductions by further traces.

Regroup the retained system as `E = A × B × D` and the helper as C, with an
explicit basis equivalence. After the normalization and common-C-reduction
facts are proved, the existing rational-label endpoint gives the complete
joint Haar blindness through `k` for the same labelled coded cores. Use
`W true = W_0` and `W false = W_1` to preserve the manuscript's orientation.

## The following witness milestone

At copy order `m >= 4`, use `(12)(34)` at each terminal, the full m-cycle at C
and its inverse at D. Derive the exact contraction on the defined matrices.
The source predicts the type-zero value `L^(1-m)` and the type-one value

\[
L^{1-m}\,\mathbb E_{u,v\in G}
4^{|\operatorname{supp}(H^{\mathsf T}u)\cap
\operatorname{supp}(H^{\mathsf T}v)|}.
\]

The latter is strictly larger for `n >= 1`, using `u=v != 0`. The labelled
difference is therefore a nonzero factor times the signed m-th power sum.
Prove local-frame invariance of the actual permutation observable and extract
its Hermitian part. This gives a first nonzero signal at `k+1`; it does not
give a bounded-error sample guarantee.

## Scope held for later targets

The finite-round LOCC partial-transpose converse, actual erasure decoder,
weighted mixture fidelity formula and unconditional full-size Bell bounds
remain operational targets. The optimal real-label family is needed for the
polynomial helper-dimension claim. The rational tag family must not be used
as evidence for that sharper dimension statement. Every completed endpoint
requires its own source/type map, strict build, axiom audit and combined fresh
kernel replay before it is registered as checked.
