# Where a genuinely new seven-site protocol must enter

14 December 2026. Research directed by Willy Nilsson; derivations by ChatGPT.

Continues commit `bce48e44ea37fe35deba1d9dc43d1be719c1f52a`. The source manuscript and all prior continuation files are unchanged.

**Main result.** Arbitrary terminal decoding after any stabilizer preprocessing that eliminates the helpers improves neither the exact whole-bit GHZ yield nor the reliable rate: the seven-site rate in this class is exactly `23/6`. A useful nonstabilizer operation must therefore enter before that elimination stage. No reliable protocol above `23/6` is constructed. This pass also verifies that the known construction has partial-monomial terminal maps, identifies its exact prepared resource, and proves that individual-port changes of basis can be absorbed without invalidating the earlier terminal-support converses.

The unrestricted reliable interval is still `[23/6,4]`. The partial-monomial class now has the certified interval `[23/6,47/12]`.

All logarithms are base two. A Bell pair is denoted `Phi`, and `Gamma` is a three-party GHZ bit. Every protocol statement includes all outcomes and a fixed output size.

## 1. The source construction and its exact block allocation

The source `notes/advantage.tex`, subsection “Achieving the integer optimum”, uses two kinds of blocks. A full block has the six outward bundles of two Bell pairs each, one pair on each of `rs,ps,qr`, and three pairs on `pq`. Teleporting the three inputs held at `p` to `q` produces the original six-site circuit, which supplies four GHZ bits. A size-four tree block has eight pairs on each outward bundle, four on each of `rs,ps,qr`, and six on `pq`; its fifteen edge-disjoint trees supply fifteen GHZ bits.

For six copies of the original network, use two full blocks and one size-four tree block:

| Resource | Two full blocks | Tree block | Total | Six-copy supply |
|---|---:|---:|---:|---:|
| Each of `Ar,As,Bs,Bq,Cp,Cr` | 4 | 8 | 12 | 12 |
| Each of `rs,ps,qr` | 2 | 4 | 6 | 6 |
| `pq` | 6 | 6 | 12 | 12 |
| GHZ bits | 8 | 15 | 23 | — |

All 102 Bell pairs are used. No additional shared entanglement or joint operation between separated helpers is assumed.

The following explicit packing is reconstructed from `diagnostics/advantage.py:crossed_blocks`, independently of its Pauli-label compilation. Repeated rows use distinct edge copies.

| Trees | Edges in each tree | Resource after helpers are measured |
|---|---|---|
| 1 | `Bs,Cr,Ar,As` | `Phi_AB` and `Phi_AC` |
| 2–3 | `Bs,Cr,Ar,rs` | `Gamma` |
| 4–5 | `Bs,Cr,As,rs` | `Gamma` |
| 6 | `As,Cp,Bq,Bs,pq` | `Phi_AB` and `Phi_BC` |
| 7–8 | `As,Cp,Bq,ps,pq` | `Gamma` |
| 9–10 | `As,Cp,Bs,ps` | `Gamma` |
| 11 | `Ar,Bq,Cp,Cr,pq` | `Phi_AC` and `Phi_BC` |
| 12–13 | `Ar,Bq,Cp,qr,pq` | `Gamma` |
| 14–15 | `Ar,Bq,Cr,qr` | `Gamma` |

To see the last column, delete the recipients from a tree and consider a connected component of its helper vertices. The helper GHZ-basis measurements leave a GHZ state on the component's boundary terminal ports. A component meeting two recipients gives a Bell pair; one meeting three gives a GHZ bit. Because the original graph is a tree, a connected helper component cannot meet the same recipient twice. All byproduct corrections are local Pauli operations.

There are twelve GHZ components and two Bell pairs of each recipient-pair type. Every recipient has sixteen input qubits in this tree block. The three exceptional trees are centered at `A`, `B`, and `C` respectively; each requires one fusion measurement at its center.

## 2. A complete partial-monomial implementation

The claim here is an implementation of the source's full-block/tree construction. It is not a claim that every possible stabilizer compilation, including one using additional terminal Bell measurements, has sparse complete terminal matrices.

### Full blocks

After the helpers apply their Bell transforms and coherently distribute the labels, each recipient holds two two-bit labels. The terminal decoders displayed in the source are

\[
(z_1,z_2)\mapsto(z_1+z_2,z_1),\qquad
(z_0,z_2)\mapsto(z_0,z_0+z_2),\qquad
(z_0,z_1)\mapsto(z_0,z_1).
\]

They are permutations of the sixteen computational coordinates. Teleportation corrections are Paulis, and the final sign correction is diagonal. Thus every complete terminal map for a full block is monomial. The coherent transformations and Bell readouts that mix input amplitudes are performed by helpers.

### Terminal fusion maps

At a recipient incident to `d` edges in a tree, choose the first input as reference and apply CNOTs from it to the other inputs. Measure those `d-1` target qubits in the computational basis. For a fixed syndrome `y=(y_2,...,y_d)`, the Kraus matrix is

\[
F_y=\sum_{x\in\{0,1\}}
 |x\rangle\langle x,x\mathbin\oplus y_2,\ldots,x\mathbin\oplus y_d|.
\tag{1}
\]

Every row and every column contains at most one nonzero entry, and

\[
\sum_y F_y^\dagger F_y=I_{2^d}.
\tag{2}
\]

On the incident Bell halves, each syndrome has probability `2^{-(d-1)}`. Known Pauli corrections at the other endpoints give the GHZ state. In the actual fifteen-tree block, each recipient has degree two in exactly one exceptional tree and degree one in all the others. Hence each recipient performs just one binary fusion readout.

Tensor products and compositions of partial-monomial matrices remain partial monomial. Fixed computational readouts of any unused local registers have the same property. The full terminal maps, including corrections and all readouts, therefore obey the class restriction of `../continuation/OPERATIONAL_BRIDGE.md`.

This establishes an achieved rate `23/6` inside that class. Combined with the preceding `47/12` strong-converse bound, it gives

\[
\frac{23}{6}\le G_{\mathrm{partial\ monomial}}\le\frac{47}{12}.
\tag{3}
\]

The upper endpoint is not claimed to be achievable. The monomial condition at recipients does not make the helpers' quantum processing classical.

## 3. Exact normalization of this implementation

At a helper of degree `d` in a tree, use the complete orthonormal GHZ basis with bras

\[
H_{y,z}=\frac1{\sqrt2}\sum_{x\in\{0,1\}}
 (-1)^{zx}\langle x,x\mathbin\oplus y_2,\ldots,x\mathbin\oplus y_d|.
\tag{4}
\]

The `2^d` outcomes include both phase values `z` and all `d-1` parity syndromes. For a connected helper component with `h` helper vertices and `m` boundary terminal ports, there are `h-1+m` input Bell pairs. Every helper outcome has probability

\[
2^{-[2(h-1)+m]},
\]

and the number of such outcomes is the reciprocal. This follows by summing the two surviving computational amplitudes after imposing the local parity relations. Distinct helper components use independent resources.

For the fifteen-tree block, the sum of helper degrees is 84. Every helper record therefore has probability `2^{-84}`. After announced Pauli corrections, the remaining terminal state is the same on every record. The three terminal fusion bits are independently uniform, giving probability `2^{-87}` for each complete tree-block record.

A full block teleports three qubits from `p` to `q`, then twelve qubits outward. Each corrected qubit teleportation has four equiprobable outcomes for any input, including an entangled input. Thus its thirty helper-readout bits are jointly uniform. The two full blocks contribute sixty such bits.

For the six-copy construction there are consequently `2^{147}` complete records, each with actual probability

\[
p_j=2^{-147}.
\tag{5}
\]

Every record produces the same 23-bit GHZ target after its specified correction. The unconditional squared fidelity is exactly one.

The source's auxiliary probabilities can also be evaluated here. Perform all helper operations before terminal fusion. The helper reduced input is identical when the outward Bell pairs are replaced by independent maximally mixed halves, so each helper record has auxiliary and actual probability `2^{-144}`. At each terminal, the complete `2^{23}` by `2^{24}` matrix has `2^{23}` unit-modulus nonzero entries. Its probability on `I/2^{24}` is `1/2`. Hence

\[
u_j=2^{-144}(1/2)^3=2^{-147}=p_j,
\quad
\sum_jp_j=\sum_ju_j=1.
\tag{6}
\]

This equality is verified for this construction. It is not assumed for general protocols.

## 4. The prepared state is already an exact terminal bottleneck

Before the three terminal fusions, the six-copy preparation is, up to its announced local monomial corrections,

\[
\boxed{\Omega=
 \Gamma^{\otimes20}\otimes
 \Phi_{AB}^{\otimes2}\otimes
 \Phi_{AC}^{\otimes2}\otimes
 \Phi_{BC}^{\otimes2}.}
\tag{7}
\]

All three recipient entropies equal 24. Nevertheless, the unrestricted reliable GHZ capacity of this prepared resource is exactly 23, even allowing dense, non-Clifford terminal operations across arbitrarily many copies of it.

### The monotone used for this conclusion

For a pure tripartite state, define

\[
M_{AB}(\psi)=\frac12\left[S(A)+S(B)-E_R^\infty(A:B)\right],
\tag{8}
\]

where the relative entropy is taken on the `AB` marginal. This is selectively nonincreasing under tripartite LOCC. The needed primary inequality is Brandao, Christandl and Yard, *Faithful Squashed Entanglement*, [arXiv:1010.1750v5](https://arxiv.org/abs/1010.1750v5), Lemma 1, equation (35):

\[
E_R^\infty(X:YZ)-E_R^\infty(X:Y)\le I(X:Z|Y).
\]

For a measurement at `A`, keep two coherent copies `X,Y` of its outcome at that laboratory. Discarding `X` leaves a classical flag `Y`. Local-isometry invariance identifies the premeasurement relative entropy with `E_R^infinity(A'XY:B)`. Convexity bounds the flagged `E_R^infinity(A'Y:B)` by the average branch relative entropy. The displayed CMI is

\[
I(B:X|A'Y)
=S(A)-\sum_jp_jS(A')_j-S(C)+\sum_jp_jS(C)_j
=\delta_A-\delta_C,
\]

using purity before and after each refined outcome. This proves the required loss estimate. It needs convexity of the regularized relative entropy, not a FLAGS equality or its assumed selective monotonicity. The same instrument estimate is recorded in `../CONVERSE.md`, Section 2.2.

For a refined local instrument, let `delta_T=S(T)-sum_j p_j S(T)_j` and `L_AB=E_R^infinity(AB)-sum_j p_j E_R^infinity(AB)_j`. Entropy losses are nonnegative. At `A`, the lemma gives

\[
L_{AB}\le\delta_A-\delta_C,
\qquad
\Delta M_{AB}\ge(\delta_B+\delta_C)/2\ge0.
\]

At `B`, interchange `A,B`. At `C`, the average `AB` state is unchanged and convexity gives `L_AB<=0`, so again `Delta M_AB>=0`. Ancillas and discarded systems are treated by local purification and recorded rank-one readouts. Thus this statement retains the actual probabilities of every outcome.

On `Omega^{tensor m}`, the entropies are `S(A)=S(B)=24m`, while `E_R^infinity(A:B)=2m`. The latter equality needs no general additivity conjecture: discarding the other factors leaves `2m` Bell pairs, giving the lower bound, and an explicit separable reference for the remaining factors gives the matching upper bound. Therefore

\[
M_{AB}(\Omega^{\otimes m})=23m.
\tag{9}
\]

### Fixed output and vanishing error

This ceiling is not restricted to exact outputs. Suppose the terminal protocol outputs fixed dimension `K=2^ell` with unconditional fidelity `1-epsilon`. Refine its local environments to obtain pure output branches with fidelities `f_j` and actual probabilities `p_j`.

For a pure branch, measuring `C` in the output basis gives a pure-state ensemble of the `AB` marginal. Dephasing `A` cannot lower entropy, so

\[
E_R^\infty(AB)\le E_F(AB)\le H(Z_A|Z_C).
\tag{10}
\]

The projector onto `Z_A=Z_C` contains the target GHZ vector, giving error probability at most `1-f_j`. Fano's inequality consequently bounds (10). Entropy continuity bounds the losses of `S(A),S(B)` from `log K` using trace distance at most `sqrt(1-f_j)`.

For full rigor in averaging, use the increasing concave Fano envelope

\[
\bar g_K(t)=
\begin{cases}
h_2(t)+t\log(K-1),&0\le t\le1-1/K,\\
\log K,&1-1/K\le t\le1.
\end{cases}
\]

Then `M_AB` of this branch is at least

\[
\log K-\bar g_K(\sqrt{1-f_j})-\tfrac12\bar g_K(1-f_j).
\]

Concavity, `sum_j p_j(1-f_j)=epsilon`, and Cauchy--Schwarz give, for `epsilon<=1/4`,

\[
\boxed{(1-\sqrt\epsilon-\epsilon/2)\ell
 \le23m+h_2(\sqrt\epsilon)+\tfrac12h_2(\epsilon).}
\tag{11}
\]

The three explicit fusions attain 23 bits exactly, so the capacity claim follows. This argument also permits pooling all classical helper records and performing joint terminal operations across many blocks.

More generally, the source's time-sharing preparation with `b-4delta` full blocks and `delta` size-four tree blocks produces

\[
\Gamma^{\otimes(4b-4\delta)}\otimes
 \Phi_{AB}^{\otimes2\delta}\otimes
 \Phi_{AC}^{\otimes2\delta}\otimes
 \Phi_{BC}^{\otimes2\delta}.
\]

Its terminal capacity is exactly `4b-delta`, the yield already achieved by the prescribed fusions. Changing only the final decoder cannot improve any of these preparations.

## 5. Stronger exclusion: stabilizer preprocessing followed by any terminal decoder

The preceding conclusion extends beyond the particular tree packing.

**Theorem (late-decoder transfer).** Start with any pure qubit stabilizer input, any number of helper sites, and exactly three recipients. Let `kappa` be the optimal whole GHZ count obtainable on a positive-probability stabilizer branch. A stabilizer preprocessing that eliminates the helpers, followed by arbitrary terminal LOCC with fixed `ell`-bit GHZ fidelity `1-epsilon`, obeys

\[
(1-\sqrt\epsilon-\epsilon/2)\ell
\le\kappa+\tfrac12+h_2(\sqrt\epsilon)+\tfrac12h_2(\epsilon)
\quad(\epsilon\le1/4).
\]

For exact output, integrality gives `ell<=kappa`. On `n` seven-site copies, `kappa=floor(23n/6)`, so the reliable rate after arbitrary such terminal decoding is at most `23/6`. Preprocessing may involve adaptive stabilizer operations at all seven sites; the arbitrary decoder may be dense and non-Clifford and may act jointly across all remaining copies.

The stabilizer preprocessing can use local stabilizer ancillas, local Clifford unitaries, Pauli measurements, classical communication and discarding. Refining discarded registers by Pauli readouts gives a pure tripartite stabilizer state on every positive-probability terminal branch. The theorem does not impose a stabilizer restriction on the subsequent decoder.

### Proof

Bravyi, Fattal and Gottesman, *GHZ extraction yield for multipartite stabilizer states*, [quant-ph/0504208](https://arxiv.org/abs/quant-ph/0504208), prove that a pure stabilizer state shared by three laboratories is locally Clifford-equivalent to

\[
\Gamma^{\otimes g}\otimes\Phi_{AB}^{\otimes a}
 \otimes\Phi_{AC}^{\otimes b}\otimes\Phi_{BC}^{\otimes c},
\tag{12}
\]

up to local pure factors. This three-party normal form is the literature input; it is not asserted for general multipartite states.

Define the pure-state monotone

\[
\mathcal C(\psi)=\min\{S(A),S(B),S(C),M_{AB}(\psi)\}.
\tag{13}
\]

The minimum of selective monotones is selective: choose an input minimizer, apply its average monotonicity, then bound each output by its own minimum. On (12), equation (13) is exactly

\[
c(g,a,b,c)=g+\min\{a+b,a+c,b+c,(a+b+c)/2\}.
\tag{14}
\]

Terminal Clifford operations extract `floor c(g,a,b,c)` GHZ bits exactly. Keep the `g` existing GHZ bits and pack spanning trees in the three-party Bell multigraph. Explicitly, numbers of stars centered at `A,B,C` satisfy

\[
x_A+x_B\le a,\quad x_A+x_C\le b,\quad x_B+x_C\le c.
\]

Their maximum integer sum is the floor of the minimum in (14). If one edge supply exceeds the sum of the others, pair every smaller edge with an edge from the largest supply. Otherwise the three half-sums `(a+b-c)/2`, `(a+c-b)/2`, `(b+c-a)/2` give the fractional optimum; if they are half-integers, round one upward and the other two downward. All constraints remain valid and the integer optimum is reached.

Let `kappa_n=floor(23n/6)` be the source's stabilizer optimum. For every occurring preprocessing branch, `floor c <= kappa_n`. Otherwise, composing that positive-probability stabilizer branch with the exact Clifford extraction just described would contradict the source's positive-branch stabilizer criterion (`notes/advantage.tex`, Theorem `pullback`) and its crossed-network optimum (Theorem `firstfail`). Since (14) is a half-integer,

\[
\mathcal C(\psi_j)\le\kappa_n+1/2
\quad\text{on every positive-probability branch}.
\tag{15}
\]

This is uniform in the branch and requires no iid assumption about the growing-block ensemble.

Every pure approximate-GHZ output branch obeys the lower bound used in Section 4 for all four entries of (13). Selective monotonicity, the actual outcome probabilities, and the same Fano-envelope averaging consequently give

\[
\boxed{(1-\sqrt\epsilon-\epsilon/2)\ell
 \le\lfloor23n/6\rfloor+\tfrac12
      +h_2(\sqrt\epsilon)+\tfrac12h_2(\epsilon).}
\tag{16}
\]

Vanishing error proves the rate assertion. At zero error, `ell` is an integer and (16) gives `ell<=kappa_n`, so the exact whole-bit yield is also unchanged. The proof with an arbitrary pure qubit stabilizer input is identical with its positive-branch optimum `kappa` in place of `kappa_n`. The known seven-site protocol attains the ceiling. No generic additivity of `E_R^infinity` or assertion that a non-Clifford decoder is itself Clifford has been used.

The necessary conclusion is about **when** a useful nonstabilizer operation must occur. To exceed `23/6`, it must occur before the helpers have been eliminated into a tripartite stabilizer resource. Non-Clifford terminal operations interleaved while the helpers still participate, or non-Clifford helper preparation, remain outside this exclusion.

## 6. Individual-port changes of basis do not evade the support converse

For an outward maximally entangled link,

\[
(U\otimes I)|\Phi_D\rangle=(I\otimes U^{\mathsf T})|\Phi_D\rangle.
\tag{17}
\]

A fixed change of basis within `A_r`, for example, can therefore be moved to the corresponding outer register at `r`; no joint helper operation is introduced. This also applies to arbitrary collective unitaries across copies within one port.

There is a stronger algebraic statement for the converse. Suppose on a complete branch

\[
G_{A,j}=H_{A,j}(U_{A_r,j}\otimes U_{A_s,j}),
\]

and likewise at `B,C`, with `H` partial monomial or sparse. Absorb all six one-port unitaries into the normalized helper vector `phi_j`. They preserve its `U,V,W,L` Schmidt ranks, the terminal Hilbert--Schmidt norms, and both actual and auxiliary branch probabilities. The earlier probability-sensitive proof therefore applies with product-port bases chosen separately on each complete branch.

Consequently one may optimize the support-degree quantities over individual-port basis changes before applying those converses. Dense Fourier transforms within single ports do not, by themselves, evade the restriction. General joint two-port basis changes at a terminal do not admit this rank-preserving absorption; they remain part of the unrestricted opening. The branchwise algebraic statement is not a claim that the corresponding helper implementation can be scheduled with future transcript knowledge.

## 7. Literature boundary and a concrete next constructive target

The all-party Bell-network capacity theorems apply directly to the residual triangle because all its remaining quantum parties are recipients. They cannot be applied to the original seven-site graph by ignoring its four helpers. Grouping helpers with recipients grants additional quantum operations. The exact tripartite normal form above is likewise specific to stabilizer states and does not describe a general nonstabilizer helper ensemble.

A helper-conditioned supremum of an all-party monotone also needs an independent monotonicity proof. Gour and Spekkens, [quant-ph/0512139](https://arxiv.org/abs/quant-ph/0512139), exhibit a finite-copy gap between one-way entanglement assistance and interactive collaboration. Their result does not establish an asymptotic three-recipient gap, but it prevents treating helper-first optimization as automatically equivalent to unrestricted LOCC. No new helper-conditioned monotonicity assertion is used here.

The older “recursive-cut-and-merge” preprint [arXiv:1912.10658](https://arxiv.org/abs/1912.10658) is withdrawn; its current primary record states an unresolved problem with Proposition 11. Its indexed abstract is not a usable capacity theorem for this task.

The constructive target remaining after this pass is a **complete nonstabilizer preparation while helper connections are still available**, followed by a fixed-output distillation argument. A useful candidate could be a noisy GHZ block rather than an exact GHZ block, but it must have a certified asymptotic distillation rate above `23/6`, with all outcomes and their actual probabilities included. Perturbing helper measurements jointly across the existing full and tree blocks is a concrete family to investigate. Optimizing only the terminal decoder of (7), adding individual-port Fourier transforms, or using a selected high-fidelity SLOCC branch cannot satisfy this target.

No additional generic random scan was performed. The new exclusions identify why such a scan should change the preparation stage and evaluate a complete coding theorem, rather than only a selected tensor overlap.

## 8. Reproduction and proof status

Run:

```
python3 research/seven-site-reliable-closure/coherent-frontier/operational_protocol_check.py
```

The checker reconstructs the fifteen-tree inventory, exhausts every helper GHZ-basis outcome on each tree using exact integer amplitudes and rational probabilities, verifies complete partial-monomial terminal fusion maps using integer matrices, and recomputes the original helper-triangle amplitudes and terminal phase correction exactly. It records source hashes and produces `operational_protocol_check.json`.

The universal monotonicity and asymptotic claims above are written proofs using the explicitly identified regularized-REE loss lemma, entropy inequalities and tripartite stabilizer normal form. They are not inferred from the bounded checker and have not been formalized in Lean in this pass.
