# What can observers infer about Bell extraction?

**Working research record.** [Read the proof](observation.pdf) or inspect the [TeX source](observation.tex). The main results have written arguments and exact tests. Lean checks specific steps on rank, measurements, parity, basis calibration, spin, hidden matchings, the trace estimate, simulation of binary experiments, exact label cancellation and the existence of solutions to certified moment equations. Novelty and the full proof await independent review.

[P1 handoff for formalization](#p1-request-for-the-formalization-specialist)

## How much is knowledge of one laboratory worth?

[Theorem 76 on page 159](observation.pdf#page=159) gives a way to turn an exact first difference into a cost of reliable testing. Start with two fixed quantum states. Add an independent, maximally mixed $L$-level register at one laboratory, then hide its entire basis with one Haar unitary reused across copies. A fixed probability of error below one half requires order $L^{2-2/r}$ copies. Here $r$ is the first unequal cyclic contraction at that laboratory, with all other systems left open. For unknown frames at the other laboratories, use the first order at which one cannot align the whole list of contractions by a common change of frame. [The lower bound](observation.pdf#page=160) works uniformly over arbitrary side systems. The matching upper constant can depend on the pair.

Consider the [same two Bell sources](observation.pdf#page=163) throughout. The laboratories carrying out conversion know the basis. All other laboratories can be uncalibrated for observation. The observer knows which tensor factors get separate frames but does not know those frames.

| Unknown frames at the first helper | First differing copy count | Copies for reliable decisions |
| --- | --- | --- |
| One frame mixing label, record and added register | $r$ | $\Theta(L^{2-2/r})$ |
| Label separate, record mixed with added register | 4 | $\Theta(L)$ |
| Added register separate, label mixed with record | $r$ | $\Theta(1)$ |

The first and last rows can have **exactly the same first difference** and very different costs. In the example at $r=33$, the first exponent is $64/33$. By taking $r$ logarithmic in $L$, one obtains a [lower bound of order $N^2/(\log N)^6$](observation.pdf#page=164) for estimating calibrated Bell fidelity as the total dimension $N$ of one helper grows. Every other dimension can stay fixed.

[Theorem 78](observation.pdf#page=165) gives a stronger statistical comparison. When the relevant side moment commutes with the tensor power of its side reduction, the entire collective observation at the transition can be simulated by a Gaussian shift, and conversely. This includes flat reductions on support, even though candidate operators need not commute with each other. [Corollary 81](observation.pdf#page=169) describes the mixture remaining after learning a side frame up to its stabilizer. The classical simulation claim beyond the commutation condition remains open here.

### When a weak bit helps

With a [specified noisy bit about the label](observation.pdf#page=170) of strength $\epsilon$ per copy, the cost is $\Theta(\min(L/\epsilon,L^{2-2/r}))$. For every nonzero strength the first difference with unknown laboratory frames occurs at four copies. The reliable cost can still have any exponent between $1$ and $2-2/r$. With the other laboratories calibrated, [Theorem 84](observation.pdf#page=173) gives two independent Gaussian signals at the crossover. In the [45-label example](observation.pdf#page=175), at $m\sim3000L^{3/2}$, a bit with strength $1/(15\sqrt L)$ changes the limiting optimal success from about 73.16% to 80.11%. This is a prediction in a specified limit. No claim is made for an instrument at a particular finite size.

The [replay](check.py) includes 150 signed power-sum comparisons with 555 nonzero coefficients beyond the physical row cutoff, 94 Gaussian insertion moment checks by grouping over 70 billion equality patterns, and independent matrix contractions and rational assessments of both probability limits. The [literature and scope discussion](observation.pdf#page=175) distinguishes classical orbit recovery, spectrum estimation and quantum local asymptotic normality. The new general proofs are written mathematics. These finite checks and the earlier Lean modules do not certify them.

## Four laboratories, an arbitrary number of blind copies

Start with [Theorem 67 on page 145](observation.pdf#page=145) and the [numerical example on page 150](observation.pdf#page=150). Two laboratories want the full Bell state. Two helpers can exchange classical messages with them and with each other. The input is mixed. The parties doing the conversion know the source, including its local bases.

We propose two sources whose **global spectra and every proper reduced density matrix agree**. Even an observer with joint access to all four laboratories, missing only the basis of one helper, gets exactly the same averaged input through any prescribed number $k\ge 3$ of copies. The unknown Haar unitary mixes the helper’s classical label register with its data. It is reused across copies. Each preparation draws a fresh label. A first difference occurs at $k+1$, even with all local bases unknown. A nonzero difference need not suffice for reliable classification.

At target dimension 256 and $k=32$, the optimal unconditional squared fidelities are **at least 0.999994757993 and at most 0.003954411309** respectively. The product output alone gives 0.00390625. The helper dimensions are large. One is $2^{64}$ and the other is below $2^{128}$. The finite code calculation uses 256 binary vectors. The reduction and size estimates use written proofs.

The [first detectable difference](observation.pdf#page=147) occurs at **33 copies**. Even at **2,097,152 copies**, the [fixed-count estimate](observation.pdf#page=152) and [integer certificate](observation.pdf#page=157) give trace distance at most $4.1555\times10^{-11}$. With equally likely candidates, the best possible probability of guessing correctly exceeds one half by at most half that distance. This is a mathematical example, with large finite-dimensional states. The code never constructs the full states.

The [label certificate](label-certificate.json) stores groups of repeated weights, two binary codes and exact bounds for the 31 unknown positive weights. The weights are defined by a polynomial system and an isolating box. To reproduce the certificate from this directory, use Python 3.11 or later with arbitrary-precision integers.

~~~sh
python3 -I -S -B check.py --label-certificate
~~~

A [separate verifier](verify-label.mjs) reads the same data and uses fixed-point Gauss–Jordan elimination followed by integer inequalities. It checks the inverse defect as well as the derivative variation on the box. It also recomputes both code sums and the distinguishing-distance estimate. Run it with `node verify-label.mjs`.

The full Python replay also verifies the stored data, checks all 961 entries of the matrix inverse identity, tests the residual and contraction bounds and independently checks the signs on all 62 faces. The [Lean proof](Extensions/ObservationComparison.lean) proves the implication from those finite contraction tests to existence and uniqueness in the box. Python checks the specific numerical hypotheses. An exact polynomial root description does not imply a hardware implementation at finite precision.

* [Page 146](observation.pdf#page=146) computes the exact conversion probability for a binary code by counting erased bits. A matching upper bound uses a partial transpose. The guessing reduction is on [page 125](observation.pdf#page=125).
* [Page 147](observation.pdf#page=147) hides or reveals information with a classical label at one helper. In observation tests the label is weighted by powers of its probability. In the actual protocol it is weighted by the first power. For this encoding and $k\ge5$ we give the precise moment criterion in both directions.
* [Pages 148–150](observation.pdf#page=148) include a rational construction and a separate real-weight construction using $\Theta(k^3/\delta^2)$ labels. This count is sharp for this encoding when the minority probability is at most $\delta\le1/4$. We make no such dimension claim for all states.
* [Page 151](observation.pdf#page=151) gives a full-rank variant and a linear lower bound on samples needed for reliable fidelity estimation as one local dimension grows. The simultaneous linear bound holds at fixed $k$ with a constant that can depend on $k$.
* [Pages 153–154](observation.pdf#page=153) test which registers are scrambled. On the very same sources, preserving the label as a separate factor, even in its own unknown basis, moves the first difference back to four. For the rational construction a bit about just one label coordinate can place it at a selected order. A fourth-order invariant also tests perfect guessing under the positive-partial-transpose relaxation for uniformly averaged records.
* [Pages 155–156](observation.pdf#page=155) compare two rates. With the first example code, the terminals can distill more than 7.99995 Bell pairs per preparation from one source. The other supplies fewer than 0.018. With the second code, demanding every pair at the full size requires the helpers to supply fewer than 0.00017 versus more than 31.99983 additional Bell pairs per preparation between themselves. The two resource questions have different output requirements.

The [Lean comparison module](Extensions/ObservationComparison.lean) treats the finite matrix and guessing step, the rational labels, their exact moment identities and the sum over cycle assignments with arbitrary coupled coefficients. The reduction from local basis averaging, physical protocol, higher-order witness, coded example, optimal real-weight size and asymptotic bounds still require mathematical review.

## P1 request for the formalization specialist

**Start with the exact indistinguishability and known-source Bell gap in [Theorem 67](observation.pdf#page=145).** This is a priority request from the discovery branch. It is not a registered release claim or a reservation for another worker. The working record is outside the registered release. Please coordinate any assignment through the shared task process.

The most useful first intermediate result is the implication in [Proposition 69](observation.pdf#page=147) on actual matrices. Take arbitrary finite states on one uncalibrated register and the remaining system with equal reductions on the remaining system. Adjoin a label to the uncalibrated register. The two complementary type assignments with signed powers zero at orders 2 through $k$ give identical averaged states through $k$ copies under one Haar unitary on the entire enlarged register. A different unitary may be used for each laboratory, but each must persist across the copies. Preserve the open operator on the remaining systems. Redrawing the frame on each copy or averaging the label and data registers separately changes the theorem.

These three steps can be tracked separately.

1. **Close the observation step.** Derive cycle constancy of the label in the copy-permutation contraction, eliminate singleton cycles by equality of the reduction, and identify the Haar average from those operator contractions. The existing declaration `Extensions.ObservationComparison.blind_assignments` proves the finite sum for the explicit rational labels with arbitrary joint response coefficients. Bridge the matrix expansion to those sums, including repeated labels across different cycles. Use the opposing-cycle witness on [pages 147–148](observation.pdf#page=147) for strict inequality at $k+1$. The first deliverable can use the rational labels, with their larger dimension.
2. **Close the operational step.** Prove the exact partial-transpose norm across $AC$ versus $BD$ in [Section 21.8](observation.pdf#page=155). Apply it to arbitrary deterministic LOCC on the cut. For achievability, formalize the computational measurements, independent erasures, binary linear-code decoder and local phase correction in [Lemma 68](observation.pdf#page=146). The transcript bound `Extensions.ObservationComparison.phase_guess` is another route to the upper bound. An erasure-count identity without the physical measurement only proves the counting step.
3. **Separate the dimension and reliability results.** [Theorem 70](observation.pdf#page=148) needs the real label equations and the corrected squared Chebyshev factor. [Theorem 71](observation.pdf#page=152) needs a comparison of the quantum states with repeated-label counts and a fixed-sample coefficient bound. These are separate from existence at arbitrary order. The 31-variable [certificate](observation.pdf#page=157) has its own numerical and kernel boundaries in the replay section.

An end-to-end claim should quantify over the same pair of normalized positive mixed states in both experiments, with the same four laboratories, dimensions and partition. Retain the global spectrum and all proper reductions, the full target size and unconditional fidelity. Report smaller proved projections under their own names. Use [the exact tests](check.py), particularly `partial_tag_contractions`, `type_contraction`, `code_test` and `fingerprint_tests`, as checks on definitions. The order-four return under separate label and data frames is a useful negative control.

## How many outcomes must a reader keep?

[Theorem 65](observation.pdf#page=138) optimizes the reports of a reader who sees one independent compressed ring at a time. Each report may depend on previous reports. No quantum memory is retained between components. The result gives sharp efficiencies with small, intermediate and large alphabets under the stated scaling conditions.

For example, set the nearest-neighbor overlap to $g^{-1/8}$ on a ring of $g$ sites. Keeping all $g$ outcomes of the shift measurement costs a factor $\exp((1+o(1))\sqrt g)$ in sample count. A carefully chosen **one-bit** readout costs only about $\sqrt{2\pi}\,g^{1/4}$ times the unrestricted count. The bit indicates a [rare high-score event](observation.pdf#page=143). This compares readouts of the specified compressed components. Alphabet size and Shannon entropy have different costs, as [page 144](observation.pdf#page=144) explains.

## When the best measurement once loses information on repetition

[Theorem 64](observation.pdf#page=134) arose from a joint calculation with Claude Fable 5.2. The reader receives one copy per site on a ring of $g$ sites. Reversing the ring conjugates its loop phase. A spectral measurement of the cyclic shift achieves the **exact best success probability on one ring**.

There is another commuting quantity the reader can also keep. At fixed adjacent overlap $0<\epsilon\leq1/4$, retaining only the shift outcome requires asymptotically $\lambda(\epsilon)^g$ times as many rings for the same fixed success probability. The rate satisfies $\log\lambda=\epsilon^4+(7/2)\epsilon^8+O(\epsilon^{12})$ near zero. [Page 135](observation.pdf#page=135) gives a choice of parameters where every shift outcome together gives chance in the limit, yet the richer readout tends to certainty. The advantage comes from information within one ring. The richer readout can operate on independent compressed components.

Fable derived the commuting representation and expansion of the inverse matching sum. Counting runs of used edges between vacant ones gives the growth rate. [Page 137](observation.pdf#page=137) includes the qualification for adaptive protocols that keep just a binary decision. The replay enumerates 426,985 commutation classes through length eight. Nonuniform growing rings remain open.

## A setting where every proper marginal agrees

[Corollary 62](observation.pdf#page=132) gives two mixed states with identical global spectra and identical density matrices after **any laboratory is removed**. With all laboratories present, the best deterministic squared fidelity at full output size can approach one for the first source and the product-output value $2^{-n}$ for the second. There are $n$ terminal pairs. The graph helpers are separate, and the additional reader can jointly process its own record. The result is about finite-round local operations and classical communication. It uses a different input model from the pure-source question.

Three steps in the argument can be read independently.

* [Page 125](observation.pdf#page=125) turns a guessing problem into an exact Bell conversion problem. Give the terminals a hidden phase and the helpers a correlated record. Simulating the terminals on a separable input bounds every interactive protocol by a guessing strategy with the same helper partition.
* [Page 126](observation.pdf#page=126) asks which way a list of quantum states runs around a circle. Every proper subset is blind at every number of copies. With $K$ orthogonal components of length $g$, $m$ copies per position, adjacent overlap magnitude $\epsilon$, and opposite imaginary cycle products, the collective success probability is $\Phi(\sqrt{2K(m\epsilon^2)^g})+o(1)$ as $m\epsilon^2$ tends to zero at fixed $g$. Here $\Phi$ is the standard normal distribution function. For $m\epsilon^2=K^{-1/3}$, triangles tend to 92.1% success and squares to 50%. The theorem allows arbitrary nonuniform supplies on bounded components. Fresh frames on individual pairs lose the loop phase.
* [Pages 131–132](observation.pdf#page=131) compute a graph-dependent cost of separating the helpers. In a single link, entanglement assistance of rank $R$ recovers a fraction $\min(1,R/r)$ of the bias for swap dimension $r$. A maximum cut gives an upper bound on the bias for general graphs. Adaptive measurements on odd cycles can attain it in a specified family in every integer dimension. [Page 133](observation.pdf#page=133) shows an exact four-copy threshold for the original unlabelled examples.

Gram phases and the [swap private state](https://arxiv.org/pdf/1609.04696#page=18) have prior literature. See [relational information](https://arxiv.org/abs/2109.10006) for the qualitative role of cycle products. The proposed advances to test are the quantitative uniform error law, the exact conversion with separated helpers, and the graph results. They have written proofs. The full phase argument is outside the present Lean replay.

## When a reused basis becomes detectable

[Theorem 48](observation.pdf#page=106) compares two experiments. The first sends groups of copies of distinct columns of a single Haar unitary. The second uses a separately drawn Haar vector for each group. The reader knows which copies are grouped together. With $n$ total copies, largest group $M$ and dimension $D$, the trace distance has order

$\min(1,(n-M)/D).$

For $s$ groups of $t$ copies this sharpens the order $s^2t/D$ upper estimate in [Lemma 4.1 of Ananth, Gulati, Kaleoglu and Lin](https://arxiv.org/abs/2311.02901) to a two-sided estimate of order $\min(1,(s-1)t/D)$. This comparison concerns the stated inputs. Priority relative to all later work remains open.

[Theorem 49](observation.pdf#page=108) predicts the whole limiting curve when the largest group is negligible. At $n/D$ tending to $c$ the limiting distance is $2\Phi(c/(2\sqrt2))-1$. A [finite computation](observation.pdf#page=110) checks the second spectral moment against direct enumeration of permutations. At $D=n=32$, groups of sizes 31 and 1 give distance about 0.0303. Sixteen pairs give about 0.2640.

[Theorem 56](observation.pdf#page=121) compares the joint experiment with a fresh, independent experiment for every pair of groups. All pairs test the same binary hypothesis. With two copies per group and $D$ groups, the joint supply is $2D$. The fresh supply is $2D(D-1)$. Both yield the same limiting success probability of about 76% at equal priors.

More generally, in growing dimension the two sets of averaged inputs can be simulated from one another with vanishing trace distance error for both hypotheses, uniformly over all positive integer group sizes. The simulation is allowed to measure the input and prepare a new state. It has no access to the realized latent vectors and does not recreate them. The relative distinguishing advantage also agrees when $n-M$ diverges. At dimension three the preferred experiment actually changes with the prior. [Page 123](observation.pdf#page=123) gives that counterexample.

[Corollary 57](observation.pdf#page=123) strengthens the simulation statement. If both $D$ and $n-M$ diverge, the maximum error on the two hypotheses becomes negligible relative to the distinguishing distance itself. The proof controls first-row displacements that can carry nonvanishing likelihood mass even as their probability goes to zero.

[Theorem 54](observation.pdf#page=116) explains why pairs suffice. In a connected product of transpositions contributing at leading order, there are exactly two cycles. A surviving term must put each cycle in its own group. For every smooth sum of box contents with a prescribed list of multiplicities, this yields a limiting distribution assembled from geometric, exponential, Poisson and normal variables. The [example on page 117](observation.pdf#page=117) holds the total, dimension and largest size fixed while changing the limiting distance.

[Theorem 53](observation.pdf#page=114) gives an exact criterion for asymptotically perfect discrimination. It requires $(n-M)/D$ to diverge. For two equal groups of size $m$ with $m/D$ diverging, the remaining overlap is asymptotic to $((D-1)/m)\log(m/(D-1))$.

[Theorem 50](observation.pdf#page=110) instead samples hidden labels, with up to $K$ pointers in each record. It compares a persistent frame with independent resets uniformly in $K$, allowing rare flags and arbitrary dependence within bounded words. Two applications follow on [page 112](observation.pdf#page=112).

* For the single active chain when two records can span a variable diagram, the entire optimized sample cost is of order $\sqrt D+D/\sqrt{\binom{2K}K}$. This includes the regime where three or more records meet the same diagram.
* For a single hidden label per record, drawn from half an alphabet, increasing the repetitions first improves detection. Around $\sqrt D$ records a repeated label becomes likely. With many more repetitions, even the small overlaps of independent directions become detectable.

## The direction of time and entanglement

For a concrete entry point, imagine being shown two consecutive states of a stationary process, with their names scrambled once and kept that way. You know the process and have to decide whether the samples were played forward or backward. [Page 61](observation.pdf#page=61) gives two examples where the first possible clue appears at the same time. Turning that clue into a reliable answer can take more than 107 million times as many samples in one as in the other.

The quantum question uses those same transitions. Their probabilities specify the squared amplitudes of a state held by two recipients and a helper. How much can the recipients do with the state when they know it, and how much of that capability can an observer infer without knowing the local bases?

## Same number of quantum pointers, different sample costs

[Page 104](observation.pdf#page=104) compares two ways to prepare the records in the five-step example below. Each independent record has three steps, four positions and the same total number of quantum pointers. All four positions are observed in both designs. The unknown bases persist across records.

* An even allocation takes order $D^{2/3}$ records to reach error at most $1/3$ in each direction.
* Moving the extra copies to a single position in each of two batches brings this down to order $\sqrt D$. This is optimal even with readable labels.

The saving is a factor of order $D^{1/6}$ at the specified budget, which grows logarithmically with the number $D$ of labels per color. The two batches put their extra copies at different times chosen in advance, so they can be compared at the same place in a proposed path. Each independent record comes from the same stationary process in both experiments. The source supplies all copies before measurement.

The local symmetric test of two collections of identical preparations and the reciprocal binomial pass probability on orthogonal inputs are [known results](https://arxiv.org/abs/0712.1616). The question here is whether **any** joint measurement can recover time direction from many records whose correct partners are unknown. The probabilities in the diagram on page 104 concern a single comparison under mismatches. They are separate from the error probabilities of the full decision.

[Theorem 46](observation.pdf#page=103) optimizes the placement for any fixed number of records needed to span a variable diagram. The best leading threshold in total copies per record depends just on this number of records. [Corollary 47](observation.pdf#page=105) gives the coefficient by an entropy optimization, including its limit as the number of records grows. [Theorem 45](observation.pdf#page=99) covers several imperfect comparisons simultaneously. It gives matching estimates down to the scale where extra records visiting the same diagram cease to be rare.

[The finite matrix argument on pages 100–102](observation.pdf#page=100) is a useful place to audit the proof. Choosing which comparison to inspect can leak the hidden assignment. The fixed even-parity diagrams must first be put in the same track coordinates. This is possible without changing the averaged experiment. The calculation then keeps the indicator of the selected comparison inside the original probability sum. Conditioning on the chosen comparison and assuming the partners are still uniform would generally fail. The [Lean proof](Extensions/ObservationLift.lean) checks the trace norm estimate under the stated assumptions on the representation and the surviving terms.

## A test with only three transition probabilities

[Theorem 40](observation.pdf#page=81) asks how much of the effect survives with no finely balanced transitions. All nonzero probabilities are $1/8,3/8,1/2$. In every chain the entropy production rate is $(\log 3)/10$ nats per step. The entire forward conditional state is the same. Every cut spectrum agrees between directions. Forward Bell success is $5/12$ and backward success is $5/36$. Deciding which probability applies is therefore a test of time direction. The reader knows the chain and the unknown is its direction.

Take the five-step example on $2D$ states. The two chains agree in each direction on every collection of observations totaling at most four steps. Both first distinguish forward from backward at three. The table gives growth orders for independent records at error at most $1/3$ in each direction. The names or bases stay fixed across records.

| What the reader sees | 1 step | 2 steps | 3 or 4 steps | 5 steps |
| --- | --- | --- | --- | --- |
| First chain, readable names | $D^{4/5}$ | $D^{2/3}$ | $\sqrt D$ | 1 |
| First chain, fixed number of quantum pointers per position | at least order $D$ | at least order $D$ | $D$ | 1 |
| Second chain, readable names | $D$ | $D$ | $D$ | $D$ |
| Second chain, quantum pointers | at least order $D$ | at least order $D$ | $D$ | $D$ |

Here 1 denotes bounded sample count as $D$ grows. Five steps in the first chain expose many repeated instances of the same directional bias. In the second, the only detectable bias is at one end. Even with readable names, records of length $L$ there have cost of order $1+D/\sqrt L$. For $L\ge3$ just the ordered colors attain this bound. Larger families allow an arbitrary finite list of different exponents at the same forward source.

**How many copies can make up for a shorter path?** The source can supply $r$ identical pointers per position. In the first chain the following quantities determine whether a quantum measurement can recover the readable order in the table.

| Steps per record | Readable sample order | Quantity that must be at least a constant times $D$ |
| --- | --- | --- |
| 1 | $D^{4/5}$ | $\binom{2r}{r}$ |
| 2 | $D^{2/3}$ | $\binom{2r}{r}$ |
| 3 | $\sqrt{D}$ | $\binom{2r}{r}^2$ |
| 4 | $\sqrt{D}$ | $\big((3r)!/(r!)^3\big)^2$ |
| 5 | Bounded | Colors suffice |

[Theorem 43](observation.pdf#page=91) treats the case of two records. The three-step test joins their two common positions. With four steps a hold at each end of the overlap supplies another copy there. The leading repetition count per position falls from $\log D/\log 16$ to $\log D/\log 729$, with explicit $\log\log D$ corrections. The proof uses a collective measurement of a sum of projections and leaves part of the intermediate sample curve open.

[Theorem 44](observation.pdf#page=95) covers three or more records. To span $b$ steps with $q=\lceil b/L\rceil$ records, divide the extra $qL-b$ steps as evenly as possible among the $q-1$ joins. The shortest overlap then has $a=1+\lfloor(qL-b)/(q-1)\rfloor$ positions. The quantity that decides whether the readable order is attainable is $\binom{2r}{r}^a$. Even with arbitrarily chosen overlaps an observer cannot beat this threshold. Check the [hidden matching argument](observation.pdf#page=97), especially the disclosure of all but one join without disclosing its partners.

[Theorem 41](observation.pdf#page=87) gives a more general reason for the cost at a fixed number of pointers. Each record is a bounded word of basis vectors with colors and possibly a bounded classical tag. Any particular colored label occurs with probability at most $A/D$. For $k$ independent records the trace distance between using one persistent set of Haar bases and freshly drawn bases in every record is $O(k/D)$. This allows repetitions and even a report of all within-record equalities. Its constant depends on the maximum word length and alphabet of tags. It places no restriction on the number of different words that may use a label.

## When can more access replace more repetitions?

In [Section 12.7](observation.pdf#page=41), one recording can follow a path for at most $L$ steps. At each position it carries $r$ copies of the pointer for that vertex. Pointers for different vertices of the same color are orthogonal. Their bases are unknown but stay fixed throughout the experiment.

Each forest has $d$ vertices of each color. With $k$ independent records a first signal requires exactly $kL\ge d$, regardless of $r$. Reliable detection at the **same order of sample count as readable labels** has the following leading threshold. Put $p=r(L+1)$ and compare it with

$A_d=\frac{\log d}{\log\log d}.$

For every fixed $\eta>0$, $p\ge(1+\eta)A_d$ suffices. At $p\le(1-\eta)A_d$ the ratio of the required sample counts diverges. More generally we derive the lower bound

$\Omega\left(\frac dL\left[\log(2+d/L)+d^{1/p}\right]\right).$

[The reconstruction proof](observation.pdf#page=43) uses a common measurement to group likely partners, gaps in sampled paths to bound the risk for each physical window and fresh registers to validate the proposed groups. It uses large collective measurements. The critical window and efficient implementation remain open.

[Section 14](observation.pdf#page=64) returns to one pointer per endpoint in a fully mixed diagram with an odd number of reversing columns. For a common strength $\lambda$ and $d\lambda^2/\log d\to0$, the Haar and readable experiments have the same leading threshold of $2d\log d/\lambda^2$ independent conditional edge samples. At $\lambda=d^{-1/10}$ this fails. The calibration cost can dominate when the signal is stronger. Theorem 34 also gives a necessary and sufficient condition for the sharp transition at $2dH$ in heterogeneous diagrams with $H/d$ tending to infinity. Here $H$ is the maximum over sorted strengths below. When $H$ is much smaller than $d$ the general bounds still leave a gap.

## When the positions of weak crossings matter

[Theorem 37 on page 74](observation.pdf#page=74) tests the limit of the preceding threshold prediction. Take the same list of transition strengths and either separate the weak crossings or put them in adjacent pairs. For both arrangements, the entropy production rate, all cut spectra and the full signed difference at the first possible order agree. The two forward tables can differ.

At a specific common sample count, both readable-label tests become almost perfect. The unknown-basis quantum test becomes almost perfect when the weak crossings are separated, and approaches random guessing when they are paired. Adjacent weak crossings share an intermediate qubit with an undetermined axis. The result applies for weak strengths $\lambda$ satisfying $d\lambda^2(\log d)^2\to0$. For example, at $\lambda=1/d$ the comparison takes order $d^3\log d$ samples. Its proof places the available quantum information between an explicit measurement and a classical experiment from which the quantum state can be prepared. It is an asymptotic separation inside a narrow transition window. It does not claim that moving any two transitions has this effect.

[Corollary 39](observation.pdf#page=80) lets an observer learn selected local axes. An axis means the two vertex projections of the intermediate qubit, without naming either track. With $q$ weak pairs, let $h$ count the paired positions whose intervening axes remain unresolved. At the common budget of Theorem 37, if $h\sqrt{\log q}/q$ tends to $x$ then the best trace distance tends to $\exp(-x/\sqrt{\pi})$. A distance of zero means chance performance. A distance of one means a perfect decision. This gives a precise exchange between copies and access to particular reference frames. These unordered references preserve the exact first signal. The law assumes the specified blocks with no run of more than two consecutive weak crossings.

## The same first signal can cost exponentially more to use

[Section 13.9](observation.pdf#page=59) gives two connected stationary processes with the same entropy production per step, $(\log 3)/12$ nats. They have the same forward quantum source, all the same cut spectra and the same optimal Bell success. Even the **entire first difference** between forward and reverse averaged states agrees. For both, a one-step observer first sees a difference at exactly $d$ samples.

How many independent samples let an observer tell the time direction with error at most one third? Let $d=3m$ for odd $m\ge3$ and $\epsilon=\tfrac12(2/3)^{2m-2}$.

| Information available | Process X | Process Y |
| --- | --- | --- |
| Anonymous one-step records | $\Theta(d\log d)$ | $\Theta(d/\epsilon^2)$ |
| Conditional edges, anonymous readable labels | $\Theta(d\log d)$ | $\Theta(d/\epsilon^2)$ |
| Quantum sources, unknown bases, arbitrary collective tests | Between orders $d^{3/2}$ and $d^2$ | $\Theta(d/\epsilon^2)$ |

Every nonzero transition has probability at least $1/8$. The exponential cost comes from an exponentially small **difference** between two probabilities on a symmetric crossing. The transition weights therefore require increasing precision. For [**180 states**](observation.pdf#page=61) and one-step anonymous records at error at most one third, X needs at most 4,500 and Y at least 485,023,466,611 records. This is a lower bound of 107,782,992 on the ratio of their optimal sample counts. The finite upper bound is for readable labels. Two independent exact calculations check the majority error, including the random number of visits to a given crossing. The reader knows which process is being tested. The unknown is whether the data run forward or backward. A classical record does not itself supply entanglement.

### When is detection even possible?

A single crossing in the model of Section 13 ties the known-source Bell success gap to entropy production. With several crossings, only the parity of the time-asymmetric ones survives a consistent exchange of track names. Two processes can have equal positive entropy production, identical forward operating tables and the same cut spectra, yet the time direction can be detectable in one and invisible forever in the other.

In a single diagram with odd parity, sort the inner strengths as $u_{(1)}\le \cdots \le u_{(d-2)}$. With anonymous readable labels and independent stationary records of $L$ steps, the first signal occurs precisely when $kL\ge d$. The sample count at error one third is of order

$$1+\frac{d}{\sqrt L}\log\left(2+\frac{d}{\sqrt L}\right)
+\frac dL\max_j \frac{\log(1+j)}{u_{(j)}^2}.$$

This separates the distance the walk must explore from the effort of resolving its track choices. The helper spectrum recovers these strengths in one diagram. Joining two diagrams shows why that inference needs its hypotheses. In the many-weak-crossing regime Section 13.8 gives the sharp constant and limiting probability curve for readable labels.

## The claim to test

Two laboratories receive a known pure source and want a maximally entangled vector of their full local dimension. There are $h$ separate helpers. In a different experiment an observer gets $k$ identical preparations with unknown local bases held fixed across the preparations. All collective measurements are allowed.

Fix any finite $k$. One source can deliver the full Bell state with certainty. Another can have the same eigenvalues across **every** cut, agree on **every** such $k$-copy observation, and approach the following worst possible squared fidelities. We now make all those spectra flat on their supports, including a completely uniform joint helper marginal.

| Separate helpers | Infimum for the second source |
| ---: | ---: |
| 1 | $1/2$ |
| 2 | $1/4$ |
| 3 | $1/8$ |
| $h$ | $2^{-h}$ |

The guarantee holds even if every outcome counts. The examples approach it even if the second source can select its most favorable outcome regardless of probability. The examples change with $k$ and can require enormous dimensions. They need a fixed partition into laboratories. Joining helpers can improve the guarantee for the very same state.

## Why the dimensions matter

For fixed $h$ and $k$, our proposed sharper law for terminal dimensions *at most* $d$ is
$2^{-h}+\Theta_{h,k}(1/\log d).$

This predicts a real cost to pushing the effect further. To get within $\epsilon$ of the worst possible fidelity, the terminal dimension must grow exponentially in $1/\epsilon$. The constants currently leave a wide range. The lower bound comes from a different question. If the fidelity gets close to that floor, how many classical bits could the same matrices encode in a quantum register while letting us read any single bit later?

The same argument predicts that over complex matrix spaces of noncommutative rank at most $d$, the largest possible ratio of noncommutative rank to ordinary rank is $2-\Theta(1/\log d)$. The exterior examples giving the approach to 2 are due to [Derksen and Makam](https://arxiv.org/abs/1606.06701). The quantitative reverse estimate is among the claims to scrutinize.

## A first difference can be too small to use

For a single helper, assume that all three local density matrices are uniform. We derive a lower bound proportional to the terminal dimension for distinguishing any two such sources with a fixed advantage in the unknown-basis experiment. This holds even with arbitrary measurements on all copies together. At any fixed helper size we get a matching order for the operational gap. This is a different question from the first order at which two density matrices cease to be identical.

There is also a concrete exchange between access and repetitions. In a pair of forests of paths, let $d$ denote the number of vertices of each color, $L$ the maximum length of one recorded path in edges and $k$ the number of records. A first difference exists exactly when $kL\ge d$ in the stated observation model. If the bases reset too often, arbitrary repetition stays blind. With persistent relabeled vertices the bounded-error order is $(d/L)\log(2+d/L)$. The same order holds for Haar bases when the recorded length is at least a sufficiently large multiple of $\log d$. At $L=1$, Section 12.6 proves an $\Omega(d^{3/2})$ lower bound in full Haar bases. This gives a polynomial separation from the labels. The proof removes rare histories with very high multiplicities, cancels the small components exactly and counts pairs of the surviving histories.

## Where to start checking

- Section 7 is small. Each terminal has dimension 8 and there is a three-dimensional helper. The first three orders agree. The fourth order separates the pair. One gives the exact target every time. The other cannot exceed $7/8$ even with postselection.
- Sections 4–6 contain the most delicate inference. Phase labels on disjoint permutations isolate individual contraction graphs. The Clifford and exterior terms agree to leading order because the maximum number of index labels gives a disjoint basis for a binary cycle space. Check that the signed corrections really do give physical sources of equal dimensions.
- Section 2 gives the lower bound and a version for small errors without assuming one common truncation of incompatible cuts.
- Sections 11 and 12 separate exact moment differences from reliable detection. In the smallest path example the three-copy trace distance drops from $3/16$ to $1/96$ when unknown permutations are replaced by unknown quantum bases.
- Section 3 sharpens the guarantee by using the ranks of the helpers’ marginal states. Section 8 limits how long a gap can stay hidden with fixed ranks and gives an extra guarantee at three copies. Section 9 derives the dimension bound via a quantum random access code. Section 10 applies it to the ratio of noncommutative and ordinary matrix rank.

The work extends the questions in [graph entropy](../../notes/graph.tex) and [separate helpers](../../notes/assistance.tex). The underlying results on stochastic rank, local invariants, operator spaces and matrix blow-ups have their own authors. The references and the division of contributions appear in the proof. Neither an established priority claim nor an independent human review is implied.

## A link to matrix substitutions

Section 10 takes up a question suggested by [OpenAI's matrix substitution list](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Polynomial-Hitting-Lists-for-Noncommutative-Rational-Formulas-September-24-2026/build/sections/rank.tex). How much of that rank must appear when substituting ordinary integers? The proposed bound uses a list of $O(m^4)$ tuples with entries of size $O(\sqrt m)$, depending only on the number of generators $m$, and holds for arbitrary rectangular sizes. It is unconditional. Any use of the separate OpenAI algorithm to supply an exact noncommutative rank depends on its own hypotheses. The comparison with [earlier work on rank approximation](https://eccc.weizmann.ac.il/report/2026/185/) matters because a constant-factor witness from a short list was already known.

[The generator](rank_list.py) tests the moment identities and a three-generator example where 2,488 scalar probes reach rank two and a two-dimensional matrix substitution reaches normalized rank three. Substituting integers in the whole scalar pencil cannot give rank three in this example. The example is classical. Our question concerns the uniform quantitative guarantee and the worst-case approach to rank ratio two. The list grows quickly, so inspect its count before streaming larger cases.

```sh
python3 -I -S -B rank_list.py --check
python3 -I -S -B rank_list.py --count 3
```

## Replay

From this directory, in Python 3.11 or later, run

```sh
python3 -I -S -B check.py --deep
```

This uses only the standard library. The direct computation of both 64 by 64 density matrices uses quadratic integers. A second calculation contracts permutation cycles. The deep run also checks the triangular correction on all 56 connected simple types through six copies, identifying reversed types, with no floating-point comparisons. The seed parameter of a billion plus one is evaluated symbolically using label partitions. No matrix of that enormous size is built. The script checks exact identities on small examples, including 82 contractions against a separate expansion in matrix entries and the single-cycle interpolation coordinates through five copies. The single-cycle interpolation test also preserves a check on the [initial nonuniform construction](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/f15c0f9243d3f16ae6f71eae33c40ab027ed65a0/research/observation-thresholds/observation.pdf). The later checks cover 46 capped contraction arrays, 2,446 small-block equalities, 69,680 martingale step identities, 1,329 pruned supports and four connected examples up to 108 vertices. An independent residual network checks the Bell capacities. The reconstruction checks cover 2,518 interval swaps, 264 reserved-register layouts, 75,884 interval coverage tests and 38,400 mixtures. The window and calibration checks also include 192,712 ordered window pairs, 105,764 multinomial estimates, 240 conditional spectra and all 225 ordered products of nonidentity two-qubit Pauli matrices. The spacing example checks 65 exact coefficients of the Gaussian formula against a noncentral chi-square expansion and verifies 508 strength and nominal support configurations. The spin-law checks compare 480 block masses and 3,780 preparation eigenvalues with exact spectra. The fixed-probability family is checked on 12 chains with 48 flow comparisons. The negative control finds 3,616 discrepancies among 14,396 exterior entries if the coordinates are left unaligned, and none after the fixed relabeling. The tests cover 2,854 colored equality patterns, 11,729 permutations with flags, 14,690 pairs of layer walks grouped by counts, 54 overlap maxima and 18 gated two-record tests. The checks for more records cover 45,176 layer profiles of minimal covers, 108 tests of the weakest join, 7,670 partial matchings and 18 weighted gates. The allocation checks compare 10,316 placements and 160 optima. The direct calculation for six index-dependent masks enumerates 87,904 pairs of histories. Three rotated qubit bases give a separate check of 96 projection probabilities and 144 products sharing one register, including the displayed 1/36 and 1/252. The distinct-column calculation tests 1,521 spectral laws including repeated parameter settings and compares 132 of them with direct enumeration covering 40,038 nonidentity cosets. Separate calculations check 10,320 individual two-row weights and likelihoods, 30 comparisons with revealing a largest vector, and 65 leading cumulants by finite differences. At unit scale 49 of the 65 full cumulants differ from the leading prediction. The tests also construct both posterior transitions in 306 finite examples, compare 1,836 prior risks and check the likelihood decomposition for 6,696 first-row terms, including 6,438 with positive displacement.

The loop tests enumerate 497,040 transitions for 2,192 graph and phase choices. They check the inverse comparison in 24 calls covering 12 distinct matrix pairs, the local basis contractions on 21,824 lists of outcomes, and the spectra and one-laboratory deletions of 12 pairs of five-laboratory states. The tests include 2,274 pairs of Weyl outcomes, 8,946 contraction terms below the fourth order, 8,848 readout assignments and nine determinant cancellations. For the arbitrary-order example they cover 1,705 signed power sums, 2,972 binary codes, 4,282 partial contractions, 90 moment tests and 1,044 interpolation identities. An executable test at fixed order cannot replace the proof for all orders.

The PDF can be rebuilt with Tectonic and its standard TeX bundle from this directory. The dedicated workflow also compiles the TeX source using a checksum-pinned Tectonic release, inspects the final log and requires the rebuilt PDF to match the committed bytes. The local Windows and hosted Ubuntu rebuilds matched at the same epoch. The supplied PDF is a working document outside the project's registered manuscript set. No article has been submitted from this work.

```sh
SOURCE_DATE_EPOCH=1797206400 tectonic --untrusted --keep-logs observation.tex
```

Research directed by Willy Nilsson, with mathematical development by ChatGPT/Codex and Claude Fable 5.2, and review and refinements by GPT-6.3 Astra. The work is part of the task [on observation thresholds](../tasks/2026-12-14-observation-thresholds.json).

## What Lean checks

[ObservationRank.lean](Extensions/ObservationRank.lean) treats an arbitrary finite tuple of square complex matrices, with both matrix sums of squares equal to the identity. If every scalar linear combination has rank at most $r$ in dimension $n$ and the tuple has $m$ generators, it proves

$$n(m+1)\le 2mr.$$

The proof uses the actual Hermitian spectrum and a finite fourth-moment calculation on fourth roots of unity and the individual generators. It takes no moment inequality as an assumption. The generic division algebra step, scaling to a normalized tuple, the quantum protocol, the interpolation argument and the main sharp infimum remain written proofs.

[ObservationSequence.lean](Extensions/ObservationSequence.lean) treats an arbitrary list of binary measurements by orthogonal projections on complex matrices. The results include an exact sum over ordered outcomes, a reread-error bound, and the commutator estimate for a product of two partial isometries. It also proves an ordered projection union bound and, for finite ensembles on their joint support, constructs one physical measurement whose error for each grouping of the hidden histories is at most twice that of any measurement for that grouping alone. The simultaneous guarantee is on the separate error probabilities. It lets us use the same measurement for all possible anchor questions in Section 12.8. The passage from that estimate to the recovery of the whole graph is written. The module derives the finite-dimensional binary Helstrom optimum and the optimal success probability for the parity of two independent fair hidden bits, allowing any joint binary measurement on actual complex density matrices. This is the quantum parity step of Section 15. The reduction from observations in an unknown frame to the independent sign experiments remains written. The random matrix argument and entropy encoding remain written proofs.

[ObservationParity.lean](Extensions/ObservationParity.lean) treats the finite sums over signs, the formula for the posterior bias, the even-route weight, and the exact minimum over singleton cuts. The graph correspondence, trajectory estimates and quantum protocol remain written arguments.

[ObservationAlignment.lean](Extensions/ObservationAlignment.lean) starts with two actual local unitaries. It shows that one distribution on pairs of permutations represents both the measured diagonals and the squared Hilbert–Schmidt distances. It proves separation and a quadratic bound on the error in a score given hypotheses on the nominal table. It also proves that a bound on the squared errors on every short interval suffices for a normalized real matrix chain to retain its orientation at arbitrary length. The construction of the statistical tests and the application to the specific connected chain remain written arguments.

[ObservationSpin.lean](Extensions/ObservationSpin.lean) checks the real integrals behind the spin comparison at arbitrary positive qubit eigenvalues and every symmetric-power occupation. It proves equality of the measurement mass and the sum of prepared occupations. The representation theory, azimuthal average and relative normal approximation are written steps.

[ObservationMatching.lean](Extensions/ObservationMatching.lean) starts with two uniform injections that specify the endpoints of a random matching of size $m$. It derives the inclusion probability of an ordered list of $s$ prescribed links, computes the normalized sum of squared probabilities and proves its exponential bound for all nonnegative weights. The conditional reduction from the quantum records to this matching experiment remains written.

[ObservationLift.lean](Extensions/ObservationLift.lean) proves the finite group estimate for a Hermitian matrix $X$ in the span of a unitary representation $U$. If averaging over an internal subgroup $H$ fixes $X$ by left multiplication, then

$\lVert X\rVert_1^2\le |H|^{-1}\sum_{g}\lvert\operatorname{tr}(U_g X)\rvert^2.$

It constructs the sign of $X$ in that span and controls the coefficient norm even when some irreducible representations are absent. It then proves the masked bound $4C\eta$ on the squared trace norm from identification of the target tuple, its original probability bound $\eta$, and a count of at most $C|H|$ surviving permutations per retained history. The Haar representation argument, selection of the cuts, equality of disclosure laws, trajectory cancellation and verification of the count hypotheses for this model remain written.

The same module proves `Extensions.ObservationLift.column_norm`. For a Hermitian difference in the representation span with the stated support and coefficient bounds, it gives a squared trace norm at most $2(nz)^2$ when $0\le nz\le1/2$ and $z\ge0$. This includes the support count for permutations of arbitrary finite sets. The Haar calculation giving $z=2/D$, the identification of the lift multiplicity with the product of factorials, and the limiting experiments are written proofs.

[ObservationComparison.lean](Extensions/ObservationComparison.lean) treats the finite step on [page 122](observation.pdf#page=122). It constructs stochastic maps between two finite posterior laws in both directions. It proves that the binary risks are optimal over randomized tests and bounds the square of each conditional total variation error by the largest risk difference at complementary grid points. The laws can have zeros at different points. The common grid, normalized mixture masses and posterior mean one half are stated inputs. The quantum reduction to these laws, the asymptotics and the relative coupling on rare shapes are written.

The same file checks `phase_guess` for two complex terminal matrices at each transcript and arbitrary nonnegative prior-weighted responses. Its input includes the orthogonal character table condition. It derives the bound for actual amplitude sums and constructs the guesses. It also checks `blind_assignments` for explicit finite rational labels at arbitrary $k$. The latter does not require independence of the responses across cycles. The optimal label count uses a different, real-valued construction and remains written.

The module also proves `certified_root` and `matched_unmatched` on an arbitrary finite maximum-norm box. It derives the secant estimate for powers, the contraction and the next-power inequality, starting from the finite arithmetic tests of Section 21.9. The concrete instance uses the separate Python check described above.

The [separate check](../../.github/workflows/observation-thresholds.yml) uses the repository's locked toolchain. From the repository root with its mathlib cache available, run

```sh
lake env bash research/observation-thresholds/lean.sh
```

This compiles with warnings treated as errors, checks all 102 named axiom reports and runs fresh kernel replay. These modules stay isolated from the registered release audit.
