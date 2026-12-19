# Rational abc: statement audit, proof reconstruction, and an effective Fermat–Catalan bridge

Research checkpoint: 15 December 2026, Europe/Stockholm. Prepared by ChatGPT under Willy Nilsson's direction. The upstream mathematics belongs to Levent Alpöge, the anonymous collaborator, and Claude; the independent verification is Andrew Sutherland's. The mathematical implication abc ⇒ Fermat–Catalan is classical. Our contributions here are corpus reconstruction, explicit constant extraction, independently written downstream Lean proofs, and a symbolic bound comparison utility.

## 1. What the rational statement actually says

Write \(T_0(x)=x\) and \(T_{h+1}(x)=2^{T_h(x)}\). The inspected statement is

\[
\forall n\in\mathbb N,\quad
c\le T_3(12n+90)\operatorname{rad}(abc)^{1+1/(n+1)}
\]

for positive integers \(a,b\), \(\gcd(a,b)=1\), and \(a+b=c\). The radical is the product of distinct natural prime factors. There is no unproved conjecture among the hypotheses. The \(n\)-quantifier supplies arbitrarily small positive exponents, with explicit constants.

The solution is `w072955.w765667` in `Statements/AbcInequalityRationalsProved.lean`. That wrapper identifies its definitions with the internal ones by definitional equality and invokes `w439130.w398142` in `P/M51623.lean`. Sutherland reports a 2,511-module, 324,565-line project import closure for this target and successful statement comparisons and kernel checks. This is his verification report, not a fresh local replay of that closure.

Sources: [published statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/AbcInequalityRationals.lean); [target verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html); [proof wrapper](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean).

## 2. Independent statement correspondence

I read Sutherland's ABC bridge and compared its copied Formal Conjectures definitions with `FormalConjectures/Wikipedia/ABC.lean` at commit `dafc97c4`. The natural radical, logarithmic quality, and the three mathematical predicates agree. The bridge first chooses an integer \(n\) with \(1/(n+1)<\varepsilon\), then transfers the published inequality to the arbitrary-real-exponent version. It obtains finiteness by applying a smaller exponent and bounding the radical of every exception. Finally it translates the logarithmic quality condition.

A small but real formal issue is handled: coprimality is stated in Formal Conjectures using the *set* \(\{a,b,c\}\). If \(a=b\), that set loses a repeated element. Positivity and \(a+b=c\) nevertheless force \(a=b=1\) under the remaining pairwise-coprimality assumption. The bridge proves this explicitly.

This gives strong evidence that the rational result is ordinary abc, with additional effectivity. The bridge is a theorem about an explicit hypothesis; the upstream proof must be supplied to obtain its conclusion. I have not independently recompiled Sutherland's bridge against its original toolchain.

Sources: [bridge source](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.lean); [compiler output](https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ABCBridge.log); [independent conjecture formulation](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c4/FormalConjectures/Wikipedia/ABC.lean).

The published statement-only copy has a placeholder theorem. The proof archive's statement module contains definitions and does not include that placeholder. The separately named proved target is what Sutherland's axiom audit checks.

## 3. A compact reconstruction of the abc route

The following is a source-level reconstruction of major interfaces, not a complete human proof. It follows actual theorem applications rather than treating every imported module as a used dependency.

| Stage | Exact source boundary in project-11 | Mathematical role visible in the definitions/proof |
|---|---|---|
| Finite tensor obstruction | `P/M32970.lean`, proposition `w357961.w026558`; proof `P/M91195.lean`, `v810778.w423685` | A four-cycle contraction of signed tables cannot approximate a scaled crossing-equality tensor modulo integers with exponentially few summands, at infinitely many sizes. |
| Arithmetic model existence | `P/M14770.lean`, `w439130.G.w148654`; `P/M27266.lean`, `w811547` | The tensor obstruction feeds an abstract arithmetic model with local prime and reduction data. |
| Arithmetic structure | `P/M32461.lean`, `w357961.v746865` | A rational structure equipped with local prime filtrations, residue-field structures, reduction maps and quantified defects under integer matrix maps. |
| Degree/entropy functional | `P/M33392.lean`, `v622112`; existence in `P/M55384.lean`, `w378748` | An additive, nonpositive degree function with a binary-entropy lower bound on basic objects, local-defect corrections for integer maps, and a coordinate-cut inequality. |
| Linear-functional construction | `P/M65603.lean`, `w773256.w079990` | Constructs an invariant functional satisfying an organized family of linear inequalities. |
| Controlled arithmetic lifting | `P/M54950.lean`, `E.w969710.w734085`; proof `P/M98521.lean`, `w323943` | Transfers degree-controlled data through primes and Witt-type constructions with explicit scale bounds. |
| Abstract rule metric | `P/M67108.lean`, `w877795`, `w779380`, `w903476` | Introduces nonnegative directed lengths with triangle/intersection inequalities and incompatible upper/lower bounds when polynomial evaluations have prescribed behavior. |
| Robustness under perturbation | `P/M56765.lean`, `w763049` | Rescales thresholds and errors, transporting metric inequalities while maintaining a positive margin. |
| Polynomial vanishing principle | `P/M56484.lean`, `v285448`; assembly in `P/M12451.lean`, `w269760` | Given bounded-height polynomial relations and coprime polynomial values, produces a prime at which all members of an iteratively generated space vanish. |
| abc contradiction | `P/M41697.lean`, `w466079`, `w252312` | A hypothetical triple with too small a radical constructs a polynomial forced to vanish by the general principle but nonvanishing by the specialized algebra. |
| Explicit output | `P/M12451.lean`, `w070138`, `w489035`; `P/M95433.lean`, `w053171`; `P/M51623.lean` | Converts the height threshold into explicit tower constants and a continuous logarithmic error estimate. |

The literal dependency from the abc assembly to the tensor obstruction is particularly useful. `M35315.w292493` obtains `G.w148654`, then an arithmetic model, then a degree functional. `G.w148654` explicitly invokes the obstruction proved in `M91195`. This establishes more than a superficial resemblance with the ERH proof investigated in parallel: the same underlying obstruction is used in the abc argument.

Some degree axioms are already readable without decoding the entire archive. If \(m(U)\) denotes its dimension-like mass, the basic lower bound is \(\deg(U)\ge-h_{\mathrm{bin}}(m(U))\), where \(h_{\mathrm{bin}}\) is binary Shannon entropy using natural logarithms. Integer matrix maps introduce prime-weighted local defects and logarithmic matrix-size costs. A coordinate cut carries a dimension-times-\(\log 2\) loss. These are concrete candidates for a human-readable dictionary linking the finite tensor statement and arithmetic height estimates.

All source paths above are under [the project-11 source directory](https://github.com/Deicyde/alpoge-dec14/tree/main/Arithmetic/project-11/src). The original tarballs and hashes are at [Sutherland's source archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). The finite tensor model is restrictive: signed entries, dyadic scaling, a specified cycle, modulo-integer approximation, and an infinitely-often size quantifier. Applications to unrestricted tensor networks or physical laboratory models need additional bridges.

The parent investigation found a potentially relevant readable manuscript, *Arithmetic tensor geometry*, in OpenAI's December 11 releases. The common technique identified here must be compared with that literature before claiming new mathematical ideas or independent invention.

## 4. A useful supporting theorem absent from the headline statement

The same terminal proof module also proves `w439130.w319647`, whose proposition is `w351061.w704086` in `P/M23522.lean`. Set

\[
L(c)=\log_2\log_2\log_2 c.
\]

For a primitive positive abc triple, when \(c\ge4\) and \(L(c)>78\), it states

\[
\log c-\log\operatorname{rad}(abc)
\le \frac{12\log c}{L(c)-78}.
\]

This complementary estimate exposes an explicit rate at which the relative logarithmic radical deficit tends to zero. It can be more convenient than selecting a discrete epsilon. It is not uniformly numerically stronger than every consequence of the published inequality.

Sources: [auxiliary statement](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-11/src/P/M23522.lean); [proof](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-11/src/P/M51623.lean); [conversion](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-11/src/P/M12451.lean).

## 5. Completed downstream result: effective Fermat–Catalan

Suppose

\[
x^p+y^q=z^r,
\qquad x,y,z>0,\quad\gcd(x,y)=1,\quad p,q,r\ge2,
\qquad \sigma=1/p+1/q+1/r<1.
\]

The elementary reciprocal-gap lemma gives \(\sigma\le41/42\), with equality at the signature \((2,3,7)\) and its permutations. For \(C=z^r\), prime support and positivity give

\[
\operatorname{rad}(x^p y^q z^r)\le xyz\le C^\sigma.
\]

Choose \(n=41\) in the published abc inequality. Then \(K=T_3(582)\), \(\varepsilon=1/42\), and

\[
C\le K C^{(43/42)(41/42)}=K C^{1763/1764},
\qquad\boxed{C\le T_3(582)^{1764}}.
\]

This proves finiteness of the *power-value triples* \((x^p,y^q,z^r)\), uniformly over all hyperbolic exponent triples. Counting values is essential: a base equal to one has arbitrarily many exponent representations. If all bases are at least two, each exponent is bounded by the base-two logarithm of the value bound, so a finite search over sextuples also follows.

The old implication is explicitly documented in Darmon–Granville's paper, including the reciprocal gap. Their presentation chooses \(\varepsilon=1/83\); the much smaller effective constant available at \(n=41\) makes a different epsilon preferable here. We have not discovered a new qualitative Fermat–Catalan theorem. We have produced a checked, explicit integration of the newly supplied constants into that classical consequence.

Primary historical source: [Darmon and Granville, *On the equations z^m=F(x,y) and Ax^p+By^q=Cz^r*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/paper.pdf), introduction and section 5b; [published article](https://doi.org/10.1112/blms/27.6.513).

### A better uniform value bound from the auxiliary theorem

Use the continuous estimate of section 4. Since \(\log\operatorname{rad}\le\sigma\log C\), division by the positive \(\log C\) gives

\[
1-\sigma\le\frac{12}{L(C)-78}.
\]

Consequently \(L(C)\le78+12/(1-\sigma)\), including the case \(L(C)\le78\). At \(\sigma\le41/42\), this yields

\[
L(C)\le582,
\qquad\boxed{C\le T_3(582)}.
\]

For \(C\ge4\), the three logarithms can be inverted monotonically; smaller values are automatically below the displayed bound. The pure algebraic threshold extraction is also Lean-checked. The full composition from the upstream auxiliary theorem to this stronger value bound is currently a written derivation rather than a single compiled downstream theorem.

These constants give mathematical effectivity. They are vastly beyond feasible exhaustive computation. A complete list of solutions and nonexistence assertions such as Beal remain separate tasks.

## 6. What our Lean file verifies

`lean/EffectiveFermatCatalan.lean` contains 247 lines of independently written Lean. The completed checks include:

- `reciprocal_gap`: all unordered natural signatures in the stated domain have reciprocal sum at most \(41/42\).
- `effective_fermat_catalan`: the complete elementary radical argument and explicit value bound, assuming `ExplicitABC`.
- `fermat_catalan_values_finite`: finiteness of the set of power-value triples, assuming the same explicit hypothesis.
- `uniform_continuous_threshold`: the algebraic extraction of the triple-logarithm threshold 582.

The file compiled successfully under Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Each listed theorem's axiom report contains exactly `propext`, `Classical.choice`, and `Quot.sound`. There are no placeholders in the source.

`ExplicitABC` is an explicit theorem argument, matching the inspected mathematical statement. This package has not recompiled the original proof or connected it in one binary build. The original archive uses Lean 4.34.1 and Mathlib `d13f23b7`. A next integration step is a minimal wrapper on that toolchain followed by a combined axiom audit. The log and exact file hash are recorded in `lean/EffectiveFermatCatalan.log` and `data/fermat_catalan_verification.json`.

## 7. Symbolic optimization infrastructure

For a fixed signature, the direct bound at a viable \(n\) is

\[
B_n=T_3(12n+90)^{1/[1-(1+1/(n+1))\sigma]}.
\]

The smallest viable \(n\) is \(\lfloor\sigma/(1-\sigma)\rfloor\). The script `scripts/effective_abc_bound.py` exactly compares all viable \(n\le41\). No tower is evaluated: if \(a\) is the outside rational exponent, then

\[
\log_2\log_2(T_3(t)^a)=2^t+\log_2 a.
\]

Its integer part and the normalized rational giving its fractional logarithmic part can be compared exactly with integer arithmetic. This avoids overflow and inaccurate floating-point ordering.

The search is complete for this particular direct-bound family. The viable \(n=41\) bound is at most \(T_3(582)^{1764}\). Every \(n\ge42\) gives at least \(T_3(594)\), which exceeds that bound: already \(2^{594}-2^{582}>11\) and \(2^{11}>1764\). Thus later parameters cannot improve the answer.

Representative outputs are saved in `data/effective_abc_bound_examples.json`. For \((2,3,7)\), the best direct parameter is 41. For \((2,3,8)\), it is 23, giving \(T_3(366)^{576}\). The auxiliary continuous bound helps in both cases. It can be weaker elsewhere: for \((5,5,5)\), the direct \(T_3(102)^{10}\) beats the continuous \(T_3(108)\). This is why the utility preserves both alternatives.

## 8. Number-field and relative abc: preliminary semantic audit

The project-13 statements use absolute logarithmic height \(h(x)=\mathrm{logHeight}_1(x)/[F:\mathbb Q]\). Their radical sums \(\log N\mathfrak p\) over primes where \(x\) or \(x-1\) is not a unit, then divides by the field degree. The exclusions \(x\ne0,1\) are explicit. This is the expected normalized height-radical formulation.

`AbcInequalityFields` contains several strengthened uniform estimates, including

\[
h(x)\le(1+\varepsilon)\bigl(\operatorname{rad}_F(x)+\log|\Delta_F|/[F:\mathbb Q]\bigr)+C_{d,\varepsilon},
\]

with computable constants. `AbcInequalityRelative` instead tracks a relative extension degree and the base-field discriminant and degree. These quantitative distinctions deserve preservation in a human exposition. I have not produced an independent bridge for them to a separately maintained formal number-field abc statement.

Sources: [number-field statement](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean); [relative statement](https://github.com/Deicyde/alpoge-dec14/blob/main/Arithmetic/project-13/src/Statements/AbcInequalityRelative.lean); [project-13 verification](https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html).

## 9. Boundaries, provenance, and next work

The original source is publicly readable, but the mirror explicitly reports no license in the tarballs or their source pages and grants none itself. Preserve original proofs as internal research inputs and distribute original notes, source hashes, links, tools, and downstream proofs. [Mirror licensing notice](https://github.com/Deicyde/alpoge-dec14/blob/main/README.md).

The strongest next research direction is a compact, faithful explanation of the common tensor obstruction and its arithmetic realization. Independent physical applications require careful comparison of the exact tensor approximation model. For the arithmetic branch, practical progress requires reducing the huge effective constants or finding structural restrictions that admit substantially tighter estimates. For formal integration, the exact upstream-to-downstream wrapper is the next concrete gate.
