# Verified core dependency map and final scope check

15 December 2026. Prepared from the original archives. This is a source-level audit; no new compilation of the upstream proof was performed for this map.

## Evidence convention and source locators

**Source edge** means an inspected theorem body applies the named declaration or explicitly projects it from a structure. **Definition** means the inspected source states the indicated interface. **Interpretation** means a mathematical explanation of those interfaces; it is not a claim that every intervening proof has been reconstructed.

All original paths below begin with `Arithmetic/`. The authoritative archive and checksums are at <https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html>. A convenient pinned mirror locator is

`https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/`

followed by the relative project path. The investigation read the original extracted files. This note does not assume a source-code redistribution license.

## 1. Shared foundational theorem: actual use in both branches

In both `project-zeros/src/P/M32970.lean` and `project-11/src/P/M32970.lean`, `w357961.w026558` has the same definition: an infinitely-often obstruction to approximating a scaled crossing-equality tensor by exponentially few signed, dyadically scaled four-cycle contractions, modulo an arbitrary integer-valued tensor.

In each project, `P/M91195.lean`, theorem `w357961.v810778.w423685`, proves this proposition by applying

`v211985 (v816579.w091369 h) (v816579.w761452 h)`

under its negation. This is the same declaration and proof structure in the two projects. **The files themselves are not byte-identical**: `M32970` contains refactored proofs of auxiliary scaling lemmas, and `M91195` uses different surface syntax for contradiction. Therefore “the same theorem is used” is supported; “these files are identical” is not.

The next shared source edges are:

| File in either project | Declaration | Inspected operation |
|---|---|---|
| `P/M19771.lean` | `w357961.w026558.w549186` | Takes a proof of `w026558` and produces `Nonempty w039973`. |
| `P/M27339.lean` | `w357961.v174784.v452872` | Takes an element of `w039973` and proves `w016441`. |
| `P/M17294.lean` | `w357961.w016441` | Definition: nonemptiness of the intermediate arithmetic-geometric structure `v827334`. |

The interface `w039973` is defined in `P/M82827.lean`. It has a nonempty **closed** family of homogeneous Euclidean flat tensor functionals, a minimal member, and a quantified arithmetic Liouville property. Its definition does not assert that the family is compact.

## 2. ERH branch: exact source edges

Here all paths are under `project-zeros/src/`.

| File and declaration | Actual source use |
|---|---|
| `P/M44547.lean`, `w883580.w569298` | Extracts `c` from `w357961.v810778.w423685.w549186`, then applies `w357961.v174784.v452872 c`. |
| `P/M20829.lean`, `w883580.w579531` | Extracts the structure from `w569298`; follows `m.w879574.w347637`, `m'.w457598`, `P.w912216`, and `Z.w797954`; returns an arithmetic model `A : v746865` with the required local and field properties. |
| `P/M44547.lean`, `w883580.w469181` | Builds the interface `w771794` from arithmetic existence, `w357961.w378748`, universal degree bounds, and interval definitions. |
| `P/M44547.lean`, `w883580.w505422` | Instantiates `w469181` with `w883580.v602443.w256290`. |
| `P/M26845.lean`, `w883580.Field.v690086.w257672` | Builds `w568843` using `w579531`, the degree/bound fields of `w505422`, and the base-change theorem. |
| `P/M66326.lean`, `w991270` | Extracts `A` from `h.arith`, then a degree `d` from `h.degree A`, and uses both to construct arbitrarily large field-specific arithmetic parameters. |
| `P/M13249.lean`, `w528948` | Converts those parameters into the smoothed Frobenius estimate `w536640`. |
| `P/M13249.lean`, `w442776` | Calls `w991270`, `w528948`, the estimate conversion `w979540`, and `w085564`, yielding `w697485`. |
| `P/M26845.lean`, `w883580.w578280` | Explicitly applies `w442776 w257672`. |
| `P/M80051.lean`, `w920300.w591126.w012975` | Calls `w551064` with the supplied classical completed-zeta theorem and `w883580.w578280`. |
| `P/M05175.lean`, `w920300.w551064` | Applies `w930170.w012975`, the analytic final assembly in `P/M33739.lean`. |
| `Statements/ExtendedRiemannHypothesisProvedB.lean`, `w493061.w765667` | Applies `w920300.w591126.w012975`; the preceding equality of statement types is proved by `rfl`. |

Thus the cycle theorem supplies a structure used by the actual ERH assembly. It is not merely present in the import closure.

**Interpretation:** arithmetic degree estimates lead to smoothed Frobenius bounds, then holomorphic continuation of a corrected prime logarithmic derivative, a zero-free exponential on the right half-plane, and the classical functional equation supplies reflection. The compact audit describes these stages. The entire arithmetic-to-prime estimate has not yet been rewritten as an independent conventional proof.

## 3. Rational abc branch: exact source edges

Here all paths are under `project-11/src/`.

| File and declaration | Actual source use |
|---|---|
| `P/M14770.lean`, `w439130.G.w148654` | Extracts `c` from `v810778.w423685.w549186`, then applies `v174784.v452872 c`. |
| `P/M27266.lean`, `w357961.w811547` | Builds `Nonempty v746865` from the intermediate structure, through its geometric/local realization chain. |
| `P/M35315.lean`, `w439130.w873140.w292493` | Extracts the intermediate structure from `G.w148654`, obtains `A` using `w811547`, and obtains a degree `d` using `w378748 A`. It uses this degree in its arithmetic lifting argument. |
| `P/M35315.lean`, `w177196` | Applies `w292493` to supply the general rule estimate. |
| `P/M95433.lean`, `w586686` | Passes `w177196 w724269 (w213048 @lifts)` as the rule input to `w269760`. |
| `P/M12451.lean`, `w269760` | Uses its `rule` input through `w666098 w622782 L rule` in assembling the polynomial vanishing principle. |
| `P/M95433.lean`, `w053171` | Uses `w586686` to obtain the specialized inequalities, then applies `w070138` and `w489035`. |
| `P/M51623.lean`, `w439130.w873140.v942309` | Supplies the proved metric/lifting and numerical interfaces to `w053171`. |
| `P/M51623.lean`, `w439130.w398142` | Takes the first component of `v942309`. |
| `Statements/AbcInequalityRationalsProved.lean`, `w072955.w765667` | Applies `w439130.w398142`; the radical, inequality, tower, and statement identifications are separately proved by `rfl`. |

This verifies the shared core along a chain of actual theorem applications all the way to the rational abc wrapper.

## 4. Degree existence is a separate universal theorem

It is slightly misleading to draw a single arrow saying that the cycle theorem directly constructs the degree functional. The precise dependency is:

1. The cycle theorem supplies the geometric and arithmetic **model existence** needed by the application.
2. `P/M55384.lean`, `w357961.w378748`, proves **for every** arithmetic model `A : v746865` that `v622112 A` is nonempty.
3. Each application obtains its model and then instantiates that universal degree theorem.

`M55384.w378748` applies `M65603.w773256.w079990`, which constructs a feasible invariant real functional. The latter invokes the equivariant linear-inequality theorem `M20111.w694434.w885816`. Its constraints include nonpositivity, direct-sum additivity, the binary-entropy step inequality, local arithmetic corrections for integer matrix maps, and a coordinate-cut estimate. Both projects use this degree interface, although some implementation proofs are refactored between projects.

In the ERH project, `M62211.w883580.v602443.w256290` proves the universal bound `d.w339979 2000` for every such degree. In the abc application, `M35315.w292493` explicitly supplies the corresponding degree bound to its lifting theorem. A source map should keep model existence, degree existence, and degree inequalities distinct.

## 5. ERH statement correspondence: what was independently checked

The published proposition is an entire numerator assertion:

\[
 \exists Z_K\text{ entire},\quad Z_K(s)=(s-1)\zeta_K(s)\; (\Re s>1),
 \quad \Re s>0,\ Z_K(s)=0\Rightarrow\Re s=1/2.
\]

I reread <https://math.mit.edu/~drew/alpoge-anon-claude/bridges/ERHBridge.lean> and independently fetched

<https://github.com/google-deepmind/formal-conjectures/blob/dafc97c4/FormalConjectures/Millennium/RiemannHypothesis.lean>.

The definitions `ERH.IsDedekindZeta` and `ERH.ExtendedRiemannHypothesis` in the pinned Formal Conjectures file agree with the copies in the bridge: a continuation is holomorphic on \(\mathbb C\setminus\{1\}\), agrees with the Dirichlet series for \(\Re s>1\), and its zeros in the critical strip have real part one half.

The bridge's `ERHBridge.eqOn_compl_one` proves uniqueness using the identity theorem on the connected punctured plane. `ERHBridge.fc_of_alpoge` divides the entire numerator by \(s-1\), verifies the continuation properties, applies uniqueness, and transfers the zero conclusion. This is an inspected **implication**, not a separately established two-way equivalence theorem. It covers fields with carrier `Type`; the pinned FC definition is universe-polymorphic. Ordinary number-field presentations are covered, but no new formal universe-lifting adapter is claimed.

The bridge itself takes the published theorem as a hypothesis. The source-level wrapper and Sutherland's verification identify the upstream proof supplying that hypothesis. This investigation did not compile a newly combined bridge-plus-upstream binary.

## 6. Rank and continuous-coefficient scope audit

The exact cycle proposition has all of these qualifiers together:

- Four specified external indices, each with \(2^N\) values, and the specified four-cycle wiring.
- Local tables in \(\{-1,0,1\}\); each summand may have its own split parameter \(p\) and dyadic denominator.
- Target amplitude \(2^{-CN}\), absolute entrywise error \(2^{-2CN}\), and an arbitrary integer correction tensor.
- At most \(2^{\delta N}\) summands.
- The obstruction holds for infinitely many \(N\), not all sufficiently large \(N\).

`M32970` also defines a different proposition `w856709` with target amplitude \(1/2\), and proves an implication from it to `w026558`. This does **not** make `w856709` the proved headline theorem. The reviewed terminal proof supplies `w026558`.

The matrix endpoint `M48715.w142693/w056803` assumes a rational square matrix, entry bound \(2^h\), and entrywise distance at most \(1/(16n)\) from \(I/2\) modulo integers. Its rank bound retains the magnitude parameter. The original general-modulus note extends that elementary lemma with a written proof; it does not extend the whole tensor compiler automatically.

The bounded-real transfer is a valid written corollary: fixed exponential entry bounds, sufficiently fine rounding, signed bit-plane expansion, and absorption of positive integral powers into the integer correction preserve the obstruction with a smaller positive exponential summand rate. It keeps an exponentially small target and error and an infinitely-often conclusion. It is not a compiled Lean adapter yet.

Neither the source theorem nor that transfer presently establishes a statement about positive normalized quantum states, trace distance, Bell-conversion fidelity, persistent unknown frames, or constant-error resource rates. A protocol-to-cycle compilation must separately control coefficients, normalization, error, and success probability. The current notes preserve this boundary correctly.

## Final wording recommendations

Supported: “The inspected abc and ERH proof terms both use the same precisely defined four-cycle obstruction, through arithmetic model existence and a common degree interface.”

Supported: “The proof includes finite universal self-specialization followed by arithmetic rank rigidity; we have located and inspected the principal interfaces.”

Too strong: “We have fully reconstructed the foundational proof,” “the files are identical,” “ERH is equivalent to the bridge specification in all Lean universes,” “the tensor theorem proves a constant-error physical four-laboratory separation,” or “this investigation invented arithmetic tensor geometry.”

