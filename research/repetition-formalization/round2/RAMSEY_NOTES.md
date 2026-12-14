# Uniform finite Ramsey selection

## Verified mathematical result

`Extensions/RepetitionRamsey.lean` proves the uniform finite hypergraph Ramsey
theorem needed by the combinatorial part of manuscript `tn:selection`. For
every finite color type, arity `r`, and selected size `M`, there is a threshold
`N` such that every coloring on a vertex set of size at least `N` has an
`M`-element homogeneous subset.

The theorem is proved from existing foundational and compactness results in
the pinned mathlib. It does not assume a Ramsey conclusion, a homogeneous-set
oracle, a quantum density approximation, or a tomography premise.

## Interfaces

- `SetHomogeneous r c S color` means that every `r`-element finite subset of
  `S` receives the specified color. It works over any vertex type. The
  `SetHomogeneous.mono` and `.image` lemmas support restriction and injective
  transport.
- `infinite_homogeneous` gives an infinite homogeneous subset inside any
  supplied infinite subset of the natural numbers.
- `finite_homogeneous` gives a uniform finite interval threshold.
- `finite_homogeneous_ge` makes the quantification over every `n >= N`
  explicit.
- `finite_homogeneous_subset` works inside any finite vertex set, with the
  same threshold independent of the vertex type and the particular set.
- `finite_homogeneous_fin` specializes to the actual position type `Fin n`.
- `finite_homogeneous_ordered` supplies an increasing embedding
  `Fin M ↪o Fin n` whose range is homogeneous.
- `finite_hypergraph_ramsey` accepts a coloring whose domain consists only
  of the `r`-element subsets. Its finite color type is assumed nonempty,
  allowing arbitrary extension to other arities.
- `finite_homogeneous_two_subset` gives simultaneous homogeneity for
  independently colored arities `r` and `s` on any finite vertex set.
- `finite_homogeneous_two_ordered` gives that simultaneous conclusion as
  an increasing `Fin M ↪o Fin n` embedding. Taking `s = 2` gives precisely
  the two arities used in the manuscript selection argument.

The main ordered simultaneous interface is:

```lean
theorem finite_homogeneous_two_ordered
    {κ τ : Type*} [Finite κ] [Finite τ] (r s M : ℕ) :
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (c : Finset (Fin n) → κ) (d : Finset (Fin n) → τ),
      ∃ e : Fin M ↪o Fin n, ∃ (a : κ) (b : τ),
        SetHomogeneous r c (Set.range e) a ∧
        SetHomogeneous s d (Set.range e) b
```

## Proof construction

The infinite theorem is proved by induction on the arity. At each step an
element is selected from an infinite set, and the induction hypothesis gives
an infinite homogeneous tail strictly above that element. Iteration gives
nested infinite tails and a strictly increasing sequence of selected points.
Finite-color pigeonhole selects infinitely many stages with the same tail
color. Every subset of the resulting set is handled by its least stage and
the corresponding tail homogeneity.

For the finite theorem, assume that every finite interval has a bad coloring.
Mathlib's proved `Finset.rado_selection` compactness theorem produces a global
coloring that agrees on each finite family of subsets with a sufficiently
large bad finite coloring. Infinite Ramsey supplies an infinite homogeneous
set, from which an `M`-element subset is selected. Applying compactness to its
entire powerset ensures agreement on all required `r`-subsets and that the
selected vertices lie in the same finite interval. This contradicts the
bad-coloring property.

An injective finite enumeration transports the interval result to arbitrary
finite sets. Successive extraction at two arities preserves the first
homogeneity and establishes the second. Sorting the final subset gives the
increasing embedding.

## Verification and scientific scope

The module passes the pinned Lean 4.33.1 / mathlib build with
`autoImplicit=false` and `warningAsError=true`. The printed axiom reports for
the infinite theorem, conventional finite hypergraph theorem, and simultaneous
ordered theorem contain only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, custom axiom, or unsafe checking shortcut is introduced.

The result proves the uniform combinatorial threshold. It does not give a
computable numerical bound, nor does it by itself prove the quantum
tomography, approximate product-state, or de Finetti parts of `tn:selection`.
Those remain distinct mathematical dependencies and must be composed with
this theorem in the final selection result.
