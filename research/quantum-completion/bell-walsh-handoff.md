# Boolean Walsh channel bridge handoff

## Research brief

The missing finite achievability bridge is closed: a literal Boolean sign law with nonnegative entries, mass at most one, and unnormalized Walsh one-norm at most the input dimension gives an actual completely PPT-preserving channel. The output is positive and normalized, has the prescribed Bell measurement probabilities, and differs from the explicit Bell mixture by positive mass annihilated by every Bell projector. The proof derives Walsh orthogonality, physical projector identities, coefficient-matrix positivity, constant diagonals, uniform absolute rows and the exact Fourier budget. A separate exact Fourier identity for the Bell measurement of any matrix supports the operational converse. Both modules compile under the pinned strict settings, and all 47 explicit named theorems use only standard Lean axioms. The channel theorem requires positive copy number; the scalar/projector identities include zero copies. The operational workstream owns the full trace-distance optimum. The subsequent `BellSymmetry` handoff records the now-closed permutation/Krawtchouk reduction; asymptotic analytic bridges remain separate.

## Files and principal statements

- `Extensions/BellWalsh.lean` defines `Word n := Fin n → Bool`, the real characters, unnormalized Fourier transform, budget, coefficient matrix, physical rank-one Bell projectors, their mixtures, and the Born law. It imports the previously verified `Extensions.BellPPTChannel`.
- `Extensions/BellWalshChannel.lean` imports `Extensions.BellWalsh` and closes the physical channel construction from the law itself. Root can import `Extensions.BellWalshChannel` transitively for both modules; the converse can import only `Extensions.BellWalsh`.

Principal exported theorem: `Extensions.BellWalshChannel.formation_channel_fin`. For any `n > 0`, `M ≥ 1`, and real law `q : Word n → ℝ`, assumptions are exactly

```text
∀ s, 0 ≤ q s
∑ s, q s ≤ 1
∑ u, |∑ s, q s * character s u| ≤ M.
```

The theorem supplies `L : BellPPTChannel.PPTChannel (K := Fin M) (I := Word n)` with output `Y := L.map BellChannelInput.bell` satisfying

```text
0 ≤ Y
Third.rt Y = 1
0 ≤ Y - mixture q
∀ s, bellProjector s * (Y - mixture q) = 0
∀ s, born Y s = q s.
```

`formation_channel` is the same result for an arbitrary finite nonempty resource index type `K`, with budget `Fintype.card K`. The existing PPTChannel definition is an actual Choi matrix satisfying complete positivity, trace preservation and complete positivity after conjugating input/output partial transposes. Its earlier physical interpretation is inherited without replacing these requirements by scalar hypotheses.

## Proof chain and normalization

Write `D = 2^n`. The real character is the product over coordinates of `(-1)` exactly when both bits are true. `character_orthogonality` proves the complete `D δ_st` identity. `coefficient q z v` is `transform q (xor z v) / D`. Its constant diagonal is `sum q / D`; each absolute row sums to `fourierBudget q / D`; and `coefficient_budget` proves the total entrywise one-norm equals the exact unnormalized budget.

`rawBell s (z,w)` vanishes unless `z=w`, where it equals the real character. `bellProjector s` is `D⁻¹` times its complex outer product. `bellProjector_nonneg`, `bellProjector_trace`, `bellProjector_mul`, and `sum_bellProjector` prove positivity, trace one, orthogonal multiplication and completeness on the equal-word subspace. `mixture_eq_core` proves the mixture is exactly the embedded coefficient matrix. Thus `coefficient_nonneg` is derived from nonnegativity of the law, not assumed.

The old completion theorem receives these proved inputs. Its equal-word entries and off-diagonal shape imply all equal-word rows of the added mass vanish. `projector_mul_added_zero` therefore proves the precise orthogonal-filler condition needed by the literal trace norm formula. `born_mixture` and that annihilation identity establish the output Born law.

For arbitrary matrices, `transform_born` states exactly

```text
transform (born σ) u = ∑ z, (σ (z,z) (xor z u,xor z u)).re.
```

No positivity assumption is needed for this identity. `born_nonneg` and `sum_born_le` supply positivity and subnormalization when the input matrix is positive with trace at most one. These are the intended interfaces for the swap-witness converse.

## Boundary and scope

The per-law completion theorem deliberately requires `n > 0`. At zero copies the physical space is one-dimensional and there is no off-support space for positive filler; a subnormalized scalar law cannot be completed while retaining its Born mass. Walsh/projector identities remain valid at `n=0`. Dimension `M=1` is fully included through the existing constant-channel endpoint.

These two modules do not themselves state the finite optimal trace-distance equality, the exchangeable/Krawtchouk reduction, or any asymptotic rate theorem. They provide the exact physical achievability and measurement interface used by those subsequent statements. No claim of independent human expert review is made.

## Verification

Both sources compiled with Lean 4.33.1 and the repository's pinned Mathlib dependency using `-DwarningAsError=true -DautoImplicit=false`. A separate importing file ran `#print axioms` on each of the 47 explicit named theorems. Every line reported a subset of `propext`, `Classical.choice`, and `Quot.sound`; no custom or admitted axiom occurs. The root-owned combined build and fresh replay are separate required gates before a repository claim upgrade.

```sh
/workspace/scratch/f8e3ea10ccef/work/lean-4.33.1-linux/bin/lake env /workspace/scratch/f8e3ea10ccef/work/lean-4.33.1-linux/bin/lean -DwarningAsError=true -DautoImplicit=false -o .lake/build/lib/lean/Extensions/BellWalsh.olean Extensions/BellWalsh.lean
/workspace/scratch/f8e3ea10ccef/work/lean-4.33.1-linux/bin/lake env /workspace/scratch/f8e3ea10ccef/work/lean-4.33.1-linux/bin/lean -DwarningAsError=true -DautoImplicit=false -o .lake/build/lib/lean/Extensions/BellWalshChannel.olean Extensions/BellWalshChannel.lean
```

Source snapshots at local handoff:

| Source | SHA-256 |
| --- | --- |
| `Extensions/BellWalsh.lean` | `2ad7708c370f6186d1bd51bfc0fe17960d2a27b042ce40842827cb3f181aace2` |
| `Extensions/BellWalshChannel.lean` | `c1fc76f5ca339d6720de8c160d2fa5a2933407af0821e2bfcd10e171cccbaf14` |

## Full explicit theorem registration list

```text
Extensions.BellWalsh.card_word
Extensions.BellWalsh.card_word_real
Extensions.BellWalsh.dimension_pos
Extensions.BellWalsh.xor_comm
Extensions.BellWalsh.xor_self
Extensions.BellWalsh.xor_left_self
Extensions.BellWalsh.sum_xor
Extensions.BellWalsh.bitCharacter_symm
Extensions.BellWalsh.bitCharacter_xor
Extensions.BellWalsh.bitCharacter_orthogonality
Extensions.BellWalsh.character_symm
Extensions.BellWalsh.character_xor
Extensions.BellWalsh.character_zero
Extensions.BellWalsh.character_mul_self
Extensions.BellWalsh.character_abs
Extensions.BellWalsh.character_orthogonality
Extensions.BellWalsh.transform_zero
Extensions.BellWalsh.transform_inversion
Extensions.BellWalsh.coefficient_symm
Extensions.BellWalsh.coefficient_diagonal
Extensions.BellWalsh.coefficient_rows
Extensions.BellWalsh.coefficient_budget
Extensions.BellWalsh.rawBell_inner
Extensions.BellWalsh.bellProjector_nonneg
Extensions.BellWalsh.bellProjector_trace
Extensions.BellWalsh.bellProjector_rt
Extensions.BellWalsh.bellProjector_mul
Extensions.BellWalsh.bellProjector_apply
Extensions.BellWalsh.sum_bellProjector
Extensions.BellWalsh.mixture_nonneg
Extensions.BellWalsh.mixture_eq_core
Extensions.BellWalsh.coefficient_nonneg
Extensions.BellWalsh.mixture_rt
Extensions.BellWalsh.born_mixture
Extensions.BellWalsh.born_nonneg
Extensions.BellWalsh.sum_born
Extensions.BellWalsh.one_sub_equalWord_nonneg
Extensions.BellWalsh.sum_born_le
Extensions.BellWalsh.transform_character
Extensions.BellWalsh.xor_eq_right
Extensions.BellWalsh.fourierTest_apply
Extensions.BellWalsh.transform_born_eq_test
Extensions.BellWalsh.transform_born
Extensions.BellWalshChannel.added_row_zero
Extensions.BellWalshChannel.projector_mul_added_zero
Extensions.BellWalshChannel.formation_channel
Extensions.BellWalshChannel.formation_channel_fin
```
