import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Uniform finite Ramsey selection

This module proves the finite-color, finite-uniformity hypergraph Ramsey
statement used by the repetition selection argument. Infinite homogeneous
sets are constructed by nested infinite-tail induction. The uniform finite
threshold then follows from the proved Rado compactness principle in mathlib.
-/

noncomputable section

namespace Extensions.RepetitionRamsey

variable {κ : Type*} [Finite κ]

/-- A set is monochromatic at the specified finite arity. Values of the
coloring at other arities are irrelevant. -/
def SetHomogeneous {α : Type*} (r : ℕ) (c : Finset α → κ)
    (S : Set α) (color : κ) : Prop :=
  ∀ t : Finset α, (↑t : Set α) ⊆ S → t.card = r → c t = color

omit [Finite κ] in
/-- Homogeneity is inherited by every subset. -/
theorem SetHomogeneous.mono {α : Type*} {r : ℕ} {c : Finset α → κ}
    {S T : Set α} {color : κ} (h : SetHomogeneous r c S color) (hTS : T ⊆ S) :
    SetHomogeneous r c T color :=
  fun t ht hcard => h t (ht.trans hTS) hcard

omit [Finite κ] in
/-- Transport a homogeneous finite set through a map injective on that set. -/
theorem SetHomogeneous.image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} (c : Finset β → κ) (f : α → β) (T : Finset α) (color : κ)
    (hinj : Set.InjOn f (↑T : Set α))
    (h : SetHomogeneous r (fun t => c (t.image f)) (↑T : Set α) color) :
    SetHomogeneous r c (↑(T.image f) : Set β) color := by
  intro t ht htcard
  let U := T.filter (fun i => f i ∈ t)
  have hUT : U ⊆ T := Finset.filter_subset _ _
  have himage : U.image f = t := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hi).2
    · intro hy
      obtain ⟨i, hiT, hiy⟩ := Finset.mem_image.mp (ht hy)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiT, hiy ▸ hy⟩, hiy⟩
  have hcard : U.card = r := by
    rw [← Finset.card_image_of_injOn (hinj.mono hUT), himage]
    exact htcard
  simpa only [himage] using h U hUT hcard

/-- Infinite finite-arity Ramsey, with the homogeneous set contained in any
supplied infinite subset of the natural numbers. -/
theorem infinite_homogeneous (r : ℕ) (c : Finset ℕ → κ)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧ ∃ color : κ, SetHomogeneous r c T color := by
  classical
  induction r generalizing c S with
  | zero =>
    refine ⟨S, Set.Subset.rfl, hS, c ∅, ?_⟩
    intro t _ ht
    rw [Finset.card_eq_zero.mp ht]
  | succ r ih =>
    have step (A : {s : Set ℕ // s.Infinite}) :
        ∃ (x : ℕ) (B : Set ℕ) (q : κ),
          x ∈ A.1 ∧ B ⊆ A.1 ∧ B.Infinite ∧ (∀ y ∈ B, x < y) ∧
          SetHomogeneous r (fun t => c (insert x t)) B q := by
      obtain ⟨x, hx⟩ := A.2.nonempty
      have htail : (A.1 \ Set.Iic x).Infinite := A.2.sdiff (Set.finite_Iic x)
      obtain ⟨B, hBsub, hBinf, q, hq⟩ := ih (fun t => c (insert x t)) _ htail
      refine ⟨x, B, q, hx, fun y hy => (hBsub hy).1, hBinf, ?_, hq⟩
      intro y hy
      exact lt_of_not_ge (hBsub hy).2
    choose x B q hx hsub hinf hgt hcolor using step
    let next (A : {s : Set ℕ // s.Infinite}) : {s : Set ℕ // s.Infinite} :=
      ⟨B A, hinf A⟩
    let seq : ℕ → {s : Set ℕ // s.Infinite} :=
      Nat.rec ⟨S, hS⟩ (fun _ A => next A)
    let xs (n : ℕ) := x (seq n)
    have hxs (n : ℕ) : xs n ∈ (seq n).1 := hx (seq n)
    have hant : Antitone (fun n => (seq n).1) := by
      apply antitone_nat_of_succ_le
      intro n
      exact hsub (seq n)
    have hinto {i j : ℕ} (hij : i < j) : xs j ∈ B (seq i) := by
      change xs j ∈ (seq (i + 1)).1
      exact hant (Nat.succ_le_iff.mpr hij) (hxs j)
    have hstrict : StrictMono xs := by
      intro i j hij
      exact hgt (seq i) _ (hinto hij)
    obtain ⟨color, hcolorInf⟩ := Finite.exists_infinite_fiber (fun n => q (seq n))
    let J : Set ℕ := {n | q (seq n) = color}
    have hJ : J.Infinite := Set.infinite_coe_iff.mp hcolorInf
    refine ⟨xs '' J, ?_, hJ.image hstrict.injective.injOn, color, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact hant (Nat.zero_le n) (hxs n)
    · intro t ht htcard
      have htne : t.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := htne
      obtain ⟨j, hj, hjv⟩ := ht hv
      have hex : ∃ i : ℕ, i ∈ J ∧ xs i ∈ t := ⟨j, hj, hjv ▸ hv⟩
      let i := Nat.find hex
      have hi : i ∈ J ∧ xs i ∈ t := Nat.find_spec hex
      have herase : (t.erase (xs i)).card = r := by
        rw [Finset.card_erase_of_mem hi.2, htcard]
        simp
      have htail : (↑(t.erase (xs i)) : Set ℕ) ⊆ B (seq i) := by
        intro y hy
        have hyt : y ∈ t := (Finset.mem_erase.mp hy).2
        have hyne : y ≠ xs i := (Finset.mem_erase.mp hy).1
        obtain ⟨j, hj, hjy⟩ := ht hyt
        have hij : i ≤ j := Nat.find_min' hex ⟨hj, hjy ▸ hyt⟩
        have hne : i ≠ j := by
          intro he
          subst j
          exact hyne hjy.symm
        have hlt : i < j := by omega
        exact hjy ▸ hinto hlt
      calc
        c t = c (insert (xs i) (t.erase (xs i))) := by rw [Finset.insert_erase hi.2]
        _ = q (seq i) := hcolor (seq i) _ htail herase
        _ = color := hi.1

/-- A threshold uniform over every finite coloring of the `r`-element
subsets of a finite interval. The coloring is defined on all finite sets;
its values outside the specified arity do not affect the conclusion. -/
theorem finite_homogeneous (r M : ℕ) :
    ∃ N : ℕ, ∀ c : Finset ℕ → κ,
      ∃ T : Finset ℕ, T ⊆ Finset.range N ∧ T.card = M ∧
        ∃ color : κ, SetHomogeneous r c (↑T : Set ℕ) color := by
  classical
  by_contra h
  have hb (N : ℕ) : ∃ c : Finset ℕ → κ,
      ¬ (∃ T : Finset ℕ, T ⊆ Finset.range N ∧ T.card = M ∧
        ∃ color : κ, SetHomogeneous r c (↑T : Set ℕ) color) := by
    exact not_forall.mp (fun hN => h ⟨N, hN⟩)
  choose badColor hbad using hb
  let bound (Q : Finset (Finset ℕ)) := ((Q.biUnion id).sup id).succ
  let g (Q : Finset (Finset ℕ)) := badColor (bound Q)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  obtain ⟨U, _, hU, color, hcolor⟩ :=
    infinite_homogeneous r χ Set.univ Set.infinite_univ
  obtain ⟨T, hTU, hTcard⟩ := hU.exists_subset_card_eq M
  obtain ⟨Q, hPQ, hagree⟩ := hχ T.powerset
  have hTQ : T ⊆ Q.biUnion id :=
    Finset.subset_biUnion_of_mem id (hPQ (Finset.mem_powerset.mpr Finset.Subset.rfl))
  have hTbound : T ⊆ Finset.range (bound Q) :=
    hTQ.trans (Finset.subset_range_sup_succ (Q.biUnion id))
  apply hbad (bound Q)
  refine ⟨T, hTbound, hTcard, color, ?_⟩
  intro t ht htcard
  have htT : t ⊆ T := ht
  calc
    badColor (bound Q) t = χ t := (hagree t (Finset.mem_powerset.mpr htT)).symm
    _ = color := hcolor t (Set.Subset.trans ht hTU) htcard

/-- The same uniform finite threshold works for every larger interval. -/
theorem finite_homogeneous_ge (r M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : Finset ℕ → κ,
      ∃ T : Finset ℕ, T ⊆ Finset.range n ∧ T.card = M ∧
        ∃ color : κ, SetHomogeneous r c (↑T : Set ℕ) color := by
  obtain ⟨N, hN⟩ := finite_homogeneous (κ := κ) r M
  refine ⟨N, ?_⟩
  intro n hn c
  obtain ⟨T, hTsub, hTcard, color, hcolor⟩ := hN c
  exact ⟨T, hTsub.trans (Finset.range_mono hn), hTcard, color, hcolor⟩

/-- Uniform finite Ramsey selection in any finite vertex set. The threshold
depends only on the finite color type, arity, and desired cardinality. -/
theorem finite_homogeneous_subset (r M : ℕ) :
    ∃ N : ℕ, ∀ {α : Type*} (S : Finset α), N ≤ S.card → ∀ c : Finset α → κ,
      ∃ T : Finset α, T ⊆ S ∧ T.card = M ∧
        ∃ color : κ, SetHomogeneous r c (↑T : Set α) color := by
  classical
  obtain ⟨N, hN⟩ := finite_homogeneous (κ := κ) r M
  refine ⟨N + 1, ?_⟩
  intro α S hS c
  obtain ⟨a₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos N) hS)
  let f (i : ℕ) : α :=
    if hi : i < S.card then (S.equivFin.symm ⟨i, hi⟩).1 else a₀
  have hrange (i : ℕ) (hi : i ∈ Finset.range N) : i < S.card := by
    have := Finset.mem_range.mp hi
    omega
  have hfS (i : ℕ) (hi : i ∈ Finset.range N) : f i ∈ S := by
    dsimp [f]
    rw [dif_pos (hrange i hi)]
    exact (S.equivFin.symm ⟨i, hrange i hi⟩).2
  have hinj : Set.InjOn f (↑(Finset.range N) : Set ℕ) := by
    intro i hi j hj hf
    simp only [f, dif_pos (hrange i hi), dif_pos (hrange j hj)] at hf
    have he : S.equivFin.symm ⟨i, hrange i hi⟩ =
        S.equivFin.symm ⟨j, hrange j hj⟩ := Subtype.ext hf
    exact congrArg Fin.val (S.equivFin.symm.injective he)
  obtain ⟨T, hTrange, hTcard, color, hcolor⟩ := hN (fun t => c (t.image f))
  have hinjT : Set.InjOn f (↑T : Set ℕ) := hinj.mono hTrange
  refine ⟨T.image f, ?_, ?_, color, SetHomogeneous.image c f T color hinjT hcolor⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hfS i (hTrange hi)
  · rw [Finset.card_image_of_injOn hinjT, hTcard]

/-- Hypergraph Ramsey on `Fin n`, uniform for every `n` above the threshold. -/
theorem finite_homogeneous_fin (r M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : Finset (Fin n) → κ,
      ∃ T : Finset (Fin n), T.card = M ∧
        ∃ color : κ, SetHomogeneous r c (↑T : Set (Fin n)) color := by
  obtain ⟨N, hN⟩ := finite_homogeneous_subset (κ := κ) r M
  refine ⟨N, ?_⟩
  intro n hn c
  obtain ⟨T, _, hTcard, color, hcolor⟩ := hN Finset.univ (by simpa using hn) c
  exact ⟨T, hTcard, color, hcolor⟩

/-- Ordered injective form of the uniform Ramsey selection. The increasing
embedding records the selected positions in their original order. -/
theorem finite_homogeneous_ordered (r M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : Finset (Fin n) → κ,
      ∃ e : Fin M ↪o Fin n, ∃ color : κ,
        SetHomogeneous r c (Set.range e) color := by
  obtain ⟨N, hN⟩ := finite_homogeneous_fin (κ := κ) r M
  refine ⟨N, ?_⟩
  intro n hn c
  obtain ⟨T, hTcard, color, hcolor⟩ := hN n hn c
  refine ⟨T.orderEmbOfFin hTcard, color, ?_⟩
  simpa only [Finset.range_orderEmbOfFin] using hcolor

/-- The conventional hypergraph formulation, in which the coloring is only
defined on `r`-element subsets. Nonempty colors allow the harmless extension
to the other arities used in the proof. -/
theorem finite_hypergraph_ramsey [Nonempty κ] (r M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ c : {t : Finset (Fin n) // t.card = r} → κ,
        ∃ T : Finset (Fin n), T.card = M ∧ ∃ color : κ,
          ∀ (t : Finset (Fin n)) (_ht : t ⊆ T) (hcard : t.card = r),
            c ⟨t, hcard⟩ = color := by
  classical
  obtain ⟨N, hN⟩ := finite_homogeneous_fin (κ := κ) r M
  refine ⟨N, ?_⟩
  intro n hn c
  let c' (t : Finset (Fin n)) :=
    if ht : t.card = r then c ⟨t, ht⟩ else Classical.choice ‹Nonempty κ›
  obtain ⟨T, hTcard, color, hcolor⟩ := hN n hn c'
  refine ⟨T, hTcard, color, ?_⟩
  intro t ht hcard
  simpa only [c', dif_pos hcard] using hcolor t ht hcard

/-- Simultaneous Ramsey selection for two independently colored arities,
on an arbitrary finite vertex set. In particular `s = 2` gives the pair
selection used with the manuscript's `r`-body selection. -/
theorem finite_homogeneous_two_subset {τ : Type*} [Finite τ] (r s M : ℕ) :
    ∃ N : ℕ, ∀ {α : Type*} (S : Finset α), N ≤ S.card →
      ∀ (c : Finset α → κ) (d : Finset α → τ),
        ∃ T : Finset α, T ⊆ S ∧ T.card = M ∧ ∃ (a : κ) (b : τ),
          SetHomogeneous r c (↑T : Set α) a ∧
          SetHomogeneous s d (↑T : Set α) b := by
  obtain ⟨N₂, hN₂⟩ := finite_homogeneous_subset (κ := τ) s M
  obtain ⟨N₁, hN₁⟩ := finite_homogeneous_subset (κ := κ) r N₂
  refine ⟨N₁, ?_⟩
  intro α S hS c d
  obtain ⟨U, hUS, hUcard, a, ha⟩ := hN₁ S hS c
  obtain ⟨T, hTU, hTcard, b, hb⟩ := hN₂ U (le_of_eq hUcard.symm) d
  exact ⟨T, hTU.trans hUS, hTcard, a, b, ha.mono hTU, hb⟩

/-- Simultaneous two-arity selection, given as an increasing embedding
between the original and selected finite ordered position sets. -/
theorem finite_homogeneous_two_ordered {τ : Type*} [Finite τ] (r s M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (c : Finset (Fin n) → κ) (d : Finset (Fin n) → τ),
        ∃ e : Fin M ↪o Fin n, ∃ (a : κ) (b : τ),
          SetHomogeneous r c (Set.range e) a ∧
          SetHomogeneous s d (Set.range e) b := by
  obtain ⟨N, hN⟩ := finite_homogeneous_two_subset (κ := κ) (τ := τ) r s M
  refine ⟨N, ?_⟩
  intro n hn c d
  obtain ⟨T, _, hTcard, a, b, ha, hb⟩ := hN Finset.univ (by simpa using hn) c d
  refine ⟨T.orderEmbOfFin hTcard, a, b, ?_, ?_⟩
  · simpa only [Finset.range_orderEmbOfFin] using ha
  · simpa only [Finset.range_orderEmbOfFin] using hb

#print axioms infinite_homogeneous
#print axioms finite_hypergraph_ramsey
#print axioms finite_homogeneous_two_ordered

end Extensions.RepetitionRamsey
