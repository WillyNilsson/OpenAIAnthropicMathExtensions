import Extensions.RepetitionPOVM
import Extensions.RepetitionRelativeEntropy
import Extensions.RepetitionCountLaw

/-!
# Exact support-face restriction of physical output laws and relative entropy

The restricted effect family is kept unnormalized. Its record law is the
restriction of the full physical Born law for the very same state. Relative
entropy agrees exactly when the target vanishes outside the selected face;
the support condition is transferred separately and is never omitted.
-/

noncomputable section

namespace Extensions.RepetitionPOVMRestriction

open Matrix Finset RepetitionClassical RepetitionRelativeEntropy RepetitionCountLaw
open RepetitionPOVM
open scoped Classical MatrixOrder ComplexOrder

section FiniteRestriction

variable {A B : Type} [Fintype A] [Fintype B]

/-- Restricting to an injective support parametrization leaves the literal
finite KL sum unchanged; every omitted target term is exactly zero. -/
theorem kl_comp_embedding (e : B ↪ A) (p q : A → ℝ)
    (hz : ∀ a, a ∉ Set.range e → p a = 0) :
    kl p q = kl (p ∘ e) (q ∘ e) := by
  symm
  exact Fintype.sum_of_injective e e.injective _ _
    (fun a ha => by simp only [hz a ha, zero_mul]) (fun _ => rfl)

omit [Fintype A] [Fintype B] in
/-- The absolute-continuity condition transfers independently of the real
KL convention at zero arguments. -/
theorem supports_comp_embedding_iff (e : B ↪ A) (p q : A → ℝ)
    (hz : ∀ a, a ∉ Set.range e → p a = 0) :
    Supports p q ↔ Supports (p ∘ e) (q ∘ e) := by
  constructor
  · intro hs b hb
    exact hs (e b) hb
  · intro hs a ha
    by_cases hr : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hr
      exact hs b ha
    · exact (ha (hz a hr)).elim

/-- A probability supported on a face remains normalized on that face. -/
theorem face_isProb (S : Set A) (r : A → ℝ) (hr : IsProb r)
    (hz : ∀ a, a ∉ S → r a = 0) : IsProb (fun a : S => r a.1) := by
  refine ⟨fun a => hr.1 a.1, ?_⟩
  have he := Fintype.sum_of_injective (fun a : S => a.1) Subtype.val_injective
    (fun a : S => r a.1) r
    (fun a ha => hz a (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using ha))
    (fun _ => rfl)
  exact he.trans hr.2

end FiniteRestriction

section Words

variable {K A : Type} [Fintype K] [DecidableEq K] [Fintype A]

/-- Embed records on a support face into records on the full alphabet. -/
def wordEmbedding (S : Set A) : (K → S) ↪ (K → A) where
  toFun y k := (y k).1
  inj' x y h := by
    funext k
    exact Subtype.ext (congrFun h k)

omit [DecidableEq K] [Fintype A] in
/-- An iid target has zero mass on every word outside its alphabet face. -/
theorem iid_zero_off_face (S : Set A) (r : A → ℝ)
    (hz : ∀ a, a ∉ S → r a = 0) (x : K → A)
    (hx : x ∉ Set.range (wordEmbedding (K := K) S)) : iid r x = 0 := by
  by_contra hn
  have hall (k : K) : x k ∈ S := by
    by_contra hk
    apply hn
    exact Finset.prod_eq_zero (Finset.mem_univ k) (hz (x k) hk)
  exact hx ⟨fun k => ⟨x k, hall k⟩, rfl⟩

/-- Exact full-alphabet to support-face identity for an iid target and an
arbitrary reference law, including a subnormalized face reference. -/
theorem kl_iid_face (S : Set A) (r : A → ℝ)
    (hz : ∀ a, a ∉ S → r a = 0) (q : (K → A) → ℝ) :
    kl (iid r) q =
      kl (iid (fun a : S => r a.1)) (fun y : K → S => q (fun k => (y k).1)) :=
  kl_comp_embedding (wordEmbedding S) (iid r) q (iid_zero_off_face S r hz)

omit [DecidableEq K] [Fintype A] in
/-- The corresponding support condition also agrees exactly on the face. -/
theorem supports_iid_face_iff (S : Set A) (r : A → ℝ)
    (hz : ∀ a, a ∉ S → r a = 0) (q : (K → A) → ℝ) :
    Supports (iid r) q ↔
      Supports (iid (fun a : S => r a.1)) (fun y : K → S => q (fun k => (y k).1)) :=
  supports_comp_embedding_iff (wordEmbedding S) (iid r) q (iid_zero_off_face S r hz)

/-- Restrict an exact histogram with zero counts outside the selected
alphabet face, retaining exactly the original number of sites. -/
def faceCounts (S : Set A) (k : Counts (A := A) (Fintype.card K))
    (hk : ∀ a, a ∉ S → k.1 a = 0) : Counts (A := S) (Fintype.card K) := by
  refine ⟨fun a => k.1 a.1, ?_⟩
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ S) k.1
  have hz : (∑ a : {a : A // a ∉ S}, k.1 a.1) = 0 :=
    Finset.sum_eq_zero fun a _ => hk a.1 a.2
  rw [hz, add_zero] at hs
  exact hs.trans k.2

omit [DecidableEq K] [Fintype A] in
theorem count_wordEmbedding (S : Set A) (y : K → S) (a : S) :
    count (wordEmbedding S y) a.1 = count y a := by
  unfold count
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

omit [DecidableEq K] [Fintype A] in
theorem count_wordEmbedding_off (S : Set A) (y : K → S) (a : A) (ha : a ∉ S) :
    count (wordEmbedding S y) a = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have he : (y i).1 = a := (Finset.mem_filter.mp hi).2
  exact ha (he ▸ (y i).2)

omit [DecidableEq K] in
/-- A word with the prescribed zero-off-face histogram necessarily uses
only letters in that face. -/
theorem wordCounts_in_face (S : Set A) (k : Counts (A := A) (Fintype.card K))
    (hk : ∀ a, a ∉ S → k.1 a = 0) (x : K → A) (hx : wordCounts x = k) :
    x ∈ Set.range (wordEmbedding (K := K) S) := by
  have hall (i : K) : x i ∈ S := by
    by_contra hi
    have he : count x (x i) = k.1 (x i) := congrFun (congrArg Subtype.val hx) (x i)
    have hp : 0 < count x (x i) :=
      Finset.card_pos.mpr ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, and_self]⟩
    rw [he, hk (x i) hi] at hp
    exact (lt_irrefl (0 : ℕ)) hp
  exact ⟨fun i => ⟨x i, hall i⟩, rfl⟩

omit [DecidableEq K] in
/-- Exact histogram fibers correspond under the injective alphabet-face
map; zero counts outside the face are essential here. -/
theorem wordCounts_eq_faceCounts_iff (S : Set A)
    (k : Counts (A := A) (Fintype.card K)) (hk : ∀ a, a ∉ S → k.1 a = 0)
    (y : K → S) :
    wordCounts (wordEmbedding S y) = k ↔ wordCounts y = faceCounts S k hk := by
  constructor
  · intro h
    apply Subtype.ext
    funext a
    have he : count (wordEmbedding S y) a.1 = k.1 a.1 :=
      congrFun (congrArg Subtype.val h) a.1
    rw [count_wordEmbedding] at he
    exact he
  · intro h
    apply Subtype.ext
    funext a
    by_cases ha : a ∈ S
    · have he : count y ⟨a, ha⟩ = k.1 a :=
        congrFun (congrArg Subtype.val h) ⟨a, ha⟩
      exact (count_wordEmbedding S y ⟨a, ha⟩).trans he
    · exact (count_wordEmbedding_off S y a ha).trans (hk a ha).symm

/-- Exact full-alphabet histogram mass equals the face histogram mass of
the restricted reference. This holds for every reference law, regardless
of its total mass or support away from the target histogram. -/
theorem countLaw_face (S : Set A) (k : Counts (A := A) (Fintype.card K))
    (hk : ∀ a, a ∉ S → k.1 a = 0) (Q : (K → A) → ℝ) :
    countLaw Q k = countLaw (fun y : K → S => Q (fun i => (y i).1)) (faceCounts S k hk) := by
  unfold countLaw fiberMass
  simp only [Finset.sum_filter]
  symm
  apply Fintype.sum_of_injective (wordEmbedding S) (wordEmbedding S).injective
  · intro x hx
    have hn : wordCounts x ≠ k := fun he => hx (wordCounts_in_face S k hk x he)
    simp only [if_neg hn]
  · intro y
    rw [wordCounts_eq_faceCounts_iff S k hk y]
    rfl

end Words

section Physical

variable {L K A B : Type} [Fintype L] [DecidableEq L]
  [Fintype K] [DecidableEq K]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [∀ l, DecidableEq (H l)] in
theorem probability_restrict
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (g : B → A)
    (ρ : Matrix (∀ l, K → H l) (∀ l, K → H l) ℂ) (y : K → B) :
    probability (M ∘ g) ρ y = probability M ρ (g ∘ y) := rfl

/-- The actual output set of a restricted effect family is exactly the
restriction of full physical output laws. No normalization is performed. -/
theorem outputSet_restrict
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (g : B → A) :
    outputSet (K := K) (M ∘ g) =
      (fun Q => fun y : K → B => Q (g ∘ y)) '' outputSet M := by
  ext Q
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨recordLinear M ρ, ⟨ρ, hρ, rfl⟩, rfl⟩
  · rintro ⟨R, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact ⟨ρ, hρ, rfl⟩

/-- A support-face comparison always has a full physical extension, obtained
by using its very same grouped-separable input against the original POVM. -/
theorem exists_full_output
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (g : B → A)
    {Q : (K → B) → ℝ} (hQ : Q ∈ outputSet (M ∘ g)) :
    ∃ R ∈ outputSet M, ∀ y : K → B, R (g ∘ y) = Q y := by
  rw [outputSet_restrict M g] at hQ
  obtain ⟨R, hR, he⟩ := hQ
  exact ⟨R, hR, congrFun he⟩

end Physical

end Extensions.RepetitionPOVMRestriction
