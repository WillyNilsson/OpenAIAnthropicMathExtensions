import Extensions.RepetitionClassical
import Extensions.RepetitionSymmetric
import Mathlib.Data.Fintype.Perm

/-!
# Actual finite count laws and symmetrized pair/singleton comparisons

Probability laws are literal nonnegative real weights. Counts take values in
a finite type of natural vectors of the correct total. The pair/singleton
law is defined on actual words and symmetrized by a uniform permutation of
their positions. A separate iid component gives full support.
-/

noncomputable section

namespace Extensions.RepetitionCountLaw

open Finset RepetitionClassical
open scoped Classical

variable {I A B P S : Type*}
variable [DecidableEq I]

def count [Fintype I] (x : I → A) (a : A) : ℕ :=
  (univ.filter fun i => x i = a).card

omit [DecidableEq I] in
theorem count_le [Fintype I] (x : I → A) (a : A) :
    count x a ≤ Fintype.card I := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)

omit [DecidableEq I] in
theorem sum_count [Fintype I] [Fintype A] (x : I → A) :
    ∑ a, count x a = Fintype.card I := by
  simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

def Counts [Fintype A] (n : ℕ) := {k : A → ℕ // ∑ a, k a = n}

def encodeCounts [Fintype A] {n : ℕ} (k : Counts (A := A) n) : A → Fin (n + 1) :=
  fun a => ⟨k.1 a, Nat.lt_succ_of_le (by
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq k.2)⟩

theorem encodeCounts_injective [Fintype A] (n : ℕ) :
    Function.Injective (encodeCounts (A := A) (n := n)) := by
  intro x y h
  apply Subtype.ext
  funext a
  exact congrArg Fin.val (congrFun h a)

instance [Fintype A] (n : ℕ) : Fintype (Counts (A := A) n) :=
  Fintype.ofInjective encodeCounts (encodeCounts_injective n)

def wordCounts [Fintype I] [Fintype A] (x : I → A) : Counts (A := A) (Fintype.card I) :=
  ⟨count x, sum_count x⟩

def countLaw [Fintype I] [Fintype A] (p : (I → A) → ℝ)
    (k : Counts (A := A) (Fintype.card I)) : ℝ :=
  fiberMass p wordCounts k

theorem countLaw_isProb [Fintype I] [Fintype A] (p : (I → A) → ℝ)
    (hp : IsProb p) : IsProb (countLaw p) :=
  fiberMass_isProb p wordCounts hp

def wordPerm (π : Equiv.Perm I) : (I → A) ≃ (I → A) where
  toFun x i := x (π i)
  invFun x i := x (π.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [DecidableEq I] in
theorem count_wordPerm [Fintype I] (π : Equiv.Perm I) (x : I → A) (a : A) :
    count (wordPerm π x) a = count x a :=
  RepetitionSymmetric.occupation_comp_perm x π a

omit [DecidableEq I] in
theorem wordCounts_wordPerm [Fintype I] [Fintype A]
    (π : Equiv.Perm I) (x : I → A) : wordCounts (wordPerm π x) = wordCounts x := by
  apply Subtype.ext
  funext a
  exact count_wordPerm π x a

omit [DecidableEq I] in
theorem exists_wordPerm_of_counts_eq [Fintype I] [Fintype A]
    (x y : I → A) (h : wordCounts x = wordCounts y) :
    ∃ π : Equiv.Perm I, x = wordPerm π y := by
  exact RepetitionSymmetric.exists_perm_of_occupation_eq x y
    (fun a => congrFun (congrArg Subtype.val h) a)

def uniform [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

theorem uniform_isProb [Fintype A] [Nonempty A] : IsProb (uniform (A := A)) := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc

theorem isProb_comp_equiv [Fintype A] [Fintype B]
    (p : B → ℝ) (e : A ≃ B) (hp : IsProb p) : IsProb (fun a => p (e a)) := by
  refine ⟨fun a => hp.1 (e a), ?_⟩
  rw [e.sum_comp]
  exact hp.2

def symLaw [Fintype I] (p : (I → A) → ℝ) (x : I → A) : ℝ :=
  ∑ π : Equiv.Perm I, uniform π * p (wordPerm π x)

theorem symLaw_isProb [Fintype I] [Fintype A] (p : (I → A) → ℝ)
    (hp : IsProb p) : IsProb (symLaw p) :=
  mixture_isProb uniform (fun π x => p (wordPerm π x)) uniform_isProb
    (fun π => isProb_comp_equiv p (wordPerm π) hp)

theorem symLaw_wordPerm [Fintype I] (p : (I → A) → ℝ)
    (π : Equiv.Perm I) (x : I → A) : symLaw p (wordPerm π x) = symLaw p x := by
  unfold symLaw uniform
  simp only [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ => p (wordPerm σ x))

theorem symLaw_eq_of_counts_eq [Fintype I] [Fintype A]
    (p : (I → A) → ℝ) (x y : I → A) (h : wordCounts x = wordCounts y) :
    symLaw p x = symLaw p y := by
  obtain ⟨π, rfl⟩ := exists_wordPerm_of_counts_eq x y h
  exact symLaw_wordPerm p π y

theorem countLaw_comp_wordPerm [Fintype I] [Fintype A]
    (p : (I → A) → ℝ) (π : Equiv.Perm I)
    (k : Counts (A := A) (Fintype.card I)) :
    countLaw (fun x => p (wordPerm π x)) k = countLaw p k := by
  simp only [countLaw, fiberMass, Finset.sum_filter]
  apply Fintype.sum_equiv (wordPerm π)
  intro x
  rw [wordCounts_wordPerm]

theorem countLaw_symLaw [Fintype I] [Fintype A]
    (p : (I → A) → ℝ) (k : Counts (A := A) (Fintype.card I)) :
    countLaw (symLaw p) k = countLaw p k := by
  unfold countLaw fiberMass symLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ π : Equiv.Perm I, uniform π * countLaw (fun x => p (wordPerm π x)) k) = _
  simp_rw [countLaw_comp_wordPerm]
  rw [← Finset.sum_mul, uniform_isProb.2, one_mul]
  rfl

def iid [Fintype I] (r : A → ℝ) : (I → A) → ℝ := productLaw (fun _ : I => r)

theorem iid_isProb [Fintype I] [Fintype A] (r : A → ℝ) (hr : IsProb r) :
    IsProb (iid (I := I) r) := by
  have he : (inferInstance : DecidableEq I) = Classical.decEq I := Subsingleton.elim _ _
  cases he
  exact productLaw_isProb _ (fun _ => hr)

omit [DecidableEq I] in
theorem iid_pos [Fintype I] (r : A → ℝ) (hr : ∀ a, 0 < r a) (x : I → A) :
    0 < iid r x := Finset.prod_pos (fun i _ => hr (x i))

omit [DecidableEq I] in
theorem iid_wordPerm [Fintype I] (r : A → ℝ) (π : Equiv.Perm I) (x : I → A) :
    iid r (wordPerm π x) = iid r x :=
  Equiv.prod_comp π (fun i => r (x i))

abbrev PairSites (P S : Type*) := (P × Bool) ⊕ S

def pairAssembly : ((P → A × A) × (S → A)) ≃ (PairSites P S → A) where
  toFun z := fun i => match i with
    | .inl (j, false) => (z.1 j).1
    | .inl (j, true) => (z.1 j).2
    | .inr s => z.2 s
  invFun x := (fun j => (x (.inl (j, false)), x (.inl (j, true))), fun s => x (.inr s))
  left_inv z := by
    apply Prod.ext
    · funext j
      exact Prod.eta (z.1 j)
    · rfl
  right_inv x := by
    funext i
    rcases i with ⟨j, b⟩ | s
    · cases b <;> rfl
    · rfl

def pairSource [Fintype P] [Fintype S] (μ : A × A → ℝ) (u : A → ℝ)
    (z : (P → A × A) × (S → A)) : ℝ := iid μ z.1 * iid u z.2

theorem pairSource_isProb [Fintype P] [Fintype S] [Fintype A]
    (μ : A × A → ℝ) (u : A → ℝ) (hμ : IsProb μ) (hu : IsProb u) :
    IsProb (pairSource (P := P) (S := S) μ u) := by
  refine ⟨fun z => mul_nonneg ((iid_isProb μ hμ).1 z.1) ((iid_isProb u hu).1 z.2), ?_⟩
  simp only [pairSource, Fintype.sum_prod_type, ← Finset.mul_sum,
    (iid_isProb u hu).2, mul_one]
  exact (iid_isProb μ hμ).2

def pairSingleton [Fintype P] [Fintype S] (μ : A × A → ℝ) (u : A → ℝ)
    (x : PairSites P S → A) : ℝ := pairSource μ u (pairAssembly.symm x)

theorem pairSingleton_isProb [Fintype P] [Fintype S] [Fintype A]
    (μ : A × A → ℝ) (u : A → ℝ) (hμ : IsProb μ) (hu : IsProb u) :
    IsProb (pairSingleton (P := P) (S := S) μ u) :=
  isProb_comp_equiv _ pairAssembly.symm (pairSource_isProb μ u hμ hu)

def comparison [Fintype P] [Fintype S] (μ : A × A → ℝ) (u : A → ℝ)
    (x : PairSites P S → A) : ℝ :=
  (symLaw (pairSingleton μ u) x + iid u x) / 2

theorem comparison_isProb [Fintype P] [Fintype S] [Fintype A]
    (μ : A × A → ℝ) (u : A → ℝ) (hμ : IsProb μ) (hu : IsProb u) :
    IsProb (comparison (P := P) (S := S) μ u) := by
  have hp := symLaw_isProb (I := PairSites P S) (A := A) (pairSingleton μ u)
    (pairSingleton_isProb (P := P) (S := S) μ u hμ hu)
  have hi := iid_isProb (I := PairSites P S) u hu
  refine ⟨fun x => div_nonneg (add_nonneg (hp.1 x) (hi.1 x)) (by norm_num), ?_⟩
  simp_rw [comparison]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hi.2]
  norm_num

theorem comparison_pos [Fintype P] [Fintype S] [Fintype A]
    (μ : A × A → ℝ) (u : A → ℝ) (hμ : IsProb μ) (hu : IsProb u)
    (hu0 : ∀ a, 0 < u a) (x : PairSites P S → A) : 0 < comparison μ u x := by
  have hp := (symLaw_isProb (I := PairSites P S) (A := A) (pairSingleton μ u)
    (pairSingleton_isProb (P := P) (S := S) μ u hμ hu)).1 x
  exact div_pos (add_pos_of_nonneg_of_pos hp (iid_pos u hu0 x)) (by norm_num)

theorem comparison_wordPerm [Fintype P] [Fintype S]
    (μ : A × A → ℝ) (u : A → ℝ) (π : Equiv.Perm (PairSites P S))
    (x : PairSites P S → A) : comparison μ u (wordPerm π x) = comparison μ u x := by
  simp only [comparison, symLaw_wordPerm, iid_wordPerm]

end Extensions.RepetitionCountLaw
