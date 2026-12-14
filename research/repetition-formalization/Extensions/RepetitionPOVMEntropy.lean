import Extensions.RepetitionPOVM
import Extensions.RepetitionPOVMClosure
import Extensions.RepetitionPairFamily
import Extensions.RepetitionRelativeEntropy
import Extensions.RepetitionCountLaw

/-!
# Actual relative-entropy and type-probability lower/upper bounds

The proved all-copy physical moment bound is applied to literal Born output
laws. A normalized paired tilt controls every copy number, including odd
numbers. Gibbs' inequality then gives the exact dual-rate KL lower bound.
The same physical moment also bounds exact type probabilities.
-/

noncomputable section

namespace Extensions.RepetitionPOVMEntropy

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionTensorPower RepetitionClassical RepetitionRelativeEntropy
open RepetitionCountLaw RepetitionPOVM RepetitionPairFamily
open scoped Classical MatrixOrder ComplexOrder

section Classical

variable {K A : Type} [Fintype K] [DecidableEq K] [Fintype A]

/-- A nonnegative reference supporting a probability has positive
exponential moment, even when its total mass is below one. -/
theorem moment_pos_of_support (p q f : A → ℝ) (hp : IsProb p)
    (hq : ∀ a, 0 ≤ q a) (hs : Supports p q) :
    0 < RepetitionRelativeEntropy.moment q f := by
  have hp0 : 0 < ∑ a, p a := by rw [hp.2]; norm_num
  obtain ⟨a, _, ha⟩ := (Finset.sum_pos_iff_of_nonneg (fun a _ => hp.1 a)).mp hp0
  have hqa : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm (hs a (ne_of_gt ha)))
  apply (Finset.sum_pos_iff_of_nonneg
    (fun a _ => mul_nonneg (hq a) (Real.exp_nonneg (f a)))).mpr
  exact ⟨a, Finset.mem_univ _, mul_pos hqa (Real.exp_pos _)⟩

/-- The literal iid law has the prescribed one-site expectation. -/
theorem expectation_iid_coordinate (r : A → ℝ) (hr : IsProb r) (v : A → ℝ) (k : K) :
    expectation (iid r) (fun y : K → A => v (y k)) = ∑ a, r a * v a := by
  have hK : (inferInstance : DecidableEq K) = Classical.decEq K := Subsingleton.elim _ _
  cases hK
  have he (y : K → A) : iid r y * v (y k) =
      productLaw (fun j a => r a * if j = k then v a else 1) y := by
    simp only [iid, productLaw, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [expectation, he]
  rw [sum_productLaw]
  have hf (j : K) : (∑ a, r a * if j = k then v a else 1) =
      if j = k then ∑ a, r a * v a else 1 := by
    by_cases hj : j = k <;> simp only [hj, if_true, if_false, mul_one, hr.2]
  simp only [hf, Fintype.prod_ite_eq']

/-- The expectation of the additive score is exactly the number of columns
times the target one-column score. -/
theorem expectation_iid_score (r : A → ℝ) (hr : IsProb r) (v : A → ℝ) :
    expectation (iid r) (fun y : K → A => ∑ k, v (y k)) =
      (Fintype.card K : ℝ) * ∑ a, r a * v a := by
  rw [expectation_sum]
  simp only [expectation_iid_coordinate r hr v, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq K] in
/-- Additive word scores depend only on the exact histogram. -/
theorem score_eq_count_score (v : A → ℝ) (x : K → A) :
    (∑ k, v (x k)) = ∑ a, (count x a : ℝ) * v a := by
  have he (a : A) : (count x a : ℝ) * v a =
      ∑ k, if x k = a then v a else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp only [he]
  rw [Finset.sum_comm]
  simp

/-- Exact type mass times its exponential score is bounded by the actual
full exponential moment of any nonnegative record law. -/
theorem type_mass_mul_exp_le_moment (Q : (K → A) → ℝ)
    (hQ : ∀ y, 0 ≤ Q y) (v : A → ℝ) (k : Counts (A := A) (Fintype.card K)) :
    countLaw Q k * Real.exp (∑ a, (k.1 a : ℝ) * v a) ≤ RepetitionPOVM.moment Q v := by
  have hc : countLaw Q k * Real.exp (∑ a, (k.1 a : ℝ) * v a) =
      ∑ y ∈ univ.filter (fun y : K → A => wordCounts y = k),
        Q y * Real.exp (∑ i, v (y i)) := by
    rw [countLaw, fiberMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    have hyk := Finset.mem_filter.mp hy |>.2
    have hscore : (∑ i, v (y i)) = ∑ a, (k.1 a : ℝ) * v a := by
      rw [score_eq_count_score]
      exact congrArg (fun t : Counts (A := A) (Fintype.card K) =>
        ∑ a, (t.1 a : ℝ) * v a) hyk
    rw [hscore]
  rw [hc, RepetitionPOVM.moment]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun y _ _ => mul_nonneg (hQ y) (Real.exp_nonneg _))

end Classical

section Physical

variable {L A : Type} [Fintype L] [DecidableEq L] [Fintype A]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

omit [Fintype A] in
theorem outputSet_nonneg {K : Type} [Fintype K] [DecidableEq K]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    {Q : (K → A) → ℝ} (hQ : Q ∈ outputSet M) : ∀ y, 0 ≤ Q y := by
  obtain ⟨ρ, hρ, rfl⟩ := hQ
  exact probability_nonneg M hM ρ (separableStates_density hρ).1

/-- A normalized actual conjugate-pair support bounds the full physical
record moment by one at every copy number. -/
theorem moment_le_one_of_pair_normalized
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (v : A → ℝ)
    (hv : support (localTensor (RepetitionPOVM.tilted M v)
      (RepetitionPOVM.tilted M v)ᵀ) = 1)
    (n : ℕ) {Q : (Fin n → A) → ℝ} (hQ : Q ∈ outputSet M) :
    RepetitionPOVM.moment Q v ≤ 1 := by
  have h := moment_le_pairValue M hM v n hQ
  simpa only [RepetitionPurification.pairValue, hv, Real.sqrt_one, one_pow] using h

/-- Every actual physical record law satisfies the exact normalized-tilt
relative-entropy lower bound. Reference normalization is not assumed. -/
theorem kl_lower_of_pair_normalized
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (r : A → ℝ) (hr : IsProb r) (v : A → ℝ)
    (hv : support (localTensor (RepetitionPOVM.tilted M v)
      (RepetitionPOVM.tilted M v)ᵀ) = 1)
    (n : ℕ) {Q : (Fin n → A) → ℝ} (hQ : Q ∈ outputSet M)
    (hs : Supports (iid r) Q) :
    (n : ℝ) * RepetitionPairOptimizer.targetScore r v ≤ kl (iid r) Q := by
  have hq := outputSet_nonneg M hM hQ
  have hz := moment_pos_of_support (iid r) Q (fun y => ∑ i, v (y i))
    (iid_isProb r hr) hq hs
  have hb := moment_le_one_of_pair_normalized M hM v hv n hQ
  have hg := gibbs_lower_of_moment_pos (iid r) Q (fun y => ∑ i, v (y i))
    (iid_isProb r hr) hq hz hs
  rw [expectation_iid_score r hr v, Fintype.card_fin] at hg
  have hl := Real.log_nonpos hz.le hb
  change (n : ℝ) * (∑ a, r a * v a) ≤ _
  linarith

/-- The universal lower bound is the actual compact Gram family's dual
rate, with the optimizing tilt produced by the finite physical theorem. -/
theorem kl_lower_rate [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hsum : (∑ a, M a) ≤ 1) (hne : ∀ a, M a ≠ 0)
    (r : A → ℝ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a)
    (n : ℕ) {Q : (Fin n → A) → ℝ} (hQ : Q ∈ outputSet M)
    (hs : Supports (iid r) Q) :
    (n : ℝ) * RepetitionPairDuality.rate (family M) r ≤ kl (iid r) Q := by
  obtain ⟨v, _, _, _, _, _, _, _, hv, _, hrate, _⟩ :=
    exists_physical_pair_optimizer M hM hsum hne r hr hrpos
  rw [hrate]
  exact kl_lower_of_pair_normalized M hM r hr v hv n hQ hs

/-- The actual Born probability of an exact histogram obeys the matching
exponential upper bound, for every input and every copy number. -/
theorem type_probability_upper_of_pair_normalized
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (v : A → ℝ)
    (hv : support (localTensor (RepetitionPOVM.tilted M v)
      (RepetitionPOVM.tilted M v)ᵀ) = 1)
    (n : ℕ) {Q : (Fin n → A) → ℝ} (hQ : Q ∈ outputSet M)
    (k : Counts (A := A) (Fintype.card (Fin n))) :
    countLaw Q k ≤
      Real.exp (-(∑ a, (k.1 a : ℝ) * v a)) := by
  have hb := type_mass_mul_exp_le_moment Q (outputSet_nonneg M hM hQ) v
    k
  have hu := moment_le_one_of_pair_normalized M hM v hv n hQ
  have hc : countLaw Q k *
      Real.exp (∑ a, (k.1 a : ℝ) * v a) ≤ 1 := hb.trans hu
  calc
    _ ≤ 1 / Real.exp (∑ a, (k.1 a : ℝ) * v a) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr hc
    _ = _ := by rw [Real.exp_neg, one_div]

end Physical

end Extensions.RepetitionPOVMEntropy
