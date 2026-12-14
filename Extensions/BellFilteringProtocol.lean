import Extensions.BellAsymptotic
import Extensions.BellBlockLaws
import Extensions.BellCountCoupling
import Extensions.BellFilterConstruction
import Extensions.BellMeanConstraint

/-!
# Finite filtering, reserve, symmetrization and PPT preparation

The output is an actual normalized law on Bell signs. Its reserve is an
independent pushforward of the target count, concatenation uses explicit
coordinates, and coordinate averaging preserves the count law. The finite
error and Fourier budget bounds therefore apply to the physical channel
class in `BellFormationOptimum`.
-/

noncomputable section

namespace Extensions.BellFilteringProtocol

open Finset BellWalsh BellFourierFilter BellBlockLaws BellCountCoupling
open BellAsymptotic BellFilterConstruction BellTraceNorm
open BellChannelRepresentation (CompletelyPositive transposeConjugate)

variable {n l : ℕ}

theorem histogram_expectation {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : ι → ℝ) (X : ι → κ) (f : κ → ℝ) :
    ∑ k, histogram w X k * f k = ∑ i, w i * f (X i) := by
  simp only [histogram_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem histogram_pushforward {ι κ α : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [DecidableEq α] (w : ι → ℝ) (X : ι → κ) (Y : κ → α) :
    histogram (fun k => histogram w X k) Y = histogram w (fun i => Y (X i)) := by
  ext a
  simp only [histogram_apply]
  have h := histogram_expectation w X (fun k => if Y k = a then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, histogram_apply] using h

theorem histogram_sub {ι α : Type} [Fintype ι] [DecidableEq α]
    (w v : ι → ℝ) (X : ι → α) :
    histogram w X - histogram v X = histogram (fun i => w i-v i) X := by
  ext a
  simp only [Finsupp.sub_apply, histogram_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem histogram_injective_apply {ι α : Type} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (X : ι → α) (hX : Function.Injective X) (i : ι) :
    histogram w X (X i) = w i := by
  classical
  simp only [histogram_apply, hX.eq_iff]
  simp

theorem histogram_support {ι α : Type} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (X : ι → α) :
    (histogram w X).support ⊆ Finset.univ.image X := by
  classical
  intro a ha
  by_contra h
  have hn : ∀ i, X i ≠ a := by
    intro i hi
    exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hz : histogram w X a = 0 := by simp [histogram_apply, hn]
  exact Finsupp.mem_support_iff.mp ha hz

theorem l1_histogram_injective {ι α : Type} [Fintype ι] [DecidableEq α]
    (w : ι → ℝ) (X : ι → α) (hX : Function.Injective X) :
    l1 (histogram w X) = ∑ i, |w i| := by
  classical
  rw [l1_on _ _ (histogram_support w X), Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i _
    rw [histogram_injective_apply w X hX i]
  · exact fun i _ j _ h => hX h

theorem tv_histogram_injective {ι α : Type} [Fintype ι] [DecidableEq α]
    (w v : ι → ℝ) (X : ι → α) (hX : Function.Injective X) :
    tv (histogram w X) (histogram v X) = (∑ i, |w i-v i|)/2 := by
  rw [tv, histogram_sub, l1_histogram_injective _ _ hX]

def countHistogram (μ : Word n → ℝ) : ℤ →₀ ℝ :=
  histogram μ (fun s => (plusCount s : ℤ))

theorem countHistogram_eq_plusMass (μ : Word n → ℝ) :
    countHistogram μ = histogram (BellSymmetry.plusMass μ)
      (fun j : Fin (n+1) => (j.val : ℤ)) := by
  have hm : BellSymmetry.plusMass μ = fun j => histogram μ plusLevel j := by
    funext j
    rw [plusMass_eq_sum_plusLevel, histogram_apply]
  rw [hm, histogram_pushforward]
  rfl

theorem totalVariation_eq_count_tv {μ ν : Word n → ℝ}
    (hμ : BellSymmetry.exchangeable μ) (hν : BellSymmetry.exchangeable ν) :
    totalVariation μ ν = tv (countHistogram μ) (countHistogram ν) := by
  rw [countHistogram_eq_plusMass, countHistogram_eq_plusMass,
    tv_histogram_injective]
  · exact congrArg (fun x : ℝ => x/2) (BellSymmetry.plusMass_l1 hμ hν)
  · intro i j h
    apply Fin.ext
    dsimp at h
    exact_mod_cast h

theorem plusCount_relabel (π : Equiv.Perm (Fin n)) (s : Word n) :
    plusCount (BellSymmetry.relabel π s) = plusCount s := by
  simp only [plusCount_eq_sub_hammingWeight, BellSymmetry.hammingWeight_relabel]

theorem countHistogram_average (μ : Word n → ℝ) :
    countHistogram (BellSymmetry.average μ) = countHistogram μ := by
  ext j
  simp only [countHistogram, histogram_apply]
  let f : Word n → ℝ := fun s => if (plusCount s : ℤ) = j then μ s else 0
  have hf (s : Word n) : BellSymmetry.average f s =
      if (plusCount s : ℤ) = j then BellSymmetry.average μ s else 0 := by
    simp only [BellSymmetry.average, f, plusCount_relabel]
    split_ifs <;> simp
  simpa only [hf, f] using BellSymmetry.average_mass f


def reserveIndex (l : ℕ) (j0 t : ℤ) : Fin (l+1) :=
  ⟨(reserve l j0 t).toNat, by
    have h0 := reserve_nonneg l j0 t
    have h1 := reserve_le l j0 t
    omega⟩

def reserveWord (l : ℕ) (j0 t : ℤ) : Word l :=
  BellSymmetry.representative (reserveIndex l j0 t).rev

theorem plusCount_reserveWord (l : ℕ) (j0 t : ℤ) :
    (plusCount (reserveWord l j0 t) : ℤ) = reserve l j0 t := by
  have h : plusLevel (reserveWord l j0 t) = reserveIndex l j0 t := by
    rw [plusLevel_eq_rev_level]
    simp [reserveWord, BellSymmetry.level_representative]
  have hv := congrArg (fun k : Fin (l+1) => (k.val : ℤ)) h
  simpa only [plusLevel, reserveIndex, Int.toNat_of_nonneg (reserve_nonneg l j0 t)] using hv

def reserveLaw {m : ℕ} (P : Word m → ℝ) (l : ℕ) (j0 : ℤ) : Word l → ℝ :=
  fun s => histogram P (fun t => reserveWord l j0 (plusCount t : ℤ)) s

theorem reserveLaw_isLaw {m : ℕ} (P : Word m → ℝ) (hP : IsLaw P)
    (l : ℕ) (j0 : ℤ) : IsLaw (reserveLaw P l j0) := by
  constructor
  · exact histogram_nonneg P _ hP.1
  · have h := histogram_expectation P
      (fun t => reserveWord l j0 (plusCount t : ℤ)) (fun _ => 1)
    simpa only [mul_one, reserveLaw, hP.2] using h

theorem reserveLaw_budget {m : ℕ} (P : Word m → ℝ) (hP : IsLaw P)
    (l : ℕ) (j0 : ℤ) : fourierBudget (reserveLaw P l j0) ≤ (2 : ℝ)^l :=
  fourierBudget_le_dimension (reserveLaw_isLaw P hP l j0)

theorem histogram_product_pushforward {ι κ η α : Type}
    [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] [DecidableEq α]
    (u : ι → ℝ) (v : κ → ℝ) (X : κ → η) (Y : ι × η → α) :
    histogram (productWeight u (fun k => histogram v X k)) Y =
      histogram (productWeight u v) (fun ab => Y (ab.1, X ab.2)) := by
  simp only [histogram_product, histogram_pushforward]

theorem countHistogram_joinLaw (μ : Word n → ℝ) (ν : Word l → ℝ) :
    countHistogram (joinLaw μ ν) =
      histogram (productWeight μ ν)
        (fun ab => (plusCount ab.1 : ℤ) + (plusCount ab.2 : ℤ)) := by
  ext j
  simp only [countHistogram, histogram_apply]
  rw [← (joinEquiv n l).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro ab _
  simp only [joinLaw_symm, plusCount_join_symm, Nat.cast_add, productWeight]

theorem countHistogram_join_reserve {m : ℕ} (μ : Word n → ℝ) (P : Word m → ℝ)
    (l : ℕ) (j0 : ℤ) :
    countHistogram (joinLaw μ (reserveLaw P l j0)) =
      histogram (productWeight μ P)
        (fun ab => (plusCount ab.1 : ℤ) + reserve l j0 (plusCount ab.2 : ℤ)) := by
  rw [countHistogram_joinLaw]
  unfold reserveLaw
  rw [histogram_product_pushforward]
  simp only [plusCount_reserveWord]


def sourceFilter (q r : ℕ) (N : ℝ) (j0 : ℤ) (s : Word n) : ℝ :=
  countFilter q r (Real.pi/N) (j0 : ℝ) (plusCount s : ℝ)

theorem sourceFilter_nonneg (q r : ℕ) (N : ℝ) (j0 : ℤ) (s : Word n) :
    0 ≤ sourceFilter q r N j0 s := countFilter_nonneg _ _ _ _ _

theorem sourceFilterNormalizer_ge_plusMass (μ : Word n → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) {q : ℕ} (hq : 0 < q) (r : ℕ) (N : ℝ)
    (j : Fin (n+1)) :
    BellSymmetry.plusMass μ j ≤ filterNormalizer μ (sourceFilter q r N (j.val : ℤ)) := by
  rw [plusMass_eq_sum_plusLevel, filterNormalizer]
  apply Finset.sum_le_sum
  intro s _
  split_ifs with hs
  · have hc : plusCount s = j.val := congrArg Fin.val hs
    simp only [sourceFilter, hc, Int.cast_natCast, countFilter_center hq, mul_one, le_refl]
  · exact mul_nonneg (hμ s) (sourceFilter_nonneg q r N _ s)

theorem sourceFilterNormalizer_pos (μ : Word n → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) {q : ℕ} (hq : 0 < q) (r : ℕ) (N : ℝ)
    (j : Fin (n+1)) (hj : 0 < BellSymmetry.plusMass μ j) :
    0 < filterNormalizer μ (sourceFilter q r N (j.val : ℤ)) :=
  hj.trans_le (sourceFilterNormalizer_ge_plusMass μ hμ hq r N j)

def protocolLaw (μ : Word n → ℝ) (P : Word (n+l) → ℝ)
    (q r : ℕ) (j0 : ℤ) : Word (n+l) → ℝ :=
  BellSymmetry.average (joinLaw
    (filteredWeight μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) (reserveLaw P l j0))

theorem protocolLaw_isLaw (μ : Word n → ℝ) (P : Word (n+l) → ℝ)
    (hμ : IsLaw μ) (hP : IsLaw P) (q r : ℕ) (j0 : ℤ)
    (hZ : 0 < filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) :
    IsLaw (protocolLaw μ P q r j0) := by
  have hf := filteredWeight_nonneg μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)
    hμ.1 (sourceFilter_nonneg q r _ j0)
  have hr := reserveLaw_isLaw P hP l j0
  constructor
  · exact BellSymmetry.average_nonneg _ (joinLaw_nonneg hf hr.1)
  · rw [protocolLaw, BellSymmetry.average_mass, joinLaw_mass,
      filteredWeight_sum _ _ hZ, hr.2, mul_one]

theorem protocolLaw_exchangeable (μ : Word n → ℝ) (P : Word (n+l) → ℝ)
    (q r : ℕ) (j0 : ℤ) : BellSymmetry.exchangeable (protocolLaw μ P q r j0) :=
  BellSymmetry.average_exchangeable _

theorem protocolLaw_budget (μ : Word n → ℝ) (P : Word (n+l) → ℝ)
    (hP : IsLaw P) {q : ℕ} (hq : 0 < q) (r : ℕ) (j0 : ℤ)
    (hN : 0 < n+l)
    (hZ : 0 < filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) :
    fourierBudget (protocolLaw μ P q r j0) ≤
      (Real.exp (Real.pi*(r : ℝ)*(q : ℝ)/2) * fourierBudget μ /
        filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) * (2 : ℝ)^l := by
  have hN' : (0 : ℝ) < ((n+l : ℕ) : ℝ) := by exact_mod_cast hN
  have hn : (n : ℝ) ≤ ((n+l : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n l
  have hf := fourierBudget_normalized_filter_pi_le hq r ((n+l : ℕ) : ℝ)
    (j0 : ℝ) hN' hn μ hZ
  have hfeq : (fun s => countFilter q r (Real.pi/((n+l : ℕ) : ℝ))
      (j0 : ℝ) (plusCount s : ℝ) * μ s /
        filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) =
      filteredWeight μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0) := by
    funext s
    simp only [filteredWeight, sourceFilter, mul_comm]
  rw [hfeq] at hf
  have hb : 0 ≤ fourierBudget (filteredWeight μ
      (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ fourierBudget (joinLaw
        (filteredWeight μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0))
        (reserveLaw P l j0)) := BellSymmetry.budget_average_le _
    _ = _ := budget_joinLaw _ _
    _ ≤ fourierBudget (filteredWeight μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) *
        (2 : ℝ)^l := mul_le_mul_of_nonneg_left (reserveLaw_budget P hP l j0) hb
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)


theorem sourceFilter_window_tail {q : ℕ} (hq : 0 < q) (r : ℕ)
    (j0 : ℤ) (hj0 : 0 ≤ j0) (hj1 : j0 ≤ (n : ℤ))
    (hN : 0 < n+l) (W : ℝ) (hW : 0 < W) (s : Word n)
    (hs : W < |(((plusCount s : ℤ)-j0 : ℤ) : ℝ)|) :
    sourceFilter q r ((n+l : ℕ) : ℝ) j0 s ≤
      (((n+l : ℕ) : ℝ)/((q : ℝ)*W))^(2*r) := by
  have hN' : (0 : ℝ) < ((n+l : ℕ) : ℝ) := by exact_mod_cast hN
  have hd : W ≤ |(plusCount s : ℝ)-(j0 : ℝ)| := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hs.le
  have h0 : (0 : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hj0
  have h1 : (j0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj1
  have h2 : (plusCount s : ℝ) ≤ (n : ℝ) := by exact_mod_cast plusCount_le s
  have h3 : (0 : ℝ) ≤ (plusCount s : ℝ) := Nat.cast_nonneg _
  have hdN : |(plusCount s : ℝ)-(j0 : ℝ)| ≤ ((n+l : ℕ) : ℝ) := by
    rw [abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) l]
  exact countFilter_window_tail hq r _ W _ _ hN' hW hd hdN

/-- The complete finite construction, with arbitrary exchangeable target,
its actual centered second moment, and actual adjacent-count variation. -/
theorem protocolLaw_error (μ : Word n → ℝ) (P : Word (n+l) → ℝ)
    (hμ : IsLaw μ) (hP : IsLaw P) (hPx : BellSymmetry.exchangeable P)
    {q : ℕ} (hq : 0 < q) (r : ℕ) (j0 : ℤ)
    (hj0 : 0 ≤ j0) (hj1 : j0 ≤ (n : ℤ)) (hN : 0 < n+l)
    (W c d : ℝ) (hW : 0 < W) (hd : 0 < d)
    (hlo : (j0 : ℝ)+d ≤ c) (hhi : c+d ≤ (j0 : ℝ)+l)
    (hZ : 0 < filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) :
    totalVariation P (protocolLaw μ P q r j0) ≤
      secondMoment P (fun s => (plusCount s : ℝ)) c / d^2 +
      (((n+l : ℕ) : ℝ)/((q : ℝ)*W))^(2*r) /
        filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0) +
      W * adjacentVariation (countHistogram P) := by
  rw [totalVariation_eq_count_tv hPx (protocolLaw_exchangeable μ P q r j0),
    tv_symm, protocolLaw, countHistogram_average, countHistogram_join_reserve]
  have h := filtered_reserve_error μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)
    P (fun s => (plusCount s : ℤ)) (fun s => (plusCount s : ℤ)) j0 l W c d
    ((((n+l : ℕ) : ℝ)/((q : ℝ)*W))^(2*r)) hμ.1
    (sourceFilter_nonneg q r _ j0) hP.1 hμ.2 hP.2 hZ hW.le hd (by positivity)
    hlo hhi (fun s hs => sourceFilter_window_tail hq r j0 hj0 hj1 hN W hW s hs)
  simpa only [countHistogram, Int.cast_natCast] using h

theorem countHistogram_productLaw (p : ℝ) (N : ℕ) :
    countHistogram (BellTensorPower.productLaw p N) =
      BellMeanConstraint.binomialHistogram p N := by
  rw [countHistogram_eq_plusMass, BellTensorPower.plusMass_productLaw]
  rfl

theorem productLaw_secondMoment (p : ℝ) (N : ℕ) :
    secondMoment (BellTensorPower.productLaw p N)
      (fun s => (plusCount s : ℝ)) ((N : ℝ)*p) = (N : ℝ)*p*(1-p) := by
  have h := plusMass_expectation (BellTensorPower.productLaw p N)
    (fun j => ((j.val : ℝ)-(N : ℝ)*p)^2)
  rw [BellTensorPower.plusMass_productLaw] at h
  simp only [plusLevel] at h
  have hv := BellMeanConstraint.binomialMass_variance p N
  rw [secondMoment] at hv ⊢
  rw [← h]
  exact hv

/-- Explicit finite approximation of the literal i.i.d. target sign law. -/
theorem finite_iid_protocol (μ : Word n → ℝ) (hμ : IsLaw μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {q : ℕ} (hq : 0 < q) (r : ℕ) (j0 : ℤ)
    (hj0 : 0 ≤ j0) (hj1 : j0 ≤ (n : ℤ)) (hN : 0 < n+l)
    (W d : ℝ) (hW : 0 < W) (hd : 0 < d)
    (hlo : (j0 : ℝ)+d ≤ ((n+l : ℕ) : ℝ)*p)
    (hhi : ((n+l : ℕ) : ℝ)*p+d ≤ (j0 : ℝ)+l)
    (hZ : 0 < filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) :
    ∃ ν : Word (n+l) → ℝ, IsLaw ν ∧
      totalVariation (BellTensorPower.productLaw p (n+l)) ν ≤
        ((n+l : ℕ) : ℝ)*p*(1-p)/d^2 +
        (((n+l : ℕ) : ℝ)/((q : ℝ)*W))^(2*r) /
          filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0) +
        W/(2*Real.sqrt (((n+l+1 : ℕ) : ℝ)*p*(1-p))) ∧
      fourierBudget ν ≤
        (Real.exp (Real.pi*(r : ℝ)*(q : ℝ)/2) * fourierBudget μ /
          filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) * (2 : ℝ)^l := by
  let P := BellTensorPower.productLaw p (n+l)
  have hP : IsLaw P :=
    ⟨BellTensorPower.productLaw_nonneg hp.le hp1.le _, BellTensorPower.productLaw_sum _ _⟩
  refine ⟨protocolLaw μ P q r j0, protocolLaw_isLaw μ P hμ hP q r j0 hZ, ?_,
    protocolLaw_budget μ P hP hq r j0 hN hZ⟩
  have he := protocolLaw_error μ P hμ hP (BellTensorPower.productLaw_exchangeable _ _)
    hq r j0 hj0 hj1 hN W (((n+l : ℕ) : ℝ)*p) d hW hd hlo hhi hZ
  have hv := mul_le_mul_of_nonneg_left
    (BellMeanConstraint.binomialHistogram_adjacentVariation_le hp hp1 (n+l)) hW.le
  simp only [mul_one_div] at hv
  simp only [P, productLaw_secondMoment, countHistogram_productLaw] at he
  exact he.trans (by linarith)


/-- Integer rounding of any proved finite Fourier budget gives an actual
CP, trace-preserving and completely PPT-preserving preparation channel. -/
theorem prepare_law_at_ceiling (hn : 0 < n) (P ν : Word n → ℝ)
    (hP : IsLaw P) (hν : IsLaw ν) (K ε : ℝ)
    (hB : fourierBudget ν ≤ K) (he : totalVariation P ν ≤ ε) :
    1 ≤ ⌈K⌉₊ ∧ (⌈K⌉₊ : ℝ) ≤ 2*K ∧
      ∃ F : Mat (Fin ⌈K⌉₊ × Fin ⌈K⌉₊) →ₗ[ℂ] Mat (Word n × Word n),
        CompletelyPositive F ∧ (∀ ρ, (F ρ).trace = ρ.trace) ∧
        CompletelyPositive (transposeConjugate F) ∧
        traceDistance (mixture P) (F BellChannelInput.bell) ≤ ε := by
  have hK : 1 ≤ K := (fourierBudget_ge_one hν.2).trans hB
  have hM : 1 ≤ ⌈K⌉₊ := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one hK)
  refine ⟨hM, ?_, ?_⟩
  · have hc := Nat.ceil_lt_add_one (show 0 ≤ K by linarith)
    linarith
  · apply (BellFormationOptimum.operational_finite_error_iff hn ⌈K⌉₊ hM
      P hP.1 hP.2 ε).mpr
    refine ⟨ν, ⟨hν.1, hν.2.le, hB.trans (Nat.le_ceil _)⟩, ?_⟩
    simpa only [error_eq_totalVariation hν.2] using he

def protocolBudget (μ : Word n → ℝ) (l q r : ℕ) (j0 : ℤ) : ℝ :=
  (Real.exp (Real.pi*(r : ℝ)*(q : ℝ)/2) * fourierBudget μ /
    filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) * (2 : ℝ)^l

def iidErrorBound (n l q r : ℕ) (p W d Z : ℝ) : ℝ :=
  ((n+l : ℕ) : ℝ)*p*(1-p)/d^2 +
  (((n+l : ℕ) : ℝ)/((q : ℝ)*W))^(2*r)/Z +
  W/(2*Real.sqrt (((n+l+1 : ℕ) : ℝ)*p*(1-p)))

/-- Finite physical preparation of the actual grouped i.i.d. tensor state,
at the ceiling of the explicit filtering-and-reserve resource bound. -/
theorem finite_iid_quantum (μ : Word n → ℝ) (hμ : IsLaw μ)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {q : ℕ} (hq : 0 < q) (r : ℕ) (j0 : ℤ)
    (hj0 : 0 ≤ j0) (hj1 : j0 ≤ (n : ℤ)) (hN : 0 < n+l)
    (W d : ℝ) (hW : 0 < W) (hd : 0 < d)
    (hlo : (j0 : ℝ)+d ≤ ((n+l : ℕ) : ℝ)*p)
    (hhi : ((n+l : ℕ) : ℝ)*p+d ≤ (j0 : ℝ)+l)
    (hZ : 0 < filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0)) :
    let K := protocolBudget μ l q r j0
    let ε := iidErrorBound n l q r p W d
      (filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0))
    1 ≤ ⌈K⌉₊ ∧ (⌈K⌉₊ : ℝ) ≤ 2*K ∧
      ∃ F : Mat (Fin ⌈K⌉₊ × Fin ⌈K⌉₊) →ₗ[ℂ] Mat (Word (n+l) × Word (n+l)),
        CompletelyPositive F ∧ (∀ ρ, (F ρ).trace = ρ.trace) ∧
        CompletelyPositive (transposeConjugate F) ∧
        traceDistance (BellTensorPower.groupedTensor p (n+l))
          (F BellChannelInput.bell) ≤ ε := by
  obtain ⟨ν, hν, he, hB⟩ := finite_iid_protocol μ hμ hp hp1 hq r j0
    hj0 hj1 hN W d hW hd hlo hhi hZ
  have hP : IsLaw (BellTensorPower.productLaw p (n+l)) :=
    ⟨BellTensorPower.productLaw_nonneg hp.le hp1.le _, BellTensorPower.productLaw_sum _ _⟩
  simpa only [BellTensorPower.groupedTensor_eq_mixture] using
    prepare_law_at_ceiling hN (BellTensorPower.productLaw p (n+l)) ν hP hν
      (protocolBudget μ l q r j0)
      (iidErrorBound n l q r p W d
        (filterNormalizer μ (sourceFilter q r ((n+l : ℕ) : ℝ) j0))) hB he

end Extensions.BellFilteringProtocol
