import Extensions.BellExponentialTilt
import Extensions.BellBinomialTail
import Extensions.BellConverseEndpoints
import Extensions.BellFidelity

/-!
# A direct operational strong converse for Bell formation

The threshold is the actual CP/TP/PPT preparation cost. Exponential
tilting and the finite mean-cost theorem bound every output count test;
the actual independent target passes that test with exponentially high
probability. The proof does not use a potential-theoretic evaluation of
the threshold, nor assume convergence of the attempted output states.
-/

noncomputable section

namespace Extensions.BellStrongConverse

open Matrix Finset Filter BellWalsh BellFourierFilter BellAsymptotic
open BellMeanCorrection BellMeanRegularity BellExponentialTilt BellBinomialTail
open BellConverseEndpoints
open BellProgramCompactness (error feasible)
open scoped Topology MatrixOrder ComplexOrder

theorem target_count_partition (p : ℝ) (n : ℕ) (t : ℝ) :
    lowerCountMass p n t + upperTail (BellTensorPower.productLaw p n) t = 1 := by
  rw [lowerCountMass, upperTail_eq_sum_ite, ← Finset.sum_add_distrib]
  calc
    _ = ∑ s : Word n, BellTensorPower.productLaw p n s := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : (plusCount s : ℝ) < (n : ℝ)*t
      · simp only [h, if_true, not_le.mpr h, if_false, add_zero]
      · simp only [h, if_false, le_of_not_gt h, if_true, zero_add]
    _ = 1 := BellTensorPower.productLaw_sum p n

theorem count_test_error_lower (p : ℝ) (n : ℕ) (t : ℝ) (q : Word n → ℝ) :
    1-lowerCountMass p n t-upperTail q t ≤ error (BellTensorPower.productLaw p n) q := by
  have h := event_difference_le_error (BellTensorPower.productLaw p n) q
    (BellTensorPower.productLaw_sum p n)
    (univ.filter (fun s => (n : ℝ)*t ≤ (plusCount s : ℝ)))
  change upperTail (BellTensorPower.productLaw p n) t-upperTail q t ≤ _ at h
  have hp := target_count_partition p n t
  linarith

/-- A fixed rate below the actual mean cost admits a single count test
whose target rejection and every budget-limited output acceptance both
decay exponentially, uniformly at every positive block length. -/
theorem exists_exponential_count_test {p R : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (hR : (R : EReal) < meanCost p) :
    ∃ t γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 0 < n → ∀ q : Word n → ℝ,
      (∀ s, 0 ≤ q s) → (∑ s, q s ≤ 1) →
      fourierBudget q ≤ Real.exp ((n : ℝ)*R) →
      lowerCountMass p n t ≤ Real.exp (-γ*(n : ℝ)) ∧
      upperTail q t ≤ Real.exp (-γ*(n : ℝ)) := by
  obtain ⟨u, hu, hup, hRu⟩ := exists_lower_mean_threshold hp hp1 hR
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  let c := meanCostReal u
  have hc : (c : EReal) = meanCost u := coe_meanCostReal hu0 hu1
  have hRc : R < c := by rw [← hc] at hRu; exact EReal.coe_lt_coe_iff.mp hRu
  let t := (u+p)/2
  have hut : u < t := by dsimp [t]; linarith
  have htp : t < p := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := by linarith
  let x := (c-R)/2
  have hx : 0 < x := by dsimp [x]; linarith
  let β := min (x*(t-u)) x
  have hβ : 0 < β := lt_min (mul_pos hx (sub_pos.mpr hut)) hx
  obtain ⟨γ₀, hγ₀, htarget⟩ := exists_exponential_lower_tail
    (by linarith : 0 ≤ p) hp1.le htp
  let γ := min β γ₀
  have hγ : 0 < γ := lt_min hβ hγ₀
  refine ⟨t, γ, hγ, ?_⟩
  intro n hn q hq hmass hB
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · refine (htarget n).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right β γ₀) hn0]
  · have htail := upperTail_le_max_of_budget hn hq hmass hx hu.le hc.le hB t
    refine htail.trans (max_le ?_ ?_)
    · apply Real.exp_le_exp.mpr
      have hγb : γ ≤ x*(t-u) := (min_le_left β γ₀).trans (min_le_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left hγb hn0]
    · apply Real.exp_le_exp.mpr
      have hγx : γ ≤ x := (min_le_left β γ₀).trans (min_le_right _ _)
      have he : x ≤ c-R-x*(1-t) := by dsimp [x]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (hγx.trans he) hn0]

theorem exists_exponential_scalar_error {p R : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1) (hR : (R : EReal) < meanCost p) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, 0 < n → ∀ q : Word n → ℝ,
      (∀ s, 0 ≤ q s) → (∑ s, q s ≤ 1) →
      fourierBudget q ≤ Real.exp ((n : ℝ)*R) →
      1-2*Real.exp (-γ*(n : ℝ)) ≤ error (BellTensorPower.productLaw p n) q := by
  obtain ⟨t, γ, hγ, ht⟩ := exists_exponential_count_test hp hp1 hR
  refine ⟨γ, hγ, ?_⟩
  intro n hn q hq hmass hB
  obtain ⟨hP, hQ⟩ := ht n hn q hq hmass hB
  have he := count_test_error_lower p n t q
  linarith

theorem rank_le_exp_rate (n M : ℕ) (hM : 1 ≤ M) {R : ℝ}
    (hR : Real.log (M : ℝ)/((n : ℝ)+1) ≤ R) :
    (M : ℝ) ≤ Real.exp (((n+1 : ℕ) : ℝ)*R) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hl := (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp hR
  have he := Real.exp_le_exp.mpr hl
  simpa only [Real.exp_log hM0, Nat.cast_add, Nat.cast_one, mul_comm] using he

/-- Every actual CP/TP/PPT map with a rate cap below the operational
cost has exponentially large global trace distance, at all lengths. -/
theorem operational_interior_strong_converse {p R : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1)
    (hR : (R : EReal) < quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n M : ℕ, 1 ≤ M →
      ∀ F : QuantumMap n M, IsPPTMap F →
      Real.log (M : ℝ)/((n : ℝ)+1) ≤ R →
      1-2*Real.exp (-γ*((n+1 : ℕ) : ℝ)) ≤
        BellTraceNorm.traceDistance (BellTensorPower.groupedTensor p (n+1))
          (F BellChannelInput.bell) := by
  rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost (by linarith : 0 ≤ p) hp1.le] at hR
  obtain ⟨γ, hγ, he⟩ := exists_exponential_scalar_error hp hp1 hR
  refine ⟨γ, hγ, ?_⟩
  intro n M hM F hF hrate
  have hq := operational_born_feasible n M hM F hF
  have hb := hq.2.2.trans (rank_le_exp_rate n M hM hrate)
  have he' := he (n+1) (Nat.zero_lt_succ n) (born (F BellChannelInput.bell)) hq.1 hq.2.1 hb
  have hl := operational_born_error_lower n M hM (BellTensorPower.productLaw p (n+1))
    ⟨BellTensorPower.productLaw_nonneg (by linarith) hp1.le _,
      BellTensorPower.productLaw_sum p (n+1)⟩ F hF
  rw [BellTensorPower.groupedTensor_eq_mixture]
  exact he'.trans hl

theorem rank_div_dimension_le_exp (n M : ℕ) (hM : 1 ≤ M) {R : ℝ}
    (hR : Real.log (M : ℝ)/((n : ℝ)+1) ≤ R) :
    (M : ℝ)/(2 : ℝ)^(n+1) ≤
      Real.exp (-(Real.log 2-R)*((n+1 : ℕ) : ℝ)) := by
  have hr := rank_le_exp_rate n M hM hR
  have he : (2 : ℝ)^(n+1) = Real.exp (((n+1 : ℕ) : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ Real.exp (((n+1 : ℕ) : ℝ)*R)/(2 : ℝ)^(n+1) :=
      div_le_div_of_nonneg_right hr (by positivity)
    _ = _ := by rw [he, ← Real.exp_sub]; congr 1; ring

theorem operational_pure_strong_converse {R : ℝ}
    (n M : ℕ) (hM : 1 ≤ M) (F : QuantumMap n M) (hF : IsPPTMap F)
    (hrate : Real.log (M : ℝ)/((n : ℝ)+1) ≤ R) :
    1-Real.exp (-(Real.log 2-R)*((n+1 : ℕ) : ℝ)) ≤
      BellTraceNorm.traceDistance (BellTensorPower.groupedTensor 1 (n+1))
        (F BellChannelInput.bell) := by
  have he := operational_pointLaw_error_lower n M hM (zeroWord (n+1)) F hF
  have hr := rank_div_dimension_le_exp n M hM hrate
  rw [BellTensorPower.groupedTensor_eq_mixture, BellMeanEndpoints.productLaw_one]
  linarith

/-- Full physical parameter range in the manuscript, including the
zero-cost separable state and the pure Bell-state endpoint. -/
theorem operational_strong_converse_bound {p R : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (hR : (R : EReal) < quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n M : ℕ, 1 ≤ M →
      ∀ F : QuantumMap n M, IsPPTMap F →
      Real.log (M : ℝ)/((n : ℝ)+1) ≤ R →
      1-2*Real.exp (-γ*((n+1 : ℕ) : ℝ)) ≤
        BellTraceNorm.traceDistance (BellTensorPower.groupedTensor p (n+1))
          (F BellChannelInput.bell) := by
  rcases lt_or_eq_of_le hp with hp' | hp'
  · rcases lt_or_eq_of_le hp1 with hp1' | hp1'
    · exact operational_interior_strong_converse hp' hp1' hR
    · subst p
      rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost (by norm_num : (0 : ℝ) ≤ 1)
        le_rfl, BellMeanEndpoints.meanCost_one] at hR
      have hR' : R < Real.log 2 := EReal.coe_lt_coe_iff.mp hR
      refine ⟨Real.log 2-R, sub_pos.mpr hR', ?_⟩
      intro n M hM F hF hrate
      have he := operational_pure_strong_converse n M hM F hF hrate
      linarith [Real.exp_pos (-(Real.log 2-R)*((n+1 : ℕ) : ℝ))]
  · rw [← hp'] at hR ⊢
    rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) ≤ 1), meanCost_half] at hR
    have hR' : R < 0 := by exact_mod_cast hR
    refine ⟨1, zero_lt_one, ?_⟩
    intro n M hM F hF hrate
    have hlog : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hM)
    have hnonneg : 0 ≤ Real.log (M : ℝ)/((n : ℝ)+1) :=
      div_nonneg hlog (by positivity)
    linarith

/-- Attempted protocols need no vanishing-error premise. A strict gap
between their genuine extended-real limsup resource rate and the actual
formation cost forces exponentially large global trace distance. -/
theorem operational_strong_converse_limsup {p : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (F : (n : ℕ) → QuantumMap n (M n)) (hF : ∀ n, IsPPTMap (F n))
    (hR : upperRate (fun n => (M n : ℝ)) <
      quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      1-2*Real.exp (-γ*((n+1 : ℕ) : ℝ)) ≤
        BellTraceNorm.traceDistance (BellTensorPower.groupedTensor p (n+1))
          (F n BellChannelInput.bell) := by
  obtain ⟨R, hupper, hlower⟩ := EReal.exists_between_coe_real hR
  obtain ⟨γ, hγ, he⟩ := operational_strong_converse_bound hp hp1 hlower
  have hevent : ∀ᶠ n in atTop,
      ((Real.log (M n : ℝ)/((n : ℝ)+1) : ℝ) : EReal) < (R : EReal) :=
    eventually_lt_of_limsup_lt hupper
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hevent] with n hn
  exact he n (M n) (hM n) (F n) (hF n) (EReal.coe_lt_coe_iff.mp hn).le

theorem operational_output_state (n M : ℕ) (hM : 1 ≤ M)
    (F : QuantumMap n M) (hF : IsPPTMap F) :
    0 ≤ F BellChannelInput.bell ∧ Third.rt (F BellChannelInput.bell) = 1 := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨L, hL⟩ := BellChannelRepresentation.operational_channel F hF.1 hF.2.1 hF.2.2
  rw [← hL]
  exact ⟨BellChannelNegativity.output_nonneg L, BellChannelNegativity.output_trace L⟩

theorem operational_traceDistance_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (n M : ℕ) (hM : 1 ≤ M) (F : QuantumMap n M) (hF : IsPPTMap F) :
    BellTraceNorm.traceDistance (BellTensorPower.groupedTensor p (n+1))
      (F BellChannelInput.bell) ≤ 1 := by
  have hstate := operational_output_state n M hM F hF
  exact traceDistance_le_one_of_states _ _ (BellTensorPower.groupedTensor_nonneg hp hp1 _)
    hstate.1 (BellTensorPower.groupedTensor_rt p _) hstate.2

theorem exp_neg_length_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => Real.exp (-γ*((n+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hlen := BellMeanSufficiency.length_tendsto
  have hneg : Tendsto (fun n : ℕ => -γ*((n+1 : ℕ) : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hγ)).mpr hlen
  exact Real.tendsto_exp_atBot.comp hneg

/-- The literal global trace distance tends to one for every attempted
protocol sequence with limsup rate strictly below the operational cost. -/
theorem operational_traceDistance_tendsto_one {p : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (F : (n : ℕ) → QuantumMap n (M n)) (hF : ∀ n, IsPPTMap (F n))
    (hR : upperRate (fun n => (M n : ℝ)) <
      quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    Tendsto (fun n => BellTraceNorm.traceDistance (BellTensorPower.groupedTensor p (n+1))
      (F n BellChannelInput.bell)) atTop (𝓝 1) := by
  obtain ⟨γ, hγ, he⟩ := operational_strong_converse_limsup hp hp1 M hM F hF hR
  have hdecay : Tendsto (fun n : ℕ => 2*Real.exp (-γ*((n+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (exp_neg_length_tendsto hγ).const_mul 2
  have hzero : Tendsto (fun n => 1-BellTraceNorm.traceDistance
      (BellTensorPower.groupedTensor p (n+1)) (F n BellChannelInput.bell)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hdecay
    · exact Filter.Eventually.of_forall fun n => sub_nonneg.mpr
        (operational_traceDistance_le_one (by linarith) hp1 n (M n) (hM n) (F n) (hF n))
    · filter_upwards [he] with n hn
      linarith
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

/-- The same actual count test controls Uhlmann squared fidelity, defined
by all finite common-ancilla purifications. -/
theorem operational_interior_fidelity_strong_converse {p R : ℝ}
    (hp : 1/2 < p) (hp1 : p < 1)
    (hR : (R : EReal) < quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n M : ℕ, 1 ≤ M →
      ∀ F : QuantumMap n M, IsPPTMap F →
      Real.log (M : ℝ)/((n : ℝ)+1) ≤ R →
      BellFidelity.squaredFidelity (BellTensorPower.groupedTensor p (n+1))
        (F BellChannelInput.bell) ≤ 4*Real.exp (-γ*((n+1 : ℕ) : ℝ)) := by
  rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost (by linarith : 0 ≤ p) hp1.le] at hR
  obtain ⟨t, γ, hγ, ht⟩ := exists_exponential_count_test hp hp1 hR
  refine ⟨γ, hγ, ?_⟩
  intro n M hM F hF hrate
  have hq := operational_born_feasible n M hM F hF
  obtain ⟨hP, hQ⟩ := ht (n+1) (Nat.zero_lt_succ n) (born (F BellChannelInput.bell))
    hq.1 hq.2.1 (hq.2.2.trans (rank_le_exp_rate n M hM hrate))
  have hs := operational_output_state n M hM F hF
  have hf := BellFidelity.squaredFidelity_le_twice_test_error
    (BellTensorPower.groupedTensor p (n+1)) (F BellChannelInput.bell) (countTest (n+1) t)
    (BellTensorPower.groupedTensor_nonneg (by linarith) hp1.le _) hs.1
    (BellTensorPower.groupedTensor_rt p _) hs.2
    (countTest_nonneg _ _) (countTest_le_one _ _)
  rw [countTest_acceptance, countTest_tensor_rejection] at hf
  linarith

theorem operational_pure_fidelity_bound {R : ℝ}
    (n M : ℕ) (hM : 1 ≤ M) (F : QuantumMap n M) (hF : IsPPTMap F)
    (hrate : Real.log (M : ℝ)/((n : ℝ)+1) ≤ R) :
    BellFidelity.squaredFidelity (BellTensorPower.groupedTensor 1 (n+1))
      (F BellChannelInput.bell) ≤
        2*Real.exp (-(Real.log 2-R)*((n+1 : ℕ) : ℝ)) := by
  have hq := operational_born_feasible n M hM F hF
  have hs := operational_output_state n M hM F hF
  have hf := BellFidelity.squaredFidelity_le_twice_test_error
    (BellTensorPower.groupedTensor 1 (n+1)) (F BellChannelInput.bell) (countTest (n+1) 1)
    (BellTensorPower.groupedTensor_nonneg (by norm_num) le_rfl _) hs.1
    (BellTensorPower.groupedTensor_rt 1 _) hs.2
    (countTest_nonneg _ _) (countTest_le_one _ _)
  rw [countTest_acceptance, countTest_tensor_rejection, countTest_one_tail,
    lowerCountMass_one, add_zero] at hf
  have hpoint := pointValue_le_budget_div (born (F BellChannelInput.bell)) (zeroWord (n+1))
  have hb := div_le_div_of_nonneg_right hq.2.2 (dimension_pos (n+1)).le
  change fourierBudget (born (F BellChannelInput.bell))/dimension (n+1) ≤
    (M : ℝ)/(2 : ℝ)^(n+1) at hb
  have hr := rank_div_dimension_le_exp n M hM hrate
  linarith

theorem operational_fidelity_strong_converse_bound {p R : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (hR : (R : EReal) < quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n M : ℕ, 1 ≤ M →
      ∀ F : QuantumMap n M, IsPPTMap F →
      Real.log (M : ℝ)/((n : ℝ)+1) ≤ R →
      BellFidelity.squaredFidelity (BellTensorPower.groupedTensor p (n+1))
        (F BellChannelInput.bell) ≤ 4*Real.exp (-γ*((n+1 : ℕ) : ℝ)) := by
  rcases lt_or_eq_of_le hp with hp' | hp'
  · rcases lt_or_eq_of_le hp1 with hp1' | hp1'
    · exact operational_interior_fidelity_strong_converse hp' hp1' hR
    · subst p
      rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost (by norm_num : (0 : ℝ) ≤ 1)
        le_rfl, BellMeanEndpoints.meanCost_one] at hR
      have hR' : R < Real.log 2 := EReal.coe_lt_coe_iff.mp hR
      refine ⟨Real.log 2-R, sub_pos.mpr hR', ?_⟩
      intro n M hM F hF hrate
      have hf := operational_pure_fidelity_bound n M hM F hF hrate
      linarith [Real.exp_pos (-(Real.log 2-R)*((n+1 : ℕ) : ℝ))]
  · rw [← hp'] at hR ⊢
    rw [BellMeanEndpoints.iid_quantumCost_eq_meanCost (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) ≤ 1), meanCost_half] at hR
    have hR' : R < 0 := by exact_mod_cast hR
    refine ⟨1, zero_lt_one, ?_⟩
    intro n M hM F hF hrate
    have hlog : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hM)
    have hnonneg : 0 ≤ Real.log (M : ℝ)/((n : ℝ)+1) :=
      div_nonneg hlog (by positivity)
    linarith

theorem operational_fidelity_strong_converse_limsup {p : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (F : (n : ℕ) → QuantumMap n (M n)) (hF : ∀ n, IsPPTMap (F n))
    (hR : upperRate (fun n => (M n : ℝ)) <
      quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      BellFidelity.squaredFidelity (BellTensorPower.groupedTensor p (n+1))
        (F n BellChannelInput.bell) ≤ 4*Real.exp (-γ*((n+1 : ℕ) : ℝ)) := by
  obtain ⟨R, hupper, hlower⟩ := EReal.exists_between_coe_real hR
  obtain ⟨γ, hγ, he⟩ := operational_fidelity_strong_converse_bound hp hp1 hlower
  have hevent : ∀ᶠ n in atTop,
      ((Real.log (M n : ℝ)/((n : ℝ)+1) : ℝ) : EReal) < (R : EReal) :=
    eventually_lt_of_limsup_lt hupper
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hevent] with n hn
  exact he n (M n) (hM n) (F n) (hF n) (EReal.coe_lt_coe_iff.mp hn).le

/-- End-to-end exponential strong converse below the actual preparation
cost: global trace distance approaches one and squared Uhlmann fidelity
approaches zero, for every allowed sequence of quantum channels. -/
theorem operational_strong_converse {p : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (F : (n : ℕ) → QuantumMap n (M n)) (hF : ∀ n, IsPPTMap (F n))
    (hR : upperRate (fun n => (M n : ℝ)) <
      quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop,
      (1-2*Real.exp (-γ*((n+1 : ℕ) : ℝ)) ≤
        BellTraceNorm.traceDistance (BellTensorPower.groupedTensor p (n+1))
          (F n BellChannelInput.bell)) ∧
      (BellFidelity.squaredFidelity (BellTensorPower.groupedTensor p (n+1))
        (F n BellChannelInput.bell) ≤ 4*Real.exp (-γ*((n+1 : ℕ) : ℝ))) := by
  obtain ⟨γT, hγT, hT⟩ := operational_strong_converse_limsup hp hp1 M hM F hF hR
  obtain ⟨γF, hγF, hFid⟩ := operational_fidelity_strong_converse_limsup hp hp1 M hM F hF hR
  refine ⟨min γT γF, lt_min hγT hγF, ?_⟩
  filter_upwards [hT, hFid] with n hnT hnF
  have hlen : (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hTexp : Real.exp (-γT*((n+1 : ℕ) : ℝ)) ≤
      Real.exp (-(min γT γF)*((n+1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left γT γF) hlen]
  have hFexp : Real.exp (-γF*((n+1 : ℕ) : ℝ)) ≤
      Real.exp (-(min γT γF)*((n+1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right γT γF) hlen]
  constructor <;> linarith

theorem operational_squaredFidelity_tendsto_zero {p : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n)
    (F : (n : ℕ) → QuantumMap n (M n)) (hF : ∀ n, IsPPTMap (F n))
    (hR : upperRate (fun n => (M n : ℝ)) <
      quantumCost (fun n => BellTensorPower.groupedTensor p (n+1))) :
    Tendsto (fun n => BellFidelity.squaredFidelity (BellTensorPower.groupedTensor p (n+1))
      (F n BellChannelInput.bell)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, he⟩ := operational_fidelity_strong_converse_limsup hp hp1 M hM F hF hR
  have hdecay : Tendsto (fun n : ℕ => 4*Real.exp (-γ*((n+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (exp_neg_length_tendsto hγ).const_mul 4
  apply squeeze_zero' ?_ he hdecay
  exact Filter.Eventually.of_forall fun n => BellFidelity.squaredFidelity_nonneg _ _
    (BellTensorPower.groupedTensor_nonneg (by linarith) hp1 _) (operational_output_state n
      (M n) (hM n) (F n) (hF n)).1

end Extensions.BellStrongConverse
