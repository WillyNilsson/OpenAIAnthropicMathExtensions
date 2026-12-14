import Extensions.ObservationExactLabelFidelity
import Extensions.ObservationPhysicalLabelOptimality

/-!
# One actual four-laboratory family with exact attained Bell optima

The code and labels are selected internally. The same source pair retains
the previously verified geometry, persistent-frame threshold and matching
dimension bounds, and now has exact attained unconditional Bell optima in
each explicitly defined operational class. General measurable-policy
representation is not an assumption or conclusion of this theorem.
-/

open Matrix Finset
open scoped Classical
noncomputable section

namespace Extensions.ObservationExactFourLab

open ObservationCodedOperators ObservationCodeExistence ObservationFourLabConverse
open ObservationRealLabelConditions ObservationRealLabelQuantum
open ObservationFourLabPolynomial ObservationPhysicalLabelOptimality
open ObservationMomentNecessity ObservationExactLabelFidelity
open ObservationCodedFidelity ObservationOperationalDecoder ObservationLabeledCover

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- The exact values give a strictly positive quantitative gap already at
n=1. The earlier separate coarse high/low bounds did not establish that case. -/
theorem optimized_exact_gap_bounds {n k : ℕ} (H : Matrix I J Bit)
    (p : L → ℝ) (c : L → Bool) (hc : OptimizedFourLabCertificate n k H p c)
    (hn : 1 ≤ n) :
    0 < (1 - 2 / (Fintype.card (Bits I) : ℝ)^2) *
        (1 - (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ)) ∧
      (1 - 2 / (Fintype.card (Bits I) : ℝ)^2) *
        (1 - (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ)) ≤
      (1 - falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ))) -
        (totalWeight H / (Fintype.card (Bits I) : ℝ) +
          falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ))) := by
  let d : ℝ := Fintype.card (Bits I)
  have hd : 2 ≤ d := by
    have hpow : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ (1 : ℕ) := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hcard : 2 ≤ Fintype.card (Bits I) := by
      rw [hc.terminalDimension, hc.terminalBits]
      exact hpow
    change (2 : ℝ) ≤ (Fintype.card (Bits I) : ℝ)
    exact_mod_cast hcard
  have hd0 : 0 < d := by linarith
  have hA : 0 < 1 - 2 / d^2 := by
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos hd0)).mpr
    nlinarith
  have hq := exponential_error_lt_one n hn
  have hC : 0 < 1 - (1 + (81 / 128 : ℝ)^n) / d := by
    apply sub_pos.mpr
    apply (div_lt_one hd0).mpr
    linarith
  have hb : falseMass p c ≤ 1 / d^2 := hc.labelConditions.falseMass_le
  have hfirst : 1 - 2 / d^2 ≤ 1 - 2 * falseMass p c := by
    calc
      _ = 1 - 2 * (1 / d^2) := by ring
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hb (by norm_num)) 1
  have hsecond : 1 - (1 + (81 / 128 : ℝ)^n) / d ≤ 1 - totalWeight H / d :=
    sub_le_sub_left (div_le_div_of_nonneg_right hc.codeWeight hd0.le) 1
  constructor
  · exact mul_pos hA hC
  · change (1 - 2 / d^2) * (1 - (1 + (81 / 128 : ℝ)^n) / d) ≤ _
    calc
      _ ≤ (1 - 2 * falseMass p c) * (1 - totalWeight H / d) :=
        mul_le_mul hfirst hsecond hC.le (hA.le.trans hfirst)
      _ = _ := by dsimp [d]; ring

/-- Exact operational optimality and the complete inherited certificate refer
to the same code, weights, orthogonal labels and literal source matrices.
The parent's first-signal field is the actual four-frame inequality at k+1. -/
structure ExactFourLabCertificate (n k : ℕ)
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) : Prop
    extends OptimizedFourLabCertificate n k H p c where
  fourFrameBlindThrough : FourFrameBlindThrough k H p c
  labelLower : (k : ℝ)^3 * ((2 : ℝ)^n)^4 / 2048 ≤ (Fintype.card L : ℝ)
  helperCLower : (k : ℝ)^3 * ((2 : ℝ)^n)^12 / 2048 ≤
    (Fintype.card (L × Helper J) : ℝ)
  highOptimum : ExactBellOptimum H (realHighSource H p c)
    (1 - falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ)))
  lowOptimum : ExactBellOptimum H (realLowSource H p c)
    (totalWeight H / (Fintype.card (Bits I) : ℝ) +
      falseMass p c * (1 - totalWeight H / (Fintype.card (Bits I) : ℝ)))
  strictGap : bellOverlap (highMap H (labelCut (realLowSource H p c))) <
    bellOverlap (highMap H (labelCut (realHighSource H p c)))
  quantitativeGap :
    0 < (1 - 2 / (Fintype.card (Bits I) : ℝ)^2) *
        (1 - (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ)) ∧
      (1 - 2 / (Fintype.card (Bits I) : ℝ)^2) *
        (1 - (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ)) ≤
      bellOverlap (highMap H (labelCut (realHighSource H p c))) -
        bellOverlap (highMap H (labelCut (realLowSource H p c)))

/-- Every n>=1 and k>=3 admits one internally selected actual quantum pair
with the inherited complete certificate, full four-frame threshold, matching
dimension orders, and exact attained high/low optima. No code, moment,
erasure, decoder-value, or operational-converse premise is supplied. -/
theorem exists_fourLab_exact_fidelity (n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, ∃ H : Code n, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      ExactFourLabCertificate n k H p c := by
  obtain ⟨ℓ, H, p, c, hc, hblind, _, hlabel, hhelper⟩ :=
    exists_fourLab_exact_threshold_with_matching_bounds n k hn hk
  obtain ⟨hhigh, hlow⟩ := real_sources_exact_optima H p
    (fun l => (hc.labelConditions.positive l).le) c hc.labelConditions.total
  have hgap := optimized_exact_gap_bounds H p c hc hn
  refine ⟨ℓ, H, p, c, {
    toOptimizedFourLabCertificate := hc
    fourFrameBlindThrough := hblind
    labelLower := ?_
    helperCLower := ?_
    highOptimum := hhigh
    lowOptimum := hlow
    strictGap := ?_
    quantitativeGap := ?_ }⟩
  · simpa only [Fintype.card_fin] using hlabel
  · simpa only [Fintype.card_prod, Fintype.card_fun] using hhelper
  · rw [hhigh.decoderValue, hlow.decoderValue]
    exact sub_pos.mp (hgap.1.trans_le hgap.2)
  · rw [hhigh.decoderValue, hlow.decoderValue]
    exact hgap

#print axioms exists_fourLab_exact_fidelity

end Extensions.ObservationExactFourLab
