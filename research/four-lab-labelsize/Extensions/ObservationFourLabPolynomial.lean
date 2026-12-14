import Extensions.ObservationRealLabelExistence
import Extensions.ObservationRealLabelQuantum

/-!
# The four-laboratory theorem with polynomial helper dimension

Both the full-rank binary code and the real moment-cancelling labels are
selected inside the existence theorem. A single pair of literal quantum
source matrices has every stated geometric, observational, operational and
dimension property. The universal low-source converse covers the full PPT
channel class on the specified cut and hence the proved local subclasses.
-/

noncomputable section

open Matrix Finset
open scoped Classical ComplexOrder MatrixOrder

namespace Extensions.ObservationFourLabPolynomial

open ObservationCodedOperators ObservationCodedStates ObservationCodedFidelity
open ObservationCodeExistence ObservationLabeledCover ObservationFourLabConverse
open ObservationRealLabelConditions ObservationRealLabelExistence ObservationRealLabelQuantum
open ObservationLocalOperations ObservationFiniteLOCC ObservationMeasuredLOCC BellCompletion

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Full optimized four-laboratory certificate. The parent certificate concerns
these exact `H`, `p`, and `c`; the extra fields record the internally obtained
code estimate and the resulting natural-number C-dimension bound. -/
structure OptimizedFourLabCertificate (n k : ℕ)
    (H : Matrix I J Bit) (p : L → ℝ) (c : L → Bool) : Prop
    extends RealFourLabCertificate k (1 / (Fintype.card (Bits I) : ℝ)^2) 131072 H p c where
  terminalBits : Fintype.card I = n
  codeWeight : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n
  helperCPolynomial :
    Fintype.card (L × Helper J) ≤ 131072 * k^3 * Fintype.card (Bits I)^12
  lowConverseExponential :
    ∀ F : Mat (ObservationRealLabelQuantum.CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I),
      IsPPTChannel F → bellOverlap (F (labelCut (realLowSource H p c))) ≤
        (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
          1 / (Fintype.card (Bits I) : ℝ)^2

theorem optimized_fourLab_certificate [Nonempty I]
    (n k : ℕ) (H : Matrix I J Bit)
    (hI : Fintype.card I = n) (hJ : Fintype.card J = 4 * Fintype.card I)
    (hrank : H.rank = Fintype.card I)
    (hweight : totalWeight H ≤ 1 + (81 / 128 : ℝ)^n)
    (p : L → ℝ) (c : L → Bool) (hk : 3 ≤ k)
    (hlabels : LabelConditions k (1 / (Fintype.card (Bits I) : ℝ)^2) 131072 p c) :
    OptimizedFourLabCertificate n k H p c := by
  exact {
    toRealFourLabCertificate := real_fourLab_certificate H hrank hJ p c hk hlabels
    terminalBits := hI
    codeWeight := hweight
    helperCPolynomial := real_helperC_bound_dimension hJ hlabels
    lowConverseExponential := fun F hF =>
      real_low_ppt_bound_of_codeWeight H p c hlabels hweight F hF }

/-- Every finite adaptive local protocol obeys the actual low-source bound. -/
theorem OptimizedFourLabCertificate.finiteLOCC_bound {n k : ℕ}
    {H : Matrix I J Bit} {p : L → ℝ} {c : L → Bool}
    (h : OptimizedFourLabCertificate n k H p c)
    (F : Mat (ObservationRealLabelQuantum.CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : FiniteLOCC F) :
    bellOverlap (F (labelCut (realLowSource H p c))) ≤
      (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
        1 / (Fintype.card (Bits I) : ℝ)^2 :=
  h.lowConverseExponential F hF.isPPTChannel

/-- The proved recursive integral closure is covered by the same converse.
This does not assert representation of arbitrary jointly measurable policies. -/
theorem OptimizedFourLabCertificate.localIntegralClosure_bound {n k rounds : ℕ}
    {H : Matrix I J Bit} {p : L → ℝ} {c : L → Bool}
    (h : OptimizedFourLabCertificate n k H p c)
    (F : Mat (ObservationRealLabelQuantum.CutSource I J L) →ₗ[ℂ] Mat (Bits I × Bits I))
    (hF : LocalIntegralClosure rounds F) :
    bellOverlap (F (labelCut (realLowSource H p c))) ≤
      (1 + (81 / 128 : ℝ)^n) / (Fintype.card (Bits I) : ℝ) +
        1 / (Fintype.card (Bits I) : ℝ)^2 :=
  h.lowConverseExponential F hF.isPPTChannel

/-- For every positive terminal size and every k >= 3, the actual code and
actual finite normalized labels exist, and their quantum sources satisfy the
full separation certificate with dim(C) <= 131072*k^3*d^12 and dim(D)=d^8.
There is no moment certificate, flow existence, code rank, fidelity bound,
or dimension estimate among the premises. -/
theorem exists_fourLab_polynomial_separation (n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k) :
    ∃ ℓ : ℕ, ∃ H : Code n, ∃ p : Fin ℓ → ℝ, ∃ c : Fin ℓ → Bool,
      OptimizedFourLabCertificate n k H p c := by
  let : NeZero n := ⟨by omega⟩
  have hd : 0 < (Fintype.card (Bits (Fin n)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Bits (Fin n)))
  have hd2 : 2 ≤ (Fintype.card (Bits (Fin n)) : ℝ) := by
    have hpow : 2 ≤ 2 ^ n := by
      calc
        2 = 2 ^ (1 : ℕ) := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [show Fintype.card (Bits (Fin n)) = 2 ^ n from dimension_eq n]
    exact_mod_cast hpow
  have hδ : 0 < 1 / (Fintype.card (Bits (Fin n)) : ℝ)^2 := by positivity
  have hδmax : 1 / (Fintype.card (Bits (Fin n)) : ℝ)^2 ≤ 1 / 4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith
  obtain ⟨ℓ, p, c, hlabels⟩ :=
    exists_fin_real_labels k (1 / (Fintype.card (Bits (Fin n)) : ℝ)^2) hk hδ hδmax
  obtain ⟨H, hrank, hweight⟩ := exists_good_fourfold_code n hn
  refine ⟨ℓ, H, p, c, optimized_fourLab_certificate n k H ?_ ?_ ?_ hweight p c hk ?_⟩
  · simp only [Fintype.card_fin]
  · simp only [Fintype.card_fin]
  · simpa only [Fintype.card_fin] using hrank
  · simpa only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hlabels

end Extensions.ObservationFourLabPolynomial
