import Extensions.RepetitionTensorTheorem
import Extensions.RepetitionPurification

/-!
# Physical parallel repetition from the positive tensor theorem

Every support function below optimizes actual complex normalized product
states across laboratories. A laboratory can entangle all of its copies.
The upper bounds also hold for every classical mixture of those states.
-/
noncomputable section
namespace Extensions.RepetitionLaw
open Matrix Finset RepetitionPolar RepetitionGram RepetitionMarginal
open RepetitionOperational RepetitionPurification RepetitionPrefactor RepetitionTensorPower
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {L : Type} [Fintype L] [DecidableEq L]
    {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- The actual square root is a rectangular purification, including singular and zero scores. -/
theorem sqrt_gram (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hY : 0 ≤ Y) :
    CFC.sqrt Y * (CFC.sqrt Y)ᴴ = Y := by
  rw [(CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Y hY]

/-- All-copy upper bound for the actual separable-input quantum score.
The two-copy quantity includes the conjugate score and retains complex local inputs. -/
theorem support_copies_le_pairValue (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (n : ℕ) :
    support (copies (K := Fin n) Y) ≤ pairValue Y ^ n := by
  let T := CFC.sqrt Y
  have hT : T * Tᴴ = Y := sqrt_gram Y hY
  rw [← hT, support_copies_purification]
  calc
    support (copies (K := Fin n) (rankOne (purificationVector T))) ≤
        positiveLocalNorm (copies (K := Fin n) (rankOne (purificationVector T))) := support_le_b _
    _ = positiveLocalNorm (rankOne (purificationVector T)) ^ n :=
      RepetitionTensorTheorem.powerNorm_eq_pow _ (rankOne_nonneg _) n
    _ = pairValue (T * Tᴴ) ^ n := by rw [purification_norm_eq_pairValue]

/-- The actual two-copy conjugate control quantity is exactly multiplicative
along every tensor power, even for complex scores. -/
theorem pairValue_copies (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (n : ℕ) :
    pairValue (copies (K := Fin n) Y) = pairValue Y ^ n := by
  let T := CFC.sqrt Y
  have hT : T * Tᴴ = Y := sqrt_gram Y hY
  rw [← hT, pairValue_copies_eq_powerNorm,
    RepetitionTensorTheorem.powerNorm_eq_pow _ (rankOne_nonneg _),
    purification_norm_eq_pairValue]

/-- Exact even-copy parallel repetition for every positive score real in a
product basis. All laboratory vectors remain arbitrary complex vectors. -/
theorem real_even_repetition (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (hreal : Yᵀ = Y) (n : ℕ) :
    support (copies (K := Fin (2 * n)) Y) =
      support (copies (K := Fin 2) Y) ^ n := by
  rw [support_even_eq_pairValue_sq Y hreal, pairValue_copies Y hY,
    ← pow_mul, Nat.mul_comm n 2, pow_mul, pairValue_sq_of_symmetric Y hreal]

/-- Literal Born-probability bound for every allowed grouped separable input. -/
theorem separable_repetition_bound (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) (n : ℕ)
    {ρ : Matrix (∀ l, Fin n → H l) (∀ l, Fin n → H l) ℂ}
    (hρ : ρ ∈ separableStates) :
    Third.rt (ρ * copies (K := Fin n) Y) ≤ pairValue Y ^ n :=
  (separable_score_le_support _ hρ).trans (support_copies_le_pairValue Y hY n)

/-- One-copy physical support is bounded by the actual two-copy control value. -/
theorem support_le_pairValue (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) (hY : 0 ≤ Y) :
    support Y ≤ pairValue Y := by
  simpa only [support_copies_one, pow_one] using support_copies_le_pairValue Y hY 1

#print axioms support_copies_le_pairValue
#print axioms real_even_repetition
#print axioms separable_repetition_bound
end Extensions.RepetitionLaw
