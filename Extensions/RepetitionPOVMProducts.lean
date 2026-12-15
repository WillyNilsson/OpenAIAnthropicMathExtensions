import Extensions.RepetitionPOVMClosure
import Extensions.RepetitionCountLaw
import Mathlib.Data.Fintype.Option

/-!
# Actual finite products and permutation mixtures of record laws

These constructions implement arbitrary independent physical blocks. The
same output set is closed under the exact permutation averaging used by the
count-law comparison. No completeness or probability normalization is needed
for the algebraic closure, so restriction to an outcome face stays valid.
-/

noncomputable section

namespace Extensions.RepetitionPOVMProducts

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionMarginal RepetitionPOVM RepetitionPOVMClosure RepetitionCountLaw
open scoped Classical MatrixOrder ComplexOrder

variable {L K A : Type} [Fintype L] [DecidableEq L]
  [Fintype K] [DecidableEq K]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- The empty record has probability one in an explicitly normalized
physical input, independently of the alphabet or measured effects. -/
theorem outputSet_empty [IsEmpty K]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    (fun _ : K → A => (1 : ℝ)) ∈ outputSet M := by
  obtain ⟨x, hx⟩ := RepetitionAttainment.normalizedVectors_nonempty
    (H := fun l => K → H l)
  have hρ : rankOne (productVector x) ∈ separableStates :=
    subset_convexHull ℝ _ ⟨x, fun l => hx l (Set.mem_univ _), rfl⟩
  refine ⟨rankOne (productVector x), hρ, ?_⟩
  ext y
  have he : outcomeEffect M y = (1 : Matrix (∀ l, K → H l) _ ℂ) := by
    have hc : (fun k : K => M (y k)) =
        (fun _ : K => (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ)) :=
      funext fun k => isEmptyElim k
    rw [outcomeEffect, hc, RepetitionMeasurement.columnProduct_one]
  change Third.rt (rankOne (productVector x) * outcomeEffect M y) = 1
  rw [he, Matrix.mul_one, Third.rt, (separableStates_density hρ).2]
  rfl

/-- Independent preparation of finitely many ordered actual blocks. -/
theorem outputSet_finProd
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (n : ℕ) (Q : Fin n → (K → A) → ℝ) (hQ : ∀ j, Q j ∈ outputSet M) :
    (fun y : Fin n × K → A => ∏ j, Q j (fun k => y (j, k))) ∈ outputSet M := by
  induction n with
  | zero =>
    simpa only [Fin.prod_univ_zero] using (outputSet_empty (K := Fin 0 × K) M)
  | succ n ih =>
    have h := outputSet_product M hM (hQ 0)
      (ih (fun j => Q j.succ) (fun j => hQ j.succ))
    let e : Fin (n + 1) × K ≃ K ⊕ Fin n × K :=
      (Equiv.prodCongr (finSuccEquiv n) (Equiv.refl K)).trans optionProdEquiv
    have hr := outputSet_equiv e M h
    convert hr using 1
    ext y
    rw [Fin.prod_univ_succ]
    congr 1

/-- Independent preparation of any finite indexed collection of actual
record laws is physically attainable on its literal product copy index. -/
theorem outputSet_iProd {J : Type} [Fintype J]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (Q : J → (K → A) → ℝ) (hQ : ∀ j, Q j ∈ outputSet M) :
    (fun y : J × K → A => ∏ j, Q j (fun k => y (j, k))) ∈ outputSet M := by
  have h := outputSet_finProd M hM (Fintype.card J)
    (fun j => Q ((Fintype.equivFin J).symm j))
    (fun j => hQ ((Fintype.equivFin J).symm j))
  have hr := outputSet_equiv (Equiv.prodCongr (Fintype.equivFin J) (Equiv.refl K)) M h
  convert hr using 1
  ext y
  exact ((Fintype.equivFin J).symm.prod_comp (fun j => Q j (fun k => y (j, k)))).symm

/-- Uniform random permutation of all positions is a finite shared-randomness
preparation of actual output laws. -/
theorem symLaw_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {Q : (K → A) → ℝ} (hQ : Q ∈ outputSet M) : symLaw Q ∈ outputSet M := by
  apply outputSet_mixture M uniform uniform_isProb
    (fun π y => Q (wordPerm π y))
  intro π
  exact outputSet_equiv π.symm M hQ

/-- The exact half-and-half mixture used in the comparison construction is
an attainable physical output law. -/
theorem midpoint_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {Q S : (K → A) → ℝ} (hQ : Q ∈ outputSet M) (hS : S ∈ outputSet M) :
    (fun y => (Q y + S y) / 2) ∈ outputSet M := by
  have h := (outputSet_convex M) hQ hS (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Extensions.RepetitionPOVMProducts
