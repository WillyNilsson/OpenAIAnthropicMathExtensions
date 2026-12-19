import Extensions.RepetitionPOVMClosure
import Extensions.RepetitionCountLaw

/-!
# A literal faithful one-column reference law

Uniform mixing of the normalized global product basis states gives the
physical output law `Tr(M_a) / dim`. It is strictly positive on every nonzero
positive effect. The construction also applies to restricted alphabets,
where its total mass can be below one.
-/

noncomputable section

namespace Extensions.RepetitionPOVMFaithful

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionMarginal RepetitionRate RepetitionTensorPower
open RepetitionPOVM RepetitionPOVMClosure RepetitionPOVMState RepetitionCountLaw
open scoped Classical MatrixOrder ComplexOrder

variable {L A : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- Put an actual one-column density in the singleton-copy coordinates. -/
def singletonState (ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Matrix (∀ l, PUnit.{1} → H l) (∀ l, PUnit.{1} → H l) ℂ :=
  ρ.submatrix (Equiv.piCongrRight (fun l => Equiv.funUnique PUnit.{1} (H l)))
    (Equiv.piCongrRight (fun l => Equiv.funUnique PUnit.{1} (H l)))

omit [DecidableEq L] [∀ l, DecidableEq (H l)] in
theorem singletonState_mem {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ}
    (hρ : ρ ∈ separableStates) : singletonState ρ ∈ separableStates :=
  reindex_mem (fun l => Equiv.funUnique PUnit.{1} (H l)) hρ

omit [Fintype L] [DecidableEq L] [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)] in
theorem outcomeEffect_one (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (y : PUnit → A) : outcomeEffect M y = singletonState (M (y PUnit.unit)) := by
  ext x z
  change (∏ k : PUnit, M (y k) (fun l => x l k) (fun l => z l k)) = _
  rw [Fintype.prod_unique]
  rfl

omit [∀ l, DecidableEq (H l)] in
theorem probability_singletonState
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ) (y : PUnit → A) :
    probability M (singletonState ρ) y = Third.rt (ρ * M (y PUnit.unit)) := by
  rw [probability, outcomeEffect_one, singletonState, singletonState,
    Matrix.submatrix_mul_equiv, rt_submatrix_equiv]

/-- The one-column Born law of every actual separable density is attainable
in the repeated-record interface. -/
theorem oneCopyLaw_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {ρ : Matrix (∀ l, H l) (∀ l, H l) ℂ} (hρ : ρ ∈ separableStates) :
    (fun y : PUnit → A => Third.rt (ρ * M (y PUnit.unit))) ∈ outputSet M := by
  refine ⟨singletonState ρ, singletonState_mem hρ, ?_⟩
  ext y
  exact probability_singletonState M ρ y

omit [DecidableEq L] in
/-- Every global basis density is an actual normalized product input. -/
theorem basisState_mem (e : ∀ l, H l) : rankOne (Pi.single e (1 : ℂ)) ∈ separableStates := by
  apply subset_convexHull ℝ productPureStates
  refine ⟨fun l => Pi.single (e l) (1 : ℂ), ?_, ?_⟩
  · intro l
    simp [vecSq, Pi.single_apply, apply_ite]
  · rw [productVector_single]

theorem basisLaw_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (e : ∀ l, H l) :
    (fun y : PUnit → A => (M (y PUnit.unit) e e).re) ∈ outputSet M := by
  have h := oneCopyLaw_mem_outputSet M (basisState_mem e)
  convert h using 1
  ext y
  rw [trace_rankOne_mul]
  simp [qform, dotProduct, Pi.single_apply]

/-- The one-column law obtained from uniform classical mixing of all
normalized product basis inputs. -/
def faithfulLaw (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (a : A) : ℝ :=
  (Fintype.card (∀ l, H l) : ℝ)⁻¹ * Third.rt (M a)

/-- The trace reference is physically attained; it is not an abstract
full-support distribution postulated for the comparison argument. -/
theorem faithfulLaw_mem_outputSet [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    (fun y : PUnit → A => faithfulLaw M (y PUnit.unit)) ∈ outputSet M := by
  have h := outputSet_mixture M (uniform (A := ∀ l, H l)) uniform_isProb
    (fun e => fun y : PUnit → A => (M (y PUnit.unit) e e).re)
    (fun e => basisLaw_mem_outputSet M e)
  convert h using 1
  ext y
  simp only [faithfulLaw, Third.rt, Matrix.trace, Matrix.diag, Complex.re_sum,
    uniform, Finset.mul_sum]

omit [∀ l, DecidableEq (H l)] in
theorem faithfulLaw_nonneg
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a) (a : A) :
    0 ≤ faithfulLaw M a :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Complex.nonneg_iff.mp (hM a).posSemidef.trace_nonneg).1

omit [∀ l, DecidableEq (H l)] in
/-- The actual one-column reference is positive at every nonzero effect. -/
theorem faithfulLaw_pos [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ a, 0 ≤ M a) (a : A) (hne : M a ≠ 0) : 0 < faithfulLaw M a := by
  have ht := Complex.nonneg_iff.mp (hM a).posSemidef.trace_nonneg
  have hn : (M a).trace.re ≠ 0 := by
    intro hr
    apply hne
    apply (hM a).posSemidef.trace_eq_zero_iff.mp
    exact Complex.ext hr ht.2.symm
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (lt_of_le_of_ne ht.1 (Ne.symm hn))

/-- Completeness of the original POVM normalizes the faithful law. -/
theorem faithfulLaw_isProb [Fintype A] [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : IsPOVM M) :
    RepetitionClassical.IsProb (faithfulLaw M) := by
  refine ⟨faithfulLaw_nonneg M hM.1, ?_⟩
  have hc : (Fintype.card (∀ l, H l) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [faithfulLaw, ← Finset.mul_sum, Third.rt, ← Complex.re_sum,
    ← Matrix.trace_sum, hM.2, Matrix.trace_one, Complex.natCast_re, inv_mul_cancel₀ hc]

end Extensions.RepetitionPOVMFaithful
