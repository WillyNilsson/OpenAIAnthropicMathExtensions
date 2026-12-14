import Extensions.TerminalCorrection
import Extensions.MatchingFlow

/-!
# Actual finite helper-first Bell-pair achievability

A complete scalar helper measurement is followed by conditional complete
local Kraus instruments. A classical flag identifies exact Bell outputs,
and success is the sum of their actual Born probabilities. Signed ordered
matchings and a residual diagonal ensemble construct this protocol from a
subnormalized matching certificate. The numeric flow-decomposition bridge
is composed separately; no adaptive converse or fidelity optimum is assumed.

Mathematical and technical work: ChatGPT. Research direction and orchestration:
Willy Nilsson.
-/

namespace Extensions.FlowAchievability
open Finset Matrix ComplexConjugate StarEntropy StarMeasure HelperMeasurement
open PurificationTransport InstrumentRefinement RectangularHelper
open scoped Matrix
noncomputable section

/-- A size-`I` matching is an actual pair of injections into the local
terminal alphabets. The matching decomposition is not part of this type. -/
abbrev Matching (A B I : Type) := (I ↪ A) × (I ↪ B)

def edge {A B I : Type} (m : Matching A B I) (i : I) : A × B := (m.1 i, m.2 i)

private theorem edge_injective {A B I : Type} (m : Matching A B I) :
    Function.Injective (edge m) := by
  intro i j h
  exact m.1.injective (congrArg Prod.fst h)

def uniform (I : Type) [Fintype I] : I → ℂ :=
  fun _ => (Real.sqrt (1 / (Fintype.card I : ℝ)) : ℂ)

/-- The canonical normalized maximally entangled vector on the actual
target alphabet. Its normalization requires a nonempty target. -/
def bell (I : Type) [Fintype I] [DecidableEq I] : I × I → ℂ :=
  fun e => Matrix.diagonal (uniform I) e.1 e.2

theorem uniform_mass (I : Type) [Fintype I] [Nonempty I] :
    (∑ i, prob (uniform I) i) = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [prob, uniform, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by positivity : 0 ≤ 1 / (Fintype.card I : ℝ)),
    sum_const, card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hn

theorem bell_mass (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (∑ e, Complex.normSq (bell I e)) = 1 := by
  calc
    (∑ e, Complex.normSq (bell I e)) = ∑ i, prob (uniform I) i := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · simp [bell, prob]
      · intro j _ hj
        simp [bell, Ne.symm hj]
      · simp
    _ = 1 := uniform_mass I

def basis {A I : Type} [DecidableEq A] (f : I ↪ A) : Matrix A I ℂ :=
  fun a i => if f i = a then 1 else 0

def signedBasis {A I : Type} [DecidableEq A] (f : I ↪ A) (s : Signs I) : Matrix A I ℂ :=
  fun a i => if f i = a then (sign s i : ℂ) else 0

theorem basis_ortho {A I : Type} [Fintype A] [DecidableEq A] [DecidableEq I]
    (f : I ↪ A) : ortho (basis f) := by
  intro i j
  rw [sum_eq_single (f i)]
  · by_cases hij : i = j
    · subst j
      simp [basis]
    · have hji : f j ≠ f i := f.injective.ne (Ne.symm hij)
      simp [basis, hij, hji]
  · intro a _ ha
    simp [basis, Ne.symm ha]
  · simp

theorem signedBasis_ortho {A I : Type} [Fintype A] [DecidableEq A] [DecidableEq I]
    (f : I ↪ A) (s : Signs I) : ortho (signedBasis f s) := by
  intro i j
  rw [sum_eq_single (f i)]
  · by_cases hij : i = j
    · subst j
      cases h : s i <;> simp [signedBasis, sign, h]
    · have hji : f j ≠ f i := f.injective.ne (Ne.symm hij)
      simp [signedBasis, hij, hji]
  · intro a _ ha
    simp [signedBasis, Ne.symm ha]
  · simp

def matchingVector {A B I : Type} [Fintype I] [DecidableEq A] [DecidableEq B]
    (m : Matching A B I) (s : Signs I) : A × B → ℂ :=
  synthesis (joint (signedBasis m.1 s) (basis m.2)) (uniform I)

private theorem vector_expansion {A B I : Type} [Fintype I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (s : Signs I) (e : A × B) :
    matchingVector m s e =
      ∑ i, if edge m i = e then (sign s i : ℂ) * uniform I i else 0 := by
  unfold matchingVector synthesis
  apply sum_congr rfl
  intro i _
  by_cases ha : m.1 i = e.1 <;> by_cases hb : m.2 i = e.2 <;>
    simp [joint, signedBasis, basis, edge, Prod.ext_iff, ha, hb]

private theorem vector_at {A B I : Type} [Fintype I] [DecidableEq I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (s : Signs I) (i : I) :
    matchingVector m s (edge m i) = (sign s i : ℂ) * uniform I i := by
  rw [vector_expansion, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [(edge_injective m).ne hj]
  · simp

private theorem vector_outside {A B I : Type} [Fintype I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (s : Signs I) (e : A × B)
    (he : ¬ ∃ i, edge m i = e) : matchingVector m s e = 0 := by
  rw [vector_expansion]
  apply sum_eq_zero
  intro i _
  simp [show edge m i ≠ e from fun h => he ⟨i, h⟩]

/-- The diagonal law of a uniformly populated matching. -/
def cell {A B I : Type} [Fintype I] [DecidableEq A] [DecidableEq B]
    (m : Matching A B I) (e : A × B) : ℝ :=
  ∑ i, if edge m i = e then 1 / (Fintype.card I : ℝ) else 0

private theorem cell_at {A B I : Type} [Fintype I] [DecidableEq I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (i : I) :
    cell m (edge m i) = 1 / (Fintype.card I : ℝ) := by
  rw [cell, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [(edge_injective m).ne hj]
  · simp

private theorem cell_outside {A B I : Type} [Fintype I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (e : A × B)
    (he : ¬ ∃ i, edge m i = e) : cell m e = 0 := by
  unfold cell
  apply sum_eq_zero
  intro i _
  simp [show edge m i ≠ e from fun h => he ⟨i, h⟩]

theorem cell_incidence {A B I : Type} [Fintype I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (e : A × B) :
    cell m e = (∑ i, if edge m i = e then (1 : ℝ) else 0) /
      (Fintype.card I : ℝ) := by
  rw [cell, sum_div]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem matching_mass {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
    (m : Matching A B I) (s : Signs I) :
    (∑ e, Complex.normSq (matchingVector m s e)) = 1 := by
  exact (((signedBasis_ortho m.1 s).joint_ok (basis_ortho m.2)).mass (uniform I)).trans
    (uniform_mass I)

private theorem sign_mean {A B I : Type} [Fintype I] [DecidableEq I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) (e f : A × B) :
    (∑ s : Signs I, conj (matchingVector m s e) * matchingVector m s f) =
      (Fintype.card (Signs I) : ℂ) * (if e = f then (cell m e : ℂ) else 0) := by
  by_cases he : ∃ i, edge m i = e
  · obtain ⟨i, rfl⟩ := he
    by_cases hf : ∃ j, edge m j = f
    · obtain ⟨j, rfl⟩ := hf
      simp_rw [vector_at]
      by_cases hij : i = j
      · subst j
        have hu : conj (uniform I i) * uniform I i =
            (1 / (Fintype.card I : ℝ) : ℂ) := by
          unfold uniform
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by positivity : 0 ≤ 1 / (Fintype.card I : ℝ))]
          simp only [Complex.ofReal_div, Complex.ofReal_one]
        have hterm (s : Signs I) :
            conj ((sign s i : ℂ) * uniform I i) *
              ((sign s i : ℂ) * uniform I i) = (1 / (Fintype.card I : ℝ) : ℂ) := by
          calc
            _ = conj (uniform I i) * uniform I i := by
              cases h : s i <;> simp [sign, h]
            _ = _ := hu
        rw [if_pos rfl, cell_at]
        simp_rw [hterm]
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Complex.ofReal_div, Complex.ofReal_one]
      · have heq : edge m i ≠ edge m j := (edge_injective m).ne hij
        rw [if_neg heq, mul_zero]
        have hterm (s : Signs I) :
            conj ((sign s i : ℂ) * uniform I i) *
              ((sign s j : ℂ) * uniform I j) =
            ((sign s i * sign s j : ℝ) : ℂ) *
              ((Real.sqrt (1 / (Fintype.card I : ℝ)) : ℂ) *
                (Real.sqrt (1 / (Fintype.card I : ℝ)) : ℂ)) := by
          simp only [uniform, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
        simp_rw [hterm, ← sum_mul, ← Complex.ofReal_sum, cancel i j hij,
          Complex.ofReal_zero, zero_mul]
    · have hef : edge m i ≠ f := fun h => hf ⟨i, h⟩
      simp [vector_outside m _ f hf, hef]
  · have hc := cell_outside m e he
    simp [vector_outside m _ e he, hc]

def signWeight (I : Type) [Fintype I] [DecidableEq I] (w : ℝ) : ℝ :=
  w / Fintype.card (Signs I)

def successVector {A B I : Type} [Fintype I] [DecidableEq I]
    [DecidableEq A] [DecidableEq B]
    (m : Matching A B I) (w : ℝ) (s : Signs I) (e : A × B) : ℂ :=
  (Real.sqrt (signWeight I w) : ℂ) * matchingVector m s e

private theorem success_mean {A B I : Type} [Fintype I] [DecidableEq I]
    [DecidableEq A] [DecidableEq B] (m : Matching A B I) {w : ℝ} (hw : 0 ≤ w)
    (e f : A × B) :
    (∑ s : Signs I, conj (successVector m w s e) * successVector m w s f) =
      if e = f then ((w * cell m e : ℝ) : ℂ) else 0 := by
  have hnon : 0 ≤ signWeight I w := div_nonneg hw (Nat.cast_nonneg _)
  have hterm (s : Signs I) :=
    amplitude_pair (w := fun _ : Signs I => signWeight I w)
      (fun _ => hnon) (matchingVector m) s e f
  change (∑ s : Signs I, conj (amplitude (fun _ => signWeight I w) (matchingVector m) s e) *
    amplitude (fun _ => signWeight I w) (matchingVector m) s f) = _
  simp_rw [hterm, ← mul_sum, sign_mean]
  have hn : (Fintype.card (Signs I) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [signWeight, Complex.ofReal_div, Complex.ofReal_natCast, ← mul_assoc,
    div_mul_cancel₀ _ hn]
  split_ifs <;> simp

/-- The matching success table. The weight sum may be below one. -/
def load {A B I J : Type} [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B]
    (m : J → Matching A B I) (w : J → ℝ) (e : A × B) : ℝ :=
  ∑ j, w j * cell (m j) e

private theorem residual_mean {E : Type} [Fintype E] [DecidableEq E]
    (q : E → ℝ) (hq : ∀ e, 0 ≤ q e) (e f : E) :
    (∑ a, conj (if a = e then (Real.sqrt (q a) : ℂ) else 0) *
      (if a = f then (Real.sqrt (q a) : ℂ) else 0)) =
      if e = f then (q e : ℂ) else 0 := by
  rw [sum_eq_single e]
  · by_cases hef : e = f
    · subst f
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hq e)]
    · simp [hef]
  · intro a _ ha
    simp [ha]
  · simp

def ensemble {A B I J : Type} [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] (p : A × B → ℝ)
    (m : J → Matching A B I) (w : J → ℝ) :
    (J × Signs I) ⊕ (A × B) → A × B → ℂ
  | Sum.inl z => successVector (m z.1) (w z.1) z.2
  | Sum.inr a => fun e => if a = e then (Real.sqrt (p a - load m w a) : ℂ) else 0

/-- Signed matching branches plus the actual residual diagonal vectors
have exactly the original reduced density, including zero weights. -/
theorem ensemble_diagonal {A B I J : Type} [Fintype A] [Fintype B] [Fintype I]
    [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq I]
    (p : A × B → ℝ) (m : J → Matching A B I) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hload : ∀ e, load m w e ≤ p e) :
    DiagonalEnsemble p (ensemble p m w) := by
  intro e f
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ j, ∑ s : Signs I, conj (successVector (m j) (w j) s e) *
    successVector (m j) (w j) s f) +
    (∑ a, conj (if a = e then (Real.sqrt (p a - load m w a) : ℂ) else 0) *
      (if a = f then (Real.sqrt (p a - load m w a) : ℂ) else 0)) = _
  simp_rw [success_mean _ (hw _)]
  rw [residual_mean _ (fun e => sub_nonneg.mpr (hload e))]
  by_cases hef : e = f
  · simp only [if_pos hef, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    congr 1
    change load m w e + (p e - load m w e) = p e
    ring
  · simp [hef]

/-! ## Explicit operation class and its physical probabilities -/

/-- One finite helper measurement, followed by a pair of conditional local
instruments. Every completeness equation holds on the whole input space. -/
structure Protocol (A B H I O S T : Type) [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [Fintype O] [Fintype S] [Fintype T]
    [DecidableEq A] [DecidableEq B] [DecidableEq H] where
  helper : O → H → ℂ
  left : O → S → Matrix I A ℂ
  right : O → T → Matrix I B ℂ
  helper_complete : HelperMeasurement.Complete helper
  left_complete : ∀ o, CompleteMatrix (left o)
  right_complete : ∀ o, CompleteMatrix (right o)

section Protocol
variable {A B H I O S T : Type} [Fintype A] [Fintype B] [Fintype H]
  [Fintype I] [Fintype O] [Fintype S] [Fintype T]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

def output (P : Protocol A B H I O S T) (ψ : A × B → H → ℂ)
    (o : O) (s : S) (t : T) : I × I → ℂ :=
  localAction (P.left o s) (P.right o t) (branch P.helper ψ o)

def totalProbability (P : Protocol A B H I O S T) (ψ : A × B → H → ℂ) : ℝ :=
  ∑ o, ∑ s, ∑ t, ∑ e, Complex.normSq (output P ψ o s t e)

def successProbability (P : Protocol A B H I O S T) (ψ : A × B → H → ℂ)
    (flag : O → S → T → Bool) : ℝ :=
  ∑ o, ∑ s, ∑ t, if flag o s t then (∑ e, Complex.normSq (output P ψ o s t e)) else 0

/-- A flagged output equals an actual scalar multiple of the specified
target vector. This includes zero-probability flagged outcomes. -/
def ExactSuccess (P : Protocol A B H I O S T) (ψ : A × B → H → ℂ)
    (flag : O → S → T → Bool) (target : I × I → ℂ) : Prop :=
  ∀ o s t, flag o s t = true →
    ∃ c : ℂ, output P ψ o s t = fun e => c * target e

/-- Complete conditional local instruments preserve total mass after the
actual complete helper measurement. -/
theorem protocol_total_mass (P : Protocol A B H I O S T) (ψ : A × B → H → ℂ) :
    totalProbability P ψ = ∑ e, ∑ h, Complex.normSq (ψ e h) := by
  calc
    totalProbability P ψ = ∑ o, ∑ e, Complex.normSq (branch P.helper ψ o e) := by
      apply sum_congr rfl
      intro o _
      exact TerminalCorrection.pair_mass (P.left_complete o) (P.right_complete o) _
    _ = ∑ e, ∑ h, Complex.normSq (ψ e h) := HelperMeasurement.total_mass P.helper_complete ψ

end Protocol

/-- Achievability in the explicitly defined finite helper-first class.
The target is the canonical Bell vector, the total probability is one,
and the flagged Born probability is exactly `z`. -/
def BellAchievable {A B H I : Type} [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq H] [DecidableEq I]
    (ψ : A × B → H → ℂ) (z : ℝ) : Prop :=
  ∃ (O S T : Type) (_ : Fintype O) (_ : Fintype S) (_ : Fintype T)
    (P : Protocol A B H I O S T) (flag : O → S → T → Bool),
    (∑ e, Complex.normSq (bell I e)) = 1 ∧
    totalProbability P ψ = 1 ∧ successProbability P ψ flag = z ∧
      ExactSuccess P ψ flag (bell I)

private theorem action_scale {A B C D : Type} [Fintype A] [Fintype B]
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) (c : ℂ) (u : A × B → ℂ) :
    localAction L R (fun e => c * u e) = fun e => c * localAction L R u e := by
  have h := Matrix.mulVec_smul (TerminalCorrection.tensor L R) c u
  simpa only [Pi.smul_def, smul_eq_mul, TerminalCorrection.tensor_action] using h

/-- Actual complete terminal decoders remove the signed matching labels
and recover exactly the canonical target on every successful branch. -/
theorem matching_decode {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
    (m : Matching A B I) (s : Signs I) :
    localAction (TerminalCorrection.kraus (signedBasis m.1 s) (Sum.inl ()))
      (TerminalCorrection.kraus (basis m.2) (Sum.inl ())) (matchingVector m s) = bell I := by
  exact TerminalCorrection.decode_pair (signedBasis_ortho m.1 s) (basis_ortho m.2) (uniform I)

private theorem success_decode {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
    (m : Matching A B I) (w : ℝ) (s : Signs I) :
    localAction (TerminalCorrection.kraus (signedBasis m.1 s) (Sum.inl ()))
      (TerminalCorrection.kraus (basis m.2) (Sum.inl ())) (successVector m w s) =
      fun e => (Real.sqrt (signWeight I w) : ℂ) * bell I e := by
  unfold successVector
  rw [action_scale, matching_decode]

private theorem scaled_bell_mass {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {w : ℝ} (hw : 0 ≤ w) :
    (∑ e, Complex.normSq ((Real.sqrt w : ℂ) * bell I e)) = w := by
  simp_rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hw]
  rw [← mul_sum, bell_mass, mul_one]

abbrev Outcomes (A B H I J : Type) := (((J × Signs I) ⊕ (A × B)) ⊕ (A × B)) ⊕ H

def leftFamily {A B H I J : Type} [Fintype I] [DecidableEq A] [DecidableEq I]
    [Nonempty I] (m : J → Matching A B I) :
    Outcomes A B H I J → (Unit ⊕ A) → Matrix I A ℂ
  | Sum.inl (Sum.inl (Sum.inl z)) => TerminalCorrection.kraus (signedBasis (m z.1).1 z.2)
  | _ => TerminalCorrection.reset A I

def rightFamily {A B H I J : Type} [Fintype I] [DecidableEq B] [DecidableEq I]
    [Nonempty I] (m : J → Matching A B I) :
    Outcomes A B H I J → (Unit ⊕ B) → Matrix I B ℂ
  | Sum.inl (Sum.inl (Sum.inl z)) => TerminalCorrection.kraus (basis (m z.1).2)
  | _ => TerminalCorrection.reset B I

private theorem leftFamily_complete {A B H I J : Type} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I] [Nonempty I] (m : J → Matching A B I)
    (o : Outcomes A B H I J) : CompleteMatrix (leftFamily m o) := by
  rcases o with ((z | a) | b) | h
  · exact TerminalCorrection.complete (signedBasis_ortho (m z.1).1 z.2)
  · exact TerminalCorrection.reset_complete A I
  · exact TerminalCorrection.reset_complete A I
  · exact TerminalCorrection.reset_complete A I

private theorem rightFamily_complete {A B H I J : Type} [Fintype B] [Fintype I]
    [DecidableEq B] [DecidableEq I] [Nonempty I] (m : J → Matching A B I)
    (o : Outcomes A B H I J) : CompleteMatrix (rightFamily m o) := by
  rcases o with ((z | a) | b) | h
  · exact TerminalCorrection.complete (basis_ortho (m z.1).2)
  · exact TerminalCorrection.reset_complete B I
  · exact TerminalCorrection.reset_complete B I
  · exact TerminalCorrection.reset_complete B I

def matchingProtocol {A B H I J : Type} [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq H]
    [DecidableEq I] [Nonempty I] (m : J → Matching A B I)
    (K : Outcomes A B H I J → H → ℂ) (hK : HelperMeasurement.Complete K) :
    Protocol A B H I (Outcomes A B H I J) (Unit ⊕ A) (Unit ⊕ B) where
  helper := K
  left := leftFamily m
  right := rightFamily m
  helper_complete := hK
  left_complete := leftFamily_complete m
  right_complete := rightFamily_complete m

def successFlag {A B H I J : Type} :
    Outcomes A B H I J → (Unit ⊕ A) → (Unit ⊕ B) → Bool
  | Sum.inl (Sum.inl (Sum.inl _)), Sum.inl _, Sum.inl _ => true
  | _, _, _ => false

private theorem flagged_sum {A B H I J : Type} [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [Fintype J] [DecidableEq I]
    (f : Outcomes A B H I J → (Unit ⊕ A) → (Unit ⊕ B) → ℝ) :
    (∑ o, ∑ s, ∑ t, if successFlag o s t then f o s t else 0) =
      ∑ j, ∑ s : Signs I, f (Sum.inl (Sum.inl (Sum.inl (j, s)))) (Sum.inl ()) (Sum.inl ()) := by
  simp [successFlag, Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem matching_output {A B H I J : Type} [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq H]
    [DecidableEq I] [Nonempty I] (m : J → Matching A B I) (w : J → ℝ)
    (K : Outcomes A B H I J → H → ℂ) (hK : HelperMeasurement.Complete K)
    (ψ : A × B → H → ℂ)
    (hbranch : ∀ j s e, branch K ψ (Sum.inl (Sum.inl (Sum.inl (j, s)))) e =
      successVector (m j) (w j) s e) (j : J) (s : Signs I) :
    output (matchingProtocol m K hK) ψ (Sum.inl (Sum.inl (Sum.inl (j, s))))
      (Sum.inl ()) (Sum.inl ()) =
      fun e => (Real.sqrt (signWeight I (w j)) : ℂ) * bell I e := by
  change localAction (TerminalCorrection.kraus (signedBasis (m j).1 s) (Sum.inl ()))
    (TerminalCorrection.kraus (basis (m j).2) (Sum.inl ()))
    (branch K ψ (Sum.inl (Sum.inl (Sum.inl (j, s))))) = _
  rw [funext (hbranch j s)]
  exact success_decode (m j) (w j) s

/-- A dominated subnormalized matching certificate gives an actual finite
helper-first protocol on the supplied purification, with exact Bell
success probability equal to its total matching weight. -/
theorem matching_achievable {A B H I J : Type} [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq H]
    [DecidableEq I] [Nonempty I] {p : A × B → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hone : (∑ e, p e) = 1) {ψ : A × B → H → ℂ} (hψ : Purifies p ψ)
    (m : J → Matching A B I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hload : ∀ e, load m w e ≤ p e) : BellAchievable (I := I) ψ (∑ j, w j) := by
  classical
  obtain ⟨K, hK, hgood, _, _⟩ :=
    PurificationTransport.realize_ensemble hp hψ (ensemble_diagonal p m w hw hload)
  have hbranch (j : J) (s : Signs I) (e : A × B) :
      branch K ψ (Sum.inl (Sum.inl (Sum.inl (j, s)))) e = successVector (m j) (w j) s e :=
    hgood (Sum.inl (j, s)) e
  let P := matchingProtocol m K hK
  refine ⟨Outcomes A B H I J, Unit ⊕ A, Unit ⊕ B, inferInstance, inferInstance,
    inferInstance, P, successFlag, bell_mass I, ?_, ?_, ?_⟩
  · exact (protocol_total_mass P ψ).trans (PurificationTransport.purification_mass hψ hone)
  · unfold successProbability
    rw [flagged_sum]
    calc
      (∑ j, ∑ s : Signs I,
        ∑ e, Complex.normSq (output P ψ (Sum.inl (Sum.inl (Sum.inl (j, s))))
          (Sum.inl ()) (Sum.inl ()) e)) = ∑ j, ∑ _s : Signs I, signWeight I (w j) := by
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro s _
        rw [matching_output m w K hK ψ hbranch j s]
        exact scaled_bell_mass (div_nonneg (hw j) (Nat.cast_nonneg _))
      _ = ∑ j, w j := by simp only [signWeight, signs_sum]
  · intro o l r hf
    rcases o with ((z | a) | b) | h
    · rcases z with ⟨j, s⟩
      rcases l with ⟨⟩ | a
      · rcases r with ⟨⟩ | b
        · exact ⟨(Real.sqrt (signWeight I (w j)) : ℂ),
            matching_output m w K hK ψ hbranch j s⟩
        · simp [successFlag] at hf
      · simp [successFlag] at hf
    · simp [successFlag] at hf
    · simp [successFlag] at hf
    · simp [successFlag] at hf

/-- The zero-flow endpoint uses an empty success family. It does not
assume that the requested target rank fits either terminal dimension. -/
theorem zero_achievable {A B H I : Type} [Fintype A] [Fintype B] [Fintype H]
    [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq H]
    [DecidableEq I] [Nonempty I] {p : A × B → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hone : (∑ e, p e) = 1) {ψ : A × B → H → ℂ} (hψ : Purifies p ψ) :
    BellAchievable (I := I) ψ 0 := by
  let m : Empty → Matching A B I := fun j => nomatch j
  let w : Empty → ℝ := fun j => nomatch j
  have h := matching_achievable hp hone hψ m w (fun j => nomatch j)
    (fun e => by simpa [load] using hp e)
  simpa using h

private theorem numeric_cell {A B : Type} [DecidableEq A] [DecidableEq B]
    {k : ℕ} (m : MatchingFlow.Matching A B k) (e : A × B) :
    cell (I := Fin k) m e = MatchingFlow.incidence m e / (k : ℝ) := by
  rw [cell_incidence]
  simp only [Fintype.card_fin]
  congr 1
  unfold MatchingFlow.incidence
  apply sum_congr rfl
  intro i _
  by_cases h : (m.1 i, m.2 i) = e <;> simp [edge, h]

/-- Every feasible finite numeric matching flow is implemented by an
actual complete helper-first protocol on the given purification. The
matching mixture is derived by `MatchingFlow.flow_decompose`, not supplied
as a hypothesis. This is achievability, without an adaptive converse. -/
theorem flow_achievable {A B H : Type} [Fintype A] [Fintype B] [Fintype H]
    [DecidableEq A] [DecidableEq B] [DecidableEq H]
    {p : A × B → ℝ} (hp : ∀ e, 0 ≤ p e) (hone : (∑ e, p e) = 1)
    {ψ : A × B → H → ℂ} (hψ : Purifies p ψ) (x : A × B → ℝ) (z : ℝ)
    (k : ℕ) (hk : 0 < k) (hx : ∀ e, 0 ≤ x e) (hxp : ∀ e, x e ≤ p e)
    (htotal : (∑ e, x e) = z)
    (hrow : ∀ a, (∑ b : B, x (a, b)) ≤ z / k)
    (hcol : ∀ b, (∑ a : A, x (a, b)) ≤ z / k) :
    BellAchievable (I := Fin k) ψ z := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hz : 0 ≤ z := by
    rw [← htotal]
    exact sum_nonneg (fun e _ => hx e)
  rcases eq_or_lt_of_le hz with hz0 | hzpos
  · rw [← hz0]
    exact zero_achievable hp hone hψ
  · obtain ⟨n, m, w, hw, hsum, hinc⟩ :=
      MatchingFlow.flow_decompose x z k hzpos hk hx htotal hrow hcol
    have hload (e : A × B) : load (I := Fin k) m w e = x e := by
      unfold load
      simp_rw [numeric_cell, ← mul_div_assoc]
      rw [← sum_div]
      exact (hinc e).symm
    have h := matching_achievable hp hone hψ m w hw
      (fun e => (hload e).trans_le (hxp e))
    simpa only [hsum] using h

end
end Extensions.FlowAchievability
