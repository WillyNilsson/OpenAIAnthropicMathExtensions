import Extensions.RepetitionPOVMProducts
import Extensions.RepetitionPOVMPair
import Extensions.RepetitionPOVMFaithful

/-!
# Physical realization of the pair-and-singleton comparison laws

The pair Gram law, independent blocks, uniform coordinate permutations, and
the additional iid component are all realized inside the same actual output
set. The formula is exactly the count-law construction on `(P × Bool) ⊕ S`.
No normalization is assumed for an alphabet-restricted effect family.
-/

noncomputable section

namespace Extensions.RepetitionPOVMCompare

open Matrix Finset RepetitionPolar RepetitionGram RepetitionOperational
open RepetitionPOVM RepetitionPOVMClosure RepetitionPOVMProducts RepetitionPOVMPair
open RepetitionPairFamily RepetitionCountLaw
open scoped Classical MatrixOrder ComplexOrder

variable {L A : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- A pair Gram array in the count-law's Boolean position convention is
physically attained by the two-copy input already constructed. -/
theorem family_bool_mem_outputSet
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hreal : ∀ a, (M a)ᵀ = M a) {Q : Matrix A A ℝ} (hQ : Q ∈ family M) :
    (fun y : Bool → A => Q (y false) (y true)) ∈ outputSet M := by
  have h := outputSet_equiv finTwoEquiv.symm M (family_mem_outputSet M hreal hQ)
  convert h using 1
  ext y
  rfl

/-- Any physically attainable one-column law can be independently repeated
over an arbitrary finite set of sites. -/
theorem iid_mem_outputSet {I : Type} [Fintype I] [DecidableEq I]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (u : A → ℝ) (hu : (fun y : PUnit → A => u (y PUnit.unit)) ∈ outputSet M) :
    iid (I := I) u ∈ outputSet M := by
  have he : (inferInstance : DecidableEq I) = Classical.decEq I := Subsingleton.elim _ _
  cases he
  have h := outputSet_iProd (J := I) M hM
    (fun _ : I => fun y : PUnit → A => u (y PUnit.unit)) (fun _ => hu)
  have hr := outputSet_equiv (Equiv.prodPUnit I).symm M h
  convert hr using 1
  ext y
  rfl

/-- The literal paired-block and singleton law is an attainable physical
record distribution, retaining arbitrary local entanglement within a pair. -/
theorem pairSingleton_mem_outputSet {P S : Type} [Fintype P] [Fintype S]
    [DecidableEq P] [DecidableEq S]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) {Q : Matrix A A ℝ} (hQ : Q ∈ family M)
    (u : A → ℝ) (hu : (fun y : PUnit → A => u (y PUnit.unit)) ∈ outputSet M) :
    pairSingleton (P := P) (S := S) (fun a => Q a.1 a.2) u ∈ outputSet M := by
  have heP : (inferInstance : DecidableEq P) = Classical.decEq P := Subsingleton.elim _ _
  have heS : (inferInstance : DecidableEq S) = Classical.decEq S := Subsingleton.elim _ _
  cases heP
  cases heS
  have hp := outputSet_iProd (J := P) M hM
    (fun _ : P => fun y : Bool → A => Q (y false) (y true))
    (fun _ => family_bool_mem_outputSet M hreal hQ)
  have hs := iid_mem_outputSet (I := S) M hM u hu
  have h := outputSet_product M hM hp hs
  exact h

/-- The exact comparison law used by the count theorem is physically
attainable by independent preparation and finite shared classical randomness. -/
theorem comparison_mem_outputSet {P S : Type} [Fintype P] [Fintype S]
    [DecidableEq P] [DecidableEq S]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) {Q : Matrix A A ℝ} (hQ : Q ∈ family M)
    (u : A → ℝ) (hu : (fun y : PUnit → A => u (y PUnit.unit)) ∈ outputSet M) :
    comparison (P := P) (S := S) (fun a => Q a.1 a.2) u ∈ outputSet M := by
  have heP : (inferInstance : DecidableEq P) = Classical.decEq P := Subsingleton.elim _ _
  have heS : (inferInstance : DecidableEq S) = Classical.decEq S := Subsingleton.elim _ _
  cases heP
  cases heS
  exact midpoint_mem_outputSet M
    (symLaw_mem_outputSet M (pairSingleton_mem_outputSet M hM hreal hQ u hu))
    (iid_mem_outputSet M hM u hu)

/-- The comparison has an actual faithful singleton reference supplied by
the measured effects themselves. -/
theorem faithful_comparison_mem_outputSet {P S : Type} [Fintype P] [Fintype S]
    [DecidableEq P] [DecidableEq S] [∀ l, Nonempty (H l)]
    (M : A → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ a, 0 ≤ M a)
    (hreal : ∀ a, (M a)ᵀ = M a) {Q : Matrix A A ℝ} (hQ : Q ∈ family M) :
    comparison (P := P) (S := S) (fun a => Q a.1 a.2)
      (RepetitionPOVMFaithful.faithfulLaw M) ∈ outputSet M :=
  comparison_mem_outputSet M hM hreal hQ _
    (RepetitionPOVMFaithful.faithfulLaw_mem_outputSet M)

end Extensions.RepetitionPOVMCompare
