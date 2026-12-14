import Extensions.ObservationCodedStates
import Extensions.ObservationCodedWitness
import Extensions.ObservationHelperCover
import Extensions.RepetitionPolar
import Extensions.Third

/-!
# A concrete positive cover of the coded state's BD partial transpose

The partial transpose is taken on the actual B and D laboratories.  The
terminal block matrix and signed swap below are explicit matrices on the
same four-party basis as `codedCore`.
-/

open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

namespace Extensions.ObservationCodedCover

open ObservationCodedOperators ObservationCodedStates ObservationCodedDensity
open ObservationCodedWitness
open ObservationHelperCover

section Blocks

variable {G P Q : Type} [Fintype G] [Fintype P] [Fintype Q]

/-- Positivity of an actual matrix controlled by a classical block index. -/
theorem controlledMatrix_posSemidef (F : P → Matrix Q Q ℂ)
    (hF : ∀ p, (F p).PosSemidef) : (controlledMatrix F).PosSemidef := by
  let S := controlledMatrix (fun p => CFC.sqrt (F p))
  have he : S * Sᴴ = controlledMatrix F := by
    dsimp only [S]
    rw [controlledMatrix_conjTranspose, controlledMatrix_mul]
    congr 1
    funext p
    rw [(CFC.sqrt_nonneg (F p)).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (hF p).nonneg]
  exact he ▸ Matrix.posSemidef_self_mul_conjTranspose S

theorem controlledMatrix_trace (F : P → Matrix Q Q ℂ) :
    Matrix.trace (controlledMatrix F) = ∑ p, Matrix.trace (F p) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    controlledMatrix, ite_true]

/-- The terminal labels are exchanged, and the original pair selects the
helper block.  This is a literal matrix, not an asserted channel action. -/
def switchedMatrix (F : G × G → Matrix Q Q ℂ) :
    Matrix ((G × G) × Q) ((G × G) × Q) ℂ :=
  fun x y => if y.1 = x.1.swap then F x.1 x.2 y.2 else 0

omit [Fintype G] [Fintype Q] in
theorem switchedMatrix_conjTranspose (F : G × G → Matrix Q Q ℂ) :
    (switchedMatrix F)ᴴ = switchedMatrix (fun p => (F p.swap)ᴴ) := by
  ext ⟨p,q⟩ ⟨r,s⟩
  by_cases h : r = p.swap
  · subst r
    simp [switchedMatrix, Matrix.conjTranspose_apply]
  · have hh : p ≠ r.swap := by
      intro he
      apply h
      simpa only [Prod.swap_swap] using congrArg Prod.swap he.symm
    simp [switchedMatrix, Matrix.conjTranspose_apply, h, hh]

theorem switchedMatrix_mul (F K : G × G → Matrix Q Q ℂ) :
    switchedMatrix F * switchedMatrix K =
      controlledMatrix (fun p => F p * K p.swap) := by
  ext ⟨⟨a,b⟩,q⟩ ⟨⟨c,d⟩,s⟩
  simp [switchedMatrix, controlledMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and, ite_mul, mul_ite,
    Finset.sum_ite_irrel, and_comm, eq_comm]
  split_ifs <;> simp_all

theorem switchedMatrix_mul_controlled (F K : G × G → Matrix Q Q ℂ) :
    switchedMatrix F * controlledMatrix K =
      switchedMatrix (fun p => F p * K p.swap) := by
  ext ⟨p,q⟩ ⟨r,s⟩
  by_cases h : r = p.swap
  · subst r
    simp [switchedMatrix, controlledMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_irrel]
  · simp [switchedMatrix, controlledMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_irrel, h]

theorem controlledMatrix_mul_switched (F K : G × G → Matrix Q Q ℂ) :
    controlledMatrix F * switchedMatrix K =
      switchedMatrix (fun p => F p * K p) := by
  ext ⟨⟨a,b⟩,q⟩ ⟨⟨c,d⟩,s⟩
  simp [switchedMatrix, controlledMatrix, Matrix.mul_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and, ite_mul, mul_ite,
    Finset.sum_ite_irrel, and_comm, eq_comm]
  split_ifs <;> simp_all

end Blocks

variable {I J : Type} [Fintype I] [Fintype J]

/-- Partial transpose on B and D in the original `((A,B),(C,D))` basis. -/
def partialTransposeBD (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  fun x y => W ((x.1.1,y.1.2),(x.2.1,y.2.2))
    ((y.1.1,x.1.2),(y.2.1,x.2.2))

/-- Regroup the actual laboratories as BD versus AC. -/
def coreCutEquiv : CoreIndex I J ≃
    ((Bits I × Helper J) × (Bits I × Helper J)) where
  toFun x := ((x.1.2,x.2.2),(x.1.1,x.2.1))
  invFun x := ((x.2.1,x.1.1),(x.2.2,x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same matrix in the BD|AC order used by the generic PPT bound. -/
def coreCut (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix ((Bits I × Helper J) × (Bits I × Helper J))
      ((Bits I × Helper J) × (Bits I × Helper J)) ℂ :=
  W.submatrix coreCutEquiv.symm coreCutEquiv.symm

omit [Fintype I] [Fintype J] in
theorem coreCut_partialTransposeBD (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    coreCut (partialTransposeBD W) = Third.pt (coreCut W) := rfl

omit [Fintype I] [Fintype J] in
theorem coreCut_posSemidef (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ)
    (hW : W.PosSemidef) : (coreCut W).PosSemidef :=
  hW.submatrix coreCutEquiv.symm

theorem coreCut_trace (W : Matrix (CoreIndex I J) (CoreIndex I J) ℂ) :
    Matrix.trace (coreCut W) = Matrix.trace W := by
  exact Equiv.sum_comp coreCutEquiv.symm (fun x => W x x)

/-- The actual matrix after BD partial transpose exchanges the terminal
labels and partially transposes the selected helper block. -/
theorem partialTransposeBD_codedCore (H : Matrix I J Bit) (t : Bool) :
    partialTransposeBD (codedCore H t) =
      coreWeight (Bits I) (Helper J×Helper J) •
        switchedMatrix (fun p : Bits I×Bits I =>
          partialTransposeD (codedMatrix H t (p.1+p.2))) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨a',b'⟩,⟨c',d'⟩⟩
  by_cases ha : a = b' <;> by_cases hb : a' = b
  · subst b'
    subst a'
    simp [partialTransposeBD, codedCore_apply, Matrix.smul_apply,
      Complex.real_smul, coreWeight_complex, switchedMatrix, partialTransposeD]
  · simp [partialTransposeBD, codedCore_apply, Matrix.smul_apply,
      switchedMatrix, ha, hb]
  · simp [partialTransposeBD, codedCore_apply, Matrix.smul_apply,
      switchedMatrix, ha, hb, Ne.symm ha]
  · simp [partialTransposeBD, codedCore_apply, Matrix.smul_apply,
      switchedMatrix, ha, hb, Ne.symm ha]

/-- A Hermitian unitary exchanging A and B while applying the actual
type-zero helper sign operator selected by their binary difference. -/
def phaseSwap (H : Matrix I J Bit) : Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  switchedMatrix (fun p : Bits I×Bits I => codedMatrix H false (p.1+p.2))

theorem phaseSwap_conjTranspose (H : Matrix I J Bit) :
    (phaseSwap H)ᴴ = phaseSwap H := by
  rw [phaseSwap, switchedMatrix_conjTranspose]
  congr 1
  funext p
  simp only [Prod.fst_swap, Prod.snd_swap, codedMatrix_conjTranspose]
  rw [add_comm]

theorem phaseSwap_mul_self (H : Matrix I J Bit) : phaseSwap H * phaseSwap H = 1 := by
  rw [phaseSwap, switchedMatrix_mul]
  have he (p : Bits I×Bits I) :
      codedMatrix H false (p.1+p.2) * codedMatrix H false (p.swap.1+p.swap.2) = 1 := by
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm p.2 p.1, ← codedMatrix_add, bits_add_self, codedMatrix_zero]
  simp_rw [he]
  ext ⟨p,q⟩ ⟨r,s⟩
  simp [controlledMatrix, Matrix.one_apply, ← ite_and]

/-- Positive terminal blocks selected by the actual binary difference. -/
def coverBlocks (H : Matrix I J Bit) : Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  controlledMatrix (fun p : Bits I×Bits I => helperCover H (p.1+p.2))

theorem coverBlocks_posSemidef (H : Matrix I J Bit) : (coverBlocks H).PosSemidef :=
  controlledMatrix_posSemidef _ (fun p => helperCover_posSemidef H (p.1+p.2))

theorem phaseSwap_commute_coverBlocks (H : Matrix I J Bit) :
    Commute (phaseSwap H) (coverBlocks H) := by
  change phaseSwap H * coverBlocks H = coverBlocks H * phaseSwap H
  rw [phaseSwap, coverBlocks, switchedMatrix_mul_controlled,
    controlledMatrix_mul_switched]
  congr 1
  funext p
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm p.2 p.1]
  exact (codedMatrix_zero_commute_helperCover H (p.1+p.2)).eq

theorem partialTransposeBD_codedCore_one_factor (H : Matrix I J Bit) :
    partialTransposeBD (codedCore H true) =
      coreWeight (Bits I) (Helper J×Helper J) • (phaseSwap H * coverBlocks H) := by
  rw [partialTransposeBD_codedCore, phaseSwap, coverBlocks, switchedMatrix_mul_controlled]
  congr 2
  funext p
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm p.2 p.1, partialTranspose_codedMatrix_one]

/-- The normalized, explicit positive cover of the type-one partial transpose. -/
def coreCover (H : Matrix I J Bit) : Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  coreWeight (Bits I) (Helper J×Helper J) • coverBlocks H

theorem coreCover_posSemidef (H : Matrix I J Bit) : (coreCover H).PosSemidef :=
  (coverBlocks_posSemidef H).smul coreWeight_nonneg

theorem partialTransposeBD_codedCore_one (H : Matrix I J Bit) :
    partialTransposeBD (codedCore H true) = phaseSwap H * coreCover H := by
  rw [coreCover, Matrix.mul_smul, partialTransposeBD_codedCore_one_factor]

theorem phaseSwap_commute_coreCover (H : Matrix I J Bit) :
    Commute (phaseSwap H) (coreCover H) := by
  change phaseSwap H * coreCover H = coreCover H * phaseSwap H
  rw [coreCover, Matrix.mul_smul, Matrix.smul_mul,
    (phaseSwap_commute_coverBlocks H).eq]

private theorem involution_cover_add {N : Type} [Fintype N] [DecidableEq N]
    (U M : Matrix N N ℂ) (hM : M.PosSemidef) (hU : Uᴴ = U)
    (hUU : U * U = 1) (hUM : U * M = M * U) : (M + U * M).PosSemidef := by
  have hUMU : U * M * U = M := by
    rw [hUM, Matrix.mul_assoc, hUU, Matrix.mul_one]
  have he : (1 + U) * M * (1 + U)ᴴ = (2 : ℝ) • (M + U * M) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hU]
    calc
      _ = M + U * M + M * U + U * M * U := by noncomm_ring
      _ = _ := by rw [hUMU, ← hUM]; module
  have hp := (hM.mul_mul_conjTranspose_same (1 + U)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [he, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hp
  exact hp

private theorem involution_cover_sub {N : Type} [Fintype N] [DecidableEq N]
    (U M : Matrix N N ℂ) (hM : M.PosSemidef) (hU : Uᴴ = U)
    (hUU : U * U = 1) (hUM : U * M = M * U) : (M - U * M).PosSemidef := by
  have hnU : (-U)ᴴ = -U := by rw [Matrix.conjTranspose_neg, hU]
  have hnUU : (-U) * (-U) = 1 := by rw [neg_mul_neg, hUU]
  have hnUM : (-U) * M = M * (-U) := by rw [neg_mul, Matrix.mul_neg, hUM]
  simpa only [neg_mul, sub_eq_add_neg] using
    involution_cover_add (-U) M hM hnU hnUU hnUM

/-- Both signs of the actual partial transpose are dominated by the cover.
The proof is the explicit `(I±V) M (I±V)† / 2` positive factorization. -/
theorem coreCover_add_posSemidef (H : Matrix I J Bit) :
    (coreCover H + partialTransposeBD (codedCore H true)).PosSemidef := by
  rw [partialTransposeBD_codedCore_one]
  exact involution_cover_add (phaseSwap H) (coreCover H) (coreCover_posSemidef H)
    (phaseSwap_conjTranspose H) (phaseSwap_mul_self H) (phaseSwap_commute_coreCover H).eq

theorem coreCover_sub_posSemidef (H : Matrix I J Bit) :
    (coreCover H - partialTransposeBD (codedCore H true)).PosSemidef := by
  rw [partialTransposeBD_codedCore_one]
  exact involution_cover_sub (phaseSwap H) (coreCover H) (coreCover_posSemidef H)
    (phaseSwap_conjTranspose H) (phaseSwap_mul_self H) (phaseSwap_commute_coreCover H).eq

/-- Exact real trace of the positive cover.  The normalization cancels the
terminal anchor multiplicity and the actual helper dimension. -/
theorem coreCover_trace_re (H : Matrix I J Bit) :
    (Matrix.trace (coreCover H)).re =
      ∑ u : Bits I, ∏ j, if codeWord H u j = 0 then (1 : ℝ) else 1 / 2 := by
  let f : Bits I → ℝ := fun u =>
    ∏ j, if codeWord H u j = 0 then (1 : ℝ) else 1 / 2
  have htrans (a : Bits I) : (∑ b : Bits I, f (a+b)) = ∑ u : Bits I, f u :=
    Equiv.sum_comp (Equiv.addLeft a) f
  have ht : (Matrix.trace (coverBlocks H)).re =
      (Fintype.card (Bits I) : ℝ) * (16 : ℝ)^Fintype.card J * ∑ u : Bits I, f u := by
    simp only [coverBlocks, controlledMatrix_trace, Complex.re_sum,
      helperCover_trace_re, Fintype.sum_prod_type]
    change (∑ a : Bits I, ∑ b : Bits I, (16 : ℝ)^Fintype.card J * f (a+b)) = _
    simp only [← Finset.mul_sum]
    simp_rw [htrans]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  have hcard : (Fintype.card (Helper J×Helper J) : ℝ) = (16 : ℝ)^Fintype.card J := by
    simp only [ObservationCodedPreparation.card_helper_pair, Nat.cast_pow, Nat.cast_ofNat]
  have hd : (Fintype.card (Bits I) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hL : (Fintype.card (Helper J×Helper J) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [coreCover, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [ht, ← hcard, coreWeight, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd hL), one_mul]

private theorem partialTranspose_localOperator_false :
    partialTransposeD (localOperator false) = localOperator false := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp [partialTransposeD, localOperator, localSwap, Prod.mk.injEq]
  aesop

theorem partialTranspose_codedMatrix_zero (H : Matrix I J Bit) (u : Bits I) :
    partialTransposeD (codedMatrix H false u) = codedMatrix H false u := by
  change partialTransposeD (helperProduct (fun j => localPower false (codeWord H u j))) =
    helperProduct (fun j => localPower false (codeWord H u j))
  rw [partialTransposeD_helperProduct]
  congr 1
  funext j
  by_cases hz : codeWord H u j = 0
  · simp only [localPower, if_pos hz, partialTransposeD_one]
  · simp only [localPower, if_neg hz, partialTranspose_localOperator_false]

/-- The type-zero cover is the normalized identity on the complete four-party
space.  Its trace is the terminal dimension, not one. -/
def coreCoverZero : Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  coreWeight (Bits I) (Helper J×Helper J) • 1

theorem coreCoverZero_posSemidef : (coreCoverZero (I := I) (J := J)).PosSemidef :=
  (Matrix.PosSemidef.one).smul coreWeight_nonneg

theorem partialTransposeBD_codedCore_zero (H : Matrix I J Bit) :
    partialTransposeBD (codedCore H false) = phaseSwap H * coreCoverZero := by
  rw [partialTransposeBD_codedCore, coreCoverZero, Matrix.mul_smul, Matrix.mul_one]
  simp only [partialTranspose_codedMatrix_zero]
  rfl

theorem phaseSwap_commute_coreCoverZero (H : Matrix I J Bit) :
    Commute (phaseSwap H) coreCoverZero := by
  change phaseSwap H * coreCoverZero = coreCoverZero * phaseSwap H
  simp only [coreCoverZero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem coreCoverZero_add_posSemidef (H : Matrix I J Bit) :
    (coreCoverZero + partialTransposeBD (codedCore H false)).PosSemidef := by
  rw [partialTransposeBD_codedCore_zero]
  exact involution_cover_add (phaseSwap H) coreCoverZero coreCoverZero_posSemidef
    (phaseSwap_conjTranspose H) (phaseSwap_mul_self H) (phaseSwap_commute_coreCoverZero H).eq

theorem coreCoverZero_sub_posSemidef (H : Matrix I J Bit) :
    (coreCoverZero - partialTransposeBD (codedCore H false)).PosSemidef := by
  rw [partialTransposeBD_codedCore_zero]
  exact involution_cover_sub (phaseSwap H) coreCoverZero coreCoverZero_posSemidef
    (phaseSwap_conjTranspose H) (phaseSwap_mul_self H) (phaseSwap_commute_coreCoverZero H).eq

theorem coreCoverZero_trace :
    Matrix.trace (coreCoverZero (I := I) (J := J)) = (Fintype.card (Bits I) : ℂ) := by
  have hc : Fintype.card (CoreIndex I J) =
      Fintype.card (Bits I)^2 * Fintype.card (Helper J×Helper J) := by
    rw [Fintype.card_prod, Fintype.card_prod, pow_two]
  have hd : (Fintype.card (Bits I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hL : (Fintype.card (Helper J×Helper J) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [coreCoverZero, Matrix.trace_smul, Matrix.trace_one]
  simp only [Complex.real_smul, coreWeight_complex, hc, Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem coreCoverZero_trace_re :
    (Matrix.trace (coreCoverZero (I := I) (J := J))).re = (Fintype.card (Bits I) : ℝ) := by
  rw [coreCoverZero_trace]
  rfl

/-- Uniform interface for the two actual source types. -/
def typedCover (H : Matrix I J Bit) (t : Bool) :
    Matrix (CoreIndex I J) (CoreIndex I J) ℂ :=
  if t then coreCover H else coreCoverZero

theorem typedCover_posSemidef (H : Matrix I J Bit) (t : Bool) :
    (typedCover H t).PosSemidef := by
  cases t
  · exact coreCoverZero_posSemidef
  · exact coreCover_posSemidef H

theorem typedCover_add_posSemidef (H : Matrix I J Bit) (t : Bool) :
    (typedCover H t + partialTransposeBD (codedCore H t)).PosSemidef := by
  cases t
  · exact coreCoverZero_add_posSemidef H
  · exact coreCover_add_posSemidef H

theorem typedCover_sub_posSemidef (H : Matrix I J Bit) (t : Bool) :
    (typedCover H t - partialTransposeBD (codedCore H t)).PosSemidef := by
  cases t
  · exact coreCoverZero_sub_posSemidef H
  · exact coreCover_sub_posSemidef H

theorem typedCover_trace_re (H : Matrix I J Bit) (t : Bool) :
    (Matrix.trace (typedCover H t)).re = if t then
      ∑ u : Bits I, ∏ j, if codeWord H u j = 0 then (1 : ℝ) else 1 / 2
      else (Fintype.card (Bits I) : ℝ) := by
  cases t
  · exact coreCoverZero_trace_re
  · exact coreCover_trace_re H

end Extensions.ObservationCodedCover
