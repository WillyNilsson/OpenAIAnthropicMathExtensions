import Extensions.ObservationTensorHaar
import Extensions.RepetitionSymmetric
import Extensions.RepetitionConvex

/-!
# Symmetric pure-tensor Haar moments

This module uses the actual probability Haar measure on finite matrix
unitaries.  The pure input is the rank-one projector on a constant basis
tensor.  All copy counts are treated literally, including zero copies.
-/

noncomputable section

namespace Extensions.RepetitionHaarMoment

open Finset Matrix MeasureTheory
open ObservationTensorInvariant ObservationTensorBlocks ObservationTensorHaar
open ObservationUnitaryHaar
open RepetitionSymmetric
open scoped Classical Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {I H : Type} [Fintype I] [Fintype H]

local instance matrixContinuousENorm {M N : Type} [Fintype M] [Fintype N] :
    ContinuousENorm (Matrix M N ℂ) := SeminormedAddGroup.toContinuousENorm

/-- The literal rank-one projector on the constant basis tensor. -/
def basisPower (h : H) : Matrix (I → H) (I → H) ℂ :=
  Matrix.single (fun _ => h) (fun _ => h) 1

theorem trace_basisPower (h : H) : (basisPower (I := I) h).trace = 1 := by
  simp [basisPower]

theorem basisPower_mul_copyPerm (h : H) (π : Equiv.Perm I) :
    basisPower h * copyPerm π = basisPower (I := I) h := by
  ext x y
  rw [mul_copyPerm]
  have he : ((fun _ : I => h) = fun i => y (π i)) ↔ (fun _ : I => h) = y := by
    constructor
    · intro hy
      funext i
      simpa using congrFun hy (π.symm i)
    · intro hy
      rw [← hy]
  simp only [basisPower, Matrix.single_apply, he]

theorem copyPerm_mul_basisPower (h : H) (π : Equiv.Perm I) :
    copyPerm π * basisPower h = basisPower (I := I) h := by
  ext x y
  rw [copyPerm_mul]
  have he : ((fun _ : I => h) = fun i => x (π.symm i)) ↔ (fun _ : I => h) = x := by
    constructor
    · intro hx
      funext i
      simpa using congrFun hx (π i)
    · intro hx
      rw [← hx]
  simp only [basisPower, Matrix.single_apply, he]

/-- Collective averaging preserves right copy-permutation symmetry. -/
theorem average_mul_copyPerm (X : Matrix (I → H) (I → H) ℂ)
    (π : Equiv.Perm I) (hX : X * copyPerm π = X) :
    average X * copyPerm π = average X := by
  let L := (sandwichLinear (1 : Matrix (I → H) (I → H) ℂ)
    (copyPerm (H := H) π)).toContinuousLinearMap
  calc
    average X * copyPerm π =
        L (∫ U : Matrix.unitaryGroup H ℂ, conjugate U X ∂unitaryHaar H) := by
      simp [L, sandwichLinear, ObservationTensorHaar.average]
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (conjugate U X) ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_conjugate X)).symm
    _ = average X := by
      apply integral_congr_ae
      filter_upwards [] with U
      change 1 * conjugate U X * copyPerm π = conjugate U X
      rw [one_mul]
      have hc : (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ * copyPerm π =
          copyPerm π * (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ := by
        rw [tensorPower_conjTranspose]
        exact (copyPerm_commute_tensorPower π (U : Matrix H H ℂ)ᴴ).symm.eq
      simp only [conjugate, Matrix.mul_assoc]
      rw [hc, ← Matrix.mul_assoc X, hX]

/-- Collective averaging preserves left copy-permutation symmetry. -/
theorem copyPerm_mul_average (X : Matrix (I → H) (I → H) ℂ)
    (π : Equiv.Perm I) (hX : copyPerm π * X = X) :
    copyPerm π * average X = average X := by
  let L := (sandwichLinear (copyPerm (H := H) π)
    (1 : Matrix (I → H) (I → H) ℂ)).toContinuousLinearMap
  calc
    copyPerm π * average X =
        L (∫ U : Matrix.unitaryGroup H ℂ, conjugate U X ∂unitaryHaar H) := by
      simp [L, sandwichLinear, ObservationTensorHaar.average]
    _ = ∫ U : Matrix.unitaryGroup H ℂ, L (conjugate U X) ∂unitaryHaar H :=
      (L.integral_comp_comm (integrable_conjugate X)).symm
    _ = average X := by
      apply integral_congr_ae
      filter_upwards [] with U
      change copyPerm π * conjugate U X * 1 = conjugate U X
      rw [mul_one]
      have hc := (copyPerm_commute_tensorPower π (U : Matrix H H ℂ)).eq
      simp only [conjugate]
      calc
        copyPerm π * (tensorPower (U : Matrix H H ℂ) * X *
            (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ) =
            ((copyPerm π * tensorPower (U : Matrix H H ℂ)) * X) *
              (tensorPower (I := I) (U : Matrix H H ℂ))ᴴ := by simp [Matrix.mul_assoc]
        _ = _ := by
          rw [hc, Matrix.mul_assoc (tensorPower (I := I) (U : Matrix H H ℂ))
            (copyPerm π) X, hX]

/-- The full average commutes with every collective matrix, without the
stable-dimension restriction of the permutation-span theorem. -/
theorem average_commute_all (X : Matrix (I → H) (I → H) ℂ)
    (A : Matrix H H ℂ) : Commute (average X) (tensorPower A) :=
  commute_all_of_commute_unitary (average X) (average_commute X) A

/-- Occupation-incompatible entries of an actual Haar average vanish. -/
theorem average_entry_eq_zero_of_occupation_ne
    (X : Matrix (I → H) (I → H) ℂ) (x y : I → H)
    (hxy : ¬ ∀ a, occupation x a = occupation y a) : average X x y = 0 := by
  by_contra hne
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Fintype.card I + 1))
  have hζ : IsPrimitiveRoot ζ (Fintype.card I + 1) := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp (Fintype.card I + 1) (by omega)
  exact hxy (occupation_eq_of_commute_phases (average X) ζ hζ
    (fun a => average_commute_all X (phaseMatrix a ζ)) hne)

/-- Commutation with the all-ones tensor gives one common row sum. -/
theorem average_row_sum (X : Matrix (I → H) (I → H) ℂ)
    (x y : I → H) : (∑ z, average X x z) = ∑ z, average X z y := by
  have h := congrArg (fun M : Matrix (I → H) (I → H) ℂ => M x y)
    (average_commute_all X (fun _ _ => 1)).eq
  simpa only [Matrix.mul_apply, tensorPower, Finset.prod_const_one, mul_one, one_mul] using h

/-- Normalized Haar averaging preserves the literal complex trace. -/
theorem trace_average (X : Matrix (I → H) (I → H) ℂ) :
    (average X).trace = X.trace := by
  have h := trace_copyPerm_average (I := I) (H := H) (Equiv.refl I) X
  have hP : copyPerm (H := H) (Equiv.refl I) = 1 := by
    ext x y
    simp only [copyPerm, Equiv.refl_apply, Matrix.one_apply]
    rfl
  simpa only [hP, Matrix.one_mul] using h

/-- The literal one-site pure state supplied by a column of an actual unitary. -/
def columnState (U : Matrix.unitaryGroup H ℂ) (h : H) : Matrix H H ℂ :=
  Matrix.vecMulVec (fun a => U a h) (star fun a => U a h)

theorem columnState_posSemidef (U : Matrix.unitaryGroup H ℂ) (h : H) :
    (columnState U h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem trace_columnState (U : Matrix.unitaryGroup H ℂ) (h : H) :
    (columnState U h).trace = 1 := by
  have he := congrArg (fun M : Matrix H H ℂ => M h h) U.property.1
  simpa only [columnState, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_comm] using he

theorem column_normalized (U : Matrix.unitaryGroup H ℂ) (h : H) :
    star (fun a => U a h) ⬝ᵥ (fun a => U a h) = 1 := by
  have he := congrArg (fun M : Matrix H H ℂ => M h h) U.property.1
  simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply_eq] using he

/-- The collective conjugate is exactly a power of its actual one-site pure state. -/
theorem conjugate_basisPower (U : Matrix.unitaryGroup H ℂ) (h : H) :
    conjugate U (basisPower (I := I) h) = tensorPower (I := I) (columnState U h) := by
  ext x y
  simp [conjugate, basisPower, Matrix.mul_apply, Matrix.single_apply, tensorPower,
    columnState, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, Finset.prod_mul_distrib, ite_and]

/-- The orbit-averaging projector has literal row sums one. -/
theorem projector_row_sum (x : I → H) :
    (∑ y, symmetricProjector I H x y) = 1 := by
  have h := congrFun (projector_mulVec_tensorVector (I := I) (H := H) (fun _ => 1)) x
  simpa only [Matrix.mulVec, dotProduct, tensorVector, Finset.prod_const_one, mul_one] using h

/-- Occupation support, right permutation symmetry and one common row sum
characterize a scalar multiple of the symmetric projector in every dimension. -/
theorem eq_smul_projector_of_occupation_rows
    (T : Matrix (I → H) (I → H) ℂ) (c : ℂ)
    (hperm : ∀ π : Equiv.Perm I, T * copyPerm π = T)
    (hsupp : ∀ x y, (¬ ∀ a, occupation x a = occupation y a) → T x y = 0)
    (hrow : ∀ x, (∑ y, T x y) = c) : T = c • symmetricProjector I H := by
  ext x y
  let r : Finset (I → H) := univ.filter (fun z => ∀ a, occupation x a = occupation z a)
  have hr : (r.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨x, by simp [r]⟩)
  have hT (z : I → H) : T x z =
      if ∀ a, occupation x a = occupation z a then T x x else 0 := by
    by_cases hz : ∀ a, occupation x a = occupation z a
    · rw [if_pos hz]
      obtain ⟨π, hπ⟩ := exists_perm_of_occupation_eq x z hz
      have he := congrArg (fun M : Matrix (I → H) (I → H) ℂ => M x z) (hperm π)
      rw [mul_copyPerm, ← hπ] at he
      exact he.symm
    · rw [if_neg hz]
      exact hsupp x z hz
  have hP (z : I → H) : symmetricProjector I H x z =
      if ∀ a, occupation x a = occupation z a then symmetricProjector I H x x else 0 := by
    by_cases hz : ∀ a, occupation x a = occupation z a
    · rw [if_pos hz]
      obtain ⟨π, hπ⟩ := exists_perm_of_occupation_eq x z hz
      have he := congrArg (fun M : Matrix (I → H) (I → H) ℂ => M x z)
        (projector_mul_copyPerm (I := I) (H := H) π)
      rw [mul_copyPerm, ← hπ] at he
      exact he.symm
    · rw [if_neg hz]
      apply projector_entry_eq_zero_of_occupation_ne
      simpa only [not_forall] using hz
  have hsum (u : ℂ) :
      (∑ z : I → H, if ∀ a, occupation x a = occupation z a then u else 0) =
        (r.card : ℂ) * u := by
    rw [← Finset.sum_filter]
    simp [r]
  have ht : (r.card : ℂ) * T x x = c := by
    calc
      _ = ∑ z, T x z := by
        rw [← hsum (T x x)]
        exact Finset.sum_congr rfl (fun z _ => (hT z).symm)
      _ = c := hrow x
  have hp : (r.card : ℂ) * symmetricProjector I H x x = 1 := by
    calc
      _ = ∑ z, symmetricProjector I H x z := by
        rw [← hsum (symmetricProjector I H x x)]
        exact Finset.sum_congr rfl (fun z _ => (hP z).symm)
      _ = 1 := projector_row_sum x
  have hd : T x x = c * symmetricProjector I H x x := by
    apply mul_left_cancel₀ hr
    calc
      (r.card : ℂ) * T x x = c := ht
      _ = c * ((r.card : ℂ) * symmetricProjector I H x x) := by rw [hp, mul_one]
      _ = _ := by ring
  change T x y = c * symmetricProjector I H x y
  rw [hT y, hP y]
  split_ifs with hxy
  · exact hd
  · simp

/-- Actual pure-tensor Haar moment, with no restriction relating copy count
and local dimension. The trace normalization is derived from the rank-one input. -/
theorem average_basisPower_eq_normalized_projector (h : H) :
    average (basisPower (I := I) h) =
      (symmetricProjector I H).trace⁻¹ • symmetricProjector I H := by
  let X := basisPower (I := I) h
  let c : ℂ := ∑ z, average X z (fun _ => h)
  have he : average X = c • symmetricProjector I H :=
    eq_smul_projector_of_occupation_rows (average X) c
      (fun π => average_mul_copyPerm X π (basisPower_mul_copyPerm h π))
      (average_entry_eq_zero_of_occupation_ne X)
      (fun x => average_row_sum X x (fun _ => h))
  have ht : c * (symmetricProjector I H).trace = 1 := by
    have hh := congrArg Matrix.trace he
    simpa only [trace_average, X, trace_basisPower, Matrix.trace_smul, smul_eq_mul] using hh.symm
  have hn : (symmetricProjector I H).trace ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at ht
    exact zero_ne_one ht
  have hc : c = (symmetricProjector I H).trace⁻¹ := by
    apply mul_right_cancel₀ hn
    rw [ht, inv_mul_cancel₀ hn]
  simpa only [X, hc] using he

/-- The normalized symmetric projector is the actual probability-Haar
mixture of identical one-site pure-state powers, for every copy count. -/
theorem integral_columnState_tensorPower (h : H) :
    (∫ U : Matrix.unitaryGroup H ℂ,
      tensorPower (I := I) (columnState U h) ∂unitaryHaar H) =
      (symmetricProjector I H).trace⁻¹ • symmetricProjector I H := by
  rw [← average_basisPower_eq_normalized_projector h]
  apply integral_congr_ae
  filter_upwards [] with U
  exact (conjugate_basisPower U h).symm

/-- An exact finite ensemble of actual unitary-column pure states represents
the normalized symmetric projector for every copy count and local dimension. -/
theorem exists_finite_columnState_ensemble (h : H) :
    ∃ (F : Type) (_ : Fintype F) (p : F → ℝ)
      (U : F → Matrix.unitaryGroup H ℂ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∑ j, p j • tensorPower (I := I) (columnState (U j) h)) =
        (symmetricProjector I H).trace⁻¹ • symmetricProjector I H := by
  obtain ⟨F, hF, p, U, hp, hsum, he⟩ :=
    RepetitionConvex.exists_finite_integral_ensemble
      (fun V : Matrix.unitaryGroup H ℂ => conjugate V (basisPower (I := I) h))
      (continuous_conjugate (basisPower (I := I) h))
      (integrable_conjugate (basisPower (I := I) h))
  refine ⟨F, hF, p, U, hp, hsum, ?_⟩
  calc
    (∑ j, p j • tensorPower (I := I) (columnState (U j) h)) =
        ∑ j, p j • conjugate (U j) (basisPower (I := I) h) := by
      simp only [conjugate_basisPower]
    _ = average (basisPower (I := I) h) := he
    _ = _ := average_basisPower_eq_normalized_projector h

/-- The same finite ensemble recorded as normalized vectors, making the
actual purity and tensor-power formula explicit for later partial tracing. -/
theorem exists_finite_pureTensor_ensemble (h : H) :
    ∃ (F : Type) (_ : Fintype F) (p : F → ℝ) (v : F → H → ℂ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j, star (v j) ⬝ᵥ v j = 1) ∧
      (∑ j, p j • tensorPower (I := I) (Matrix.vecMulVec (v j) (star (v j)))) =
        (symmetricProjector I H).trace⁻¹ • symmetricProjector I H := by
  obtain ⟨F, hF, p, U, hp, hsum, he⟩ := exists_finite_columnState_ensemble (I := I) h
  exact ⟨F, hF, p, (fun j a => U j a h), hp, hsum,
    (fun j => column_normalized (U j) h), he⟩

end Extensions.RepetitionHaarMoment
