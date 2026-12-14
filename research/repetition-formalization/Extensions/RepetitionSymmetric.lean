import Extensions.ObservationTensorInvariant
import Mathlib.Analysis.Matrix.Order
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Fintype

/-!
# The actual symmetric projection for arbitrary copy counts

The operator is the finite average of the literal copy-permutation matrices.
There is no stable-dimension hypothesis.  The normalization, projection and
pure-tensor support properties are proved from this finite definition.
-/

open Finset Matrix
open scoped Classical ComplexOrder MatrixOrder

noncomputable section

namespace Extensions.RepetitionSymmetric

open ObservationTensorInvariant

variable {I H K : Type*} [Fintype I] [Fintype H] [Fintype K]

/-- Average of actual permutation matrices on the copy positions. -/
def symmetricProjector (I H : Type*) [Fintype I] [Fintype H] :
    Matrix (I → H) (I → H) ℂ :=
  (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ • ∑ π : Equiv.Perm I, copyPerm π

/-- The literal repeated tensor of a vector. -/
def tensorVector (v : H → ℂ) : (I → H) → ℂ := fun x => ∏ i, v (x i)

theorem perm_card_ne_zero : (Fintype.card (Equiv.Perm I) : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem copyPerm_mul_copyPerm (π σ : Equiv.Perm I) :
    copyPerm (H := H) π * copyPerm σ = copyPerm (σ * π) := by
  ext x y
  rw [copyPerm_mul]
  have he : (fun i => x (π.symm i)) = (fun i => y (σ i)) ↔
      x = fun i => y ((σ * π) i) := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (π i)
    · intro h
      funext i
      simpa using congrFun h (π.symm i)
  simp only [copyPerm, he]

theorem copyPerm_mul_projector (π : Equiv.Perm I) :
    copyPerm (H := H) π * symmetricProjector I H = symmetricProjector I H := by
  unfold symmetricProjector
  rw [Matrix.mul_smul, Finset.mul_sum]
  simp_rw [copyPerm_mul_copyPerm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight π) (copyPerm (H := H))

theorem projector_mul_copyPerm (π : Equiv.Perm I) :
    symmetricProjector I H * copyPerm π = symmetricProjector I H := by
  unfold symmetricProjector
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [copyPerm_mul_copyPerm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (copyPerm (H := H))

theorem projector_commute_tensorPower (A : Matrix H H ℂ) :
    Commute (symmetricProjector I H) (tensorPower A) := by
  exact (Commute.sum_left _ _ _ fun π _ =>
    copyPerm_commute_tensorPower π A).smul_left _

theorem projector_isHermitian : (symmetricProjector I H).IsHermitian := by
  unfold Matrix.IsHermitian symmetricProjector
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [copyPerm_conjTranspose]
  have hs : (∑ π : Equiv.Perm I, copyPerm (H := H) π.symm) = ∑ π, copyPerm π :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm I)) (copyPerm (H := H))
  rw [hs]
  congr 1
  simp

theorem projector_entry_real (x y : I → H) :
    star (symmetricProjector I H x y) = symmetricProjector I H x y := by
  simp [symmetricProjector, Matrix.smul_apply, Matrix.sum_apply, copyPerm]

theorem projector_transpose : (symmetricProjector I H)ᵀ = symmetricProjector I H := by
  ext x y
  have h := congrArg (fun A : Matrix (I → H) (I → H) ℂ => A x y)
    (projector_isHermitian (I := I) (H := H)).eq
  simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply,
    projector_entry_real] using h

theorem projector_mul_self : symmetricProjector I H * symmetricProjector I H =
    symmetricProjector I H := by
  change ((Fintype.card (Equiv.Perm I) : ℂ)⁻¹ • ∑ π : Equiv.Perm I, copyPerm π) *
    symmetricProjector I H = symmetricProjector I H
  rw [Matrix.smul_mul, Finset.sum_mul]
  simp_rw [copyPerm_mul_projector]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ perm_card_ne_zero, one_smul]

theorem projector_posSemidef : (symmetricProjector I H).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (symmetricProjector I H)
  rwa [projector_isHermitian.eq, projector_mul_self] at h

theorem projector_nonneg : 0 ≤ symmetricProjector I H :=
  projector_posSemidef.nonneg

theorem copyPerm_mulVec_tensorVector (π : Equiv.Perm I) (v : H → ℂ) :
    copyPerm π *ᵥ tensorVector (I := I) v = tensorVector v := by
  ext x
  have he (y : I → H) : (x = fun i => y (π i)) ↔
      y = fun i => x (π.symm i) := by
    constructor
    · intro h
      funext i
      simpa using (congrFun h (π.symm i)).symm
    · rintro rfl
      simp
  simp only [Matrix.mulVec, dotProduct, copyPerm, he, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, tensorVector]
  exact Equiv.prod_comp π.symm (fun i => v (x i))

theorem projector_mulVec_tensorVector (v : H → ℂ) :
    symmetricProjector I H *ᵥ tensorVector v = tensorVector v := by
  unfold symmetricProjector
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [copyPerm_mulVec_tensorVector]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ perm_card_ne_zero, one_smul]

theorem tensorVector_inner (v w : H → ℂ) :
    star (tensorVector (I := I) v) ⬝ᵥ tensorVector w =
      (star v ⬝ᵥ w) ^ Fintype.card I := by
  simp only [dotProduct, Pi.star_apply, tensorVector, star_prod, ← Finset.prod_mul_distrib]
  simpa only [Finset.prod_const, Finset.card_univ] using
    (Fintype.prod_sum (fun (_ : I) (a : H) => star (v a) * w a)).symm

omit [Fintype H] [Fintype K] in
theorem copyPerm_submatrix (e : H ↪ K) (π : Equiv.Perm I) :
    (copyPerm (H := K) π).submatrix (fun x i => e (x i)) (fun x i => e (x i)) =
      copyPerm (H := H) π := by
  ext x y
  have he : (fun i => e (x i)) = (fun i => e (y (π i))) ↔ x = fun i => y (π i) := by
    constructor
    · intro h
      funext i
      exact e.injective (congrFun h i)
    · rintro rfl
      rfl
  simp only [Matrix.submatrix_apply, copyPerm, he]

theorem symmetricProjector_submatrix (e : H ↪ K) :
    (symmetricProjector I K).submatrix (fun x i => e (x i)) (fun x i => e (x i)) =
      symmetricProjector I H := by
  ext x y
  simp only [symmetricProjector, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact congrArg (fun M : Matrix (I → H) (I → H) ℂ => M x y) (copyPerm_submatrix e π)

/-- A normalized vector in the range of the actual projector has its literal
rank-one operator below that projector. -/
theorem vector_rankOne_le_projector (w : (I → H) → ℂ)
    (hnorm : star w ⬝ᵥ w = 1) (hfix : symmetricProjector I H *ᵥ w = w) :
    Matrix.vecMulVec w (star w) ≤ symmetricProjector I H := by
  let R : Matrix (I → H) (I → H) ℂ := Matrix.vecMulVec w (star w)
  have hR : R.IsHermitian := (Matrix.posSemidef_vecMulVec_self_star w).isHermitian
  have hPR : symmetricProjector I H * R = R := by
    dsimp [R]
    rw [Matrix.mul_vecMulVec, hfix]
  have hRP : R * symmetricProjector I H = R := by
    have h := congrArg Matrix.conjTranspose hPR
    simpa only [Matrix.conjTranspose_mul, hR.eq, projector_isHermitian.eq] using h
  have hRR : R * R = R := by
    dsimp [R]
    rw [Matrix.vecMulVec_mul_vecMulVec, hnorm, one_smul]
  have hQ : (symmetricProjector I H - R).IsHermitian := projector_isHermitian.sub hR
  have hQQ : (symmetricProjector I H - R) * (symmetricProjector I H - R) =
      symmetricProjector I H - R := by
    rw [sub_mul, mul_sub, mul_sub, projector_mul_self, hPR, hRP, hRR]
    abel
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (symmetricProjector I H - R)
  rw [hQ.eq, hQQ] at hpos
  exact sub_nonneg.mp hpos.nonneg

theorem tensorVector_rankOne_le_projector (v : H → ℂ) (hnorm : star v ⬝ᵥ v = 1) :
    Matrix.vecMulVec (tensorVector (I := I) v) (star (tensorVector v)) ≤
      symmetricProjector I H := by
  apply vector_rankOne_le_projector
  · rw [tensorVector_inner, hnorm, one_pow]
  · exact projector_mulVec_tensorVector v

omit [Fintype H] in
/-- Equal occupation numbers give an actual permutation of positions, even
when labels repeat and the copy count exceeds the one-site dimension. -/
theorem exists_perm_of_occupation_eq (x y : I → H)
    (h : ∀ a, occupation x a = occupation y a) :
    ∃ π : Equiv.Perm I, x = fun i => y (π i) := by
  have hc (a : H) : Fintype.card {i : I // x i = a} =
      Fintype.card {i : I // y i = a} := by
    simpa only [Fintype.card_subtype, occupation] using h a
  let e (a : H) : {i : I // x i = a} ≃ {i : I // y i = a} :=
    Fintype.equivOfCardEq (hc a)
  let π : Equiv.Perm I := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  refine ⟨π, funext fun i => ?_⟩
  exact ((e (x i) ⟨i, rfl⟩).property).symm

omit [Fintype H] in
theorem occupation_comp_perm (x : I → H) (π : Equiv.Perm I) (a : H) :
    occupation (fun i => x (π i)) a = occupation x a := by
  have he : {i : I // x (π i) = a} ≃ {i : I // x i = a} :=
    π.subtypeEquiv (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype, occupation] using Fintype.card_congr he

theorem projector_entry_eq_zero_of_occupation_ne {x y : I → H}
    (h : ∃ a, occupation x a ≠ occupation y a) : symmetricProjector I H x y = 0 := by
  obtain ⟨a, ha⟩ := h
  have hπ (π : Equiv.Perm I) : x ≠ fun i => y (π i) := by
    intro he
    apply ha
    rw [he, occupation_comp_perm]
  simp [symmetricProjector, Matrix.smul_apply, Matrix.sum_apply, copyPerm, hπ]

theorem projector_const_entry (a : H) :
    symmetricProjector I H (fun _ => a) (fun _ => a) = 1 := by
  simp [symmetricProjector, Matrix.smul_apply, Matrix.sum_apply, copyPerm]

theorem one_le_projector_trace [Nonempty H] :
    1 ≤ (symmetricProjector I H).trace.re := by
  let a : H := Classical.choice inferInstance
  have hdiag (x : I → H) : 0 ≤ symmetricProjector I H x x :=
    projector_posSemidef.diag_nonneg
  have h := Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset (I → H))) => hdiag x)
    (Finset.mem_univ (fun _ : I => a))
  have hc : (1 : ℂ) ≤ (symmetricProjector I H).trace := by
    simpa only [projector_const_entry, Matrix.trace, Matrix.diag] using h
  exact (Complex.le_def.mp hc).1

theorem projector_trace_pos [Nonempty H] :
    0 < (symmetricProjector I H).trace.re :=
  lt_of_lt_of_le zero_lt_one one_le_projector_trace

theorem projector_trace_ne_zero [Nonempty H] :
    (symmetricProjector I H).trace ≠ 0 := by
  intro h
  have hp := projector_trace_pos (I := I) (H := H)
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

@[instance_reducible]
private def wordAction : MulAction (Equiv.Perm I) (I → H) where
  smul π x i := x (π.symm i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Burnside counting and the occupation-map injection give a polynomial
trace bound for arbitrary copy counts, with the local dimension fixed. -/
theorem projector_trace_le_polynomial :
    (symmetricProjector I H).trace.re ≤
      (Fintype.card I + 1 : ℝ) ^ Fintype.card H := by
  let : MulAction (Equiv.Perm I) (I → H) := wordAction
  let Ω := Quotient (MulAction.orbitRel (Equiv.Perm I) (I → H))
  let : Fintype Ω := Fintype.ofFinite Ω
  have ht (π : Equiv.Perm I) : (copyPerm (H := H) π.symm).trace =
      (Fintype.card (MulAction.fixedBy (I → H) π) : ℂ) := by
    change (∑ x : I → H, if x = (fun i => x (π.symm i)) then (1 : ℂ) else 0) =
      (Fintype.card {x : I → H // (fun i => x (π.symm i)) = x} : ℂ)
    simp [Fintype.card_subtype, eq_comm]
  have hb : (∑ π : Equiv.Perm I, Fintype.card (MulAction.fixedBy (I → H) π)) =
      Fintype.card Ω * Fintype.card (Equiv.Perm I) :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm I) (I → H)
  have hsum : (∑ π : Equiv.Perm I, (copyPerm (H := H) π).trace) =
      (Fintype.card Ω : ℂ) * (Fintype.card (Equiv.Perm I) : ℂ) := by
    calc
      _ = ∑ π : Equiv.Perm I, (copyPerm (H := H) π.symm).trace :=
        (Equiv.sum_comp (Equiv.inv (Equiv.Perm I))
          (fun π => (copyPerm (H := H) π).trace)).symm
      _ = ∑ π : Equiv.Perm I, (Fintype.card (MulAction.fixedBy (I → H) π) : ℂ) := by
        simp_rw [ht]
      _ = _ := by exact_mod_cast hb
  have htrace : (symmetricProjector I H).trace = (Fintype.card Ω : ℂ) := by
    simp only [symmetricProjector, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [hsum]
    field_simp
  let hist : (I → H) → H → Fin (Fintype.card I + 1) :=
    fun x a => ⟨occupation x a, Nat.lt_succ_of_le (occupation_le x a)⟩
  have hhist (x y : I → H) (h : MulAction.orbitRel (Equiv.Perm I) (I → H) x y) :
      hist x = hist y := by
    obtain ⟨π, hπ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    funext a
    apply Fin.ext
    change occupation x a = occupation y a
    rw [← hπ]
    exact occupation_comp_perm y π.symm a
  let f : Ω → (H → Fin (Fintype.card I + 1)) := Quotient.lift hist hhist
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        change hist x = hist y at hab
        have ho (a : H) : occupation x a = occupation y a :=
          congrArg Fin.val (congrFun hab a)
        obtain ⟨π, hπ⟩ := exists_perm_of_occupation_eq x y ho
        apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        apply MulAction.mem_orbit_iff.mpr
        refine ⟨π.symm, ?_⟩
        change (fun i => y (π.symm.symm i)) = x
        simpa using hπ.symm
  have hc : Fintype.card Ω ≤ (Fintype.card I + 1) ^ Fintype.card H := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  rw [htrace]
  exact_mod_cast hc


/-- The multiset of labels in a literal copy-indexed word. -/
def wordSym (x : I → H) : Sym H (Fintype.card I) :=
  ⟨univ.val.map x, by simp⟩

omit [Fintype H] in
theorem wordSym_count (x : I → H) (a : H) :
    (wordSym x).val.count a = occupation x a := by
  simp [wordSym, Multiset.count_map, ← Finset.filter_val, occupation, eq_comm]

omit [Fintype H] in
theorem wordSym_eq_iff (x y : I → H) :
    wordSym x = wordSym y ↔ ∀ a, occupation x a = occupation y a := by
  constructor
  · intro h a
    have hc := congrArg (fun s : Sym H (Fintype.card I) => s.val.count a) h
    simpa only [wordSym_count] using hc
  · intro h
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro a
    simpa only [wordSym_count] using h a

omit [Fintype H] in
theorem wordSym_surjective : Function.Surjective (wordSym (I := I) (H := H)) := by
  intro s
  let e : I ≃ s.val := Fintype.equivOfCardEq (by rw [Multiset.card_coe, s.property])
  refine ⟨fun i => (e i : H), ?_⟩
  apply Subtype.ext
  change univ.val.map ((fun x : s.val => (x : H)) ∘ e) = s.val
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

/-- Exact symmetric-subspace dimension, obtained by an actual orbit-to-multiset
bijection after Burnside counting. No stable-dimension restriction is used. -/
theorem projector_trace_eq_multichoose :
    (symmetricProjector I H).trace =
      (Nat.multichoose (Fintype.card H) (Fintype.card I) : ℂ) := by
  let : MulAction (Equiv.Perm I) (I → H) := wordAction
  let Ω := Quotient (MulAction.orbitRel (Equiv.Perm I) (I → H))
  let : Fintype Ω := Fintype.ofFinite Ω
  have ht (π : Equiv.Perm I) : (copyPerm (H := H) π.symm).trace =
      (Fintype.card (MulAction.fixedBy (I → H) π) : ℂ) := by
    change (∑ x : I → H, if x = (fun i => x (π.symm i)) then (1 : ℂ) else 0) =
      (Fintype.card {x : I → H // (fun i => x (π.symm i)) = x} : ℂ)
    simp [Fintype.card_subtype, eq_comm]
  have hb : (∑ π : Equiv.Perm I, Fintype.card (MulAction.fixedBy (I → H) π)) =
      Fintype.card Ω * Fintype.card (Equiv.Perm I) :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm I) (I → H)
  have hsum : (∑ π : Equiv.Perm I, (copyPerm (H := H) π).trace) =
      (Fintype.card Ω : ℂ) * (Fintype.card (Equiv.Perm I) : ℂ) := by
    calc
      _ = ∑ π : Equiv.Perm I, (copyPerm (H := H) π.symm).trace :=
        (Equiv.sum_comp (Equiv.inv (Equiv.Perm I))
          (fun π => (copyPerm (H := H) π).trace)).symm
      _ = ∑ π : Equiv.Perm I, (Fintype.card (MulAction.fixedBy (I → H) π) : ℂ) := by
        simp_rw [ht]
      _ = _ := by exact_mod_cast hb
  have htrace : (symmetricProjector I H).trace = (Fintype.card Ω : ℂ) := by
    simp only [symmetricProjector, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [hsum]
    field_simp
  have hsym (x y : I → H) (h : MulAction.orbitRel (Equiv.Perm I) (I → H) x y) :
      wordSym x = wordSym y := by
    apply (wordSym_eq_iff x y).mpr
    obtain ⟨π, hπ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    intro a
    rw [← hπ]
    exact occupation_comp_perm y π.symm a
  let f : Ω → Sym H (Fintype.card I) := Quotient.lift wordSym hsym
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        change wordSym x = wordSym y at hab
        obtain ⟨π, hπ⟩ := exists_perm_of_occupation_eq x y ((wordSym_eq_iff x y).mp hab)
        apply Quotient.sound
        apply MulAction.orbitRel_apply.mpr
        apply MulAction.mem_orbit_iff.mpr
        refine ⟨π.symm, ?_⟩
        change (fun i => y (π.symm.symm i)) = x
        simpa using hπ.symm
  have hs : Function.Surjective f := by
    intro s
    obtain ⟨x, hx⟩ := wordSym_surjective (I := I) s
    exact ⟨Quotient.mk _ x, hx⟩
  rw [htrace, Fintype.card_congr (Equiv.ofBijective f ⟨hf, hs⟩), Sym.card_sym_eq_multichoose]

theorem projector_trace_eq_choose :
    (symmetricProjector I H).trace =
      (Nat.choose (Fintype.card H + Fintype.card I - 1) (Fintype.card I) : ℂ) := by
  rw [projector_trace_eq_multichoose, Nat.multichoose_eq]

/-- The binomial normalization appearing in the universal covariance lemma. -/
theorem projector_trace_eq_choose_dim [Nonempty H] :
    (symmetricProjector I H).trace =
      (Nat.choose (Fintype.card I + Fintype.card H - 1) (Fintype.card H - 1) : ℂ) := by
  rw [projector_trace_eq_choose, Nat.add_comm]
  have hp := Fintype.card_pos (α := H)
  have hk : Fintype.card I ≤ Fintype.card I + Fintype.card H - 1 := by omega
  have he : Fintype.card I + Fintype.card H - 1 - Fintype.card I = Fintype.card H - 1 := by
    omega
  rw [← Nat.choose_symm hk, he]

omit [Fintype H] in
theorem tensorPower_rankOne (v : H → ℂ) :
    tensorPower (I := I) (Matrix.vecMulVec v (star v)) =
      Matrix.vecMulVec (tensorVector (I := I) v) (star (tensorVector v)) := by
  ext x y
  simp only [tensorPower, Matrix.vecMulVec_apply, Pi.star_apply, tensorVector,
    Finset.prod_mul_distrib, star_prod]

theorem tensorPower_rankOne_le_projector (v : H → ℂ) (hnorm : star v ⬝ᵥ v = 1) :
    tensorPower (I := I) (Matrix.vecMulVec v (star v)) ≤ symmetricProjector I H := by
  rw [tensorPower_rankOne]
  exact tensorVector_rankOne_le_projector v hnorm


end Extensions.RepetitionSymmetric
