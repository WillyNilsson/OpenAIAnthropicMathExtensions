import Extensions.RepetitionAttainment
import Extensions.RepetitionPairOptimizer
import Extensions.RepetitionPairDuality
import Extensions.RepetitionPositivePair

/-!
# Actual positive-product Gram pair laws

The optimizing family is the compact convex hull of literal two-column
Born arrays obtained by vectorizing normalized positive local matrices.
Its positivity, normalization and positive-semidefinite Gram structure
are proved from the original measurement effects.
-/

noncomputable section
namespace Extensions.RepetitionPairFamily

open Matrix Finset RepetitionPolar RepetitionGram RepetitionAttainment
open RepetitionPairOptimizer RepetitionTensorPower
open scoped Classical MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section Arrays
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

/-- The literal matrix of paired outcome probabilities for a coefficient matrix C. -/
def gramArray (M : B → Matrix A A ℂ) (C : Matrix A A ℂ) : Matrix B B ℝ :=
  fun i j => Third.rt (M i * C * M j * C)

omit [Fintype B] [DecidableEq A] in
theorem gramArray_symmetric (M : B → Matrix A A ℂ) (C : Matrix A A ℂ) (i j : B) :
    gramArray M C i j = gramArray M C j i := by
  dsimp only [gramArray, Third.rt]
  have h := trace_mul_comm (M i * C) (M j * C)
  simpa only [mul_assoc] using congrArg Complex.re h

omit [Fintype B] [DecidableEq A] in
theorem gramArray_nonneg (M : B → Matrix A A ℂ) (hM : ∀ i, 0 ≤ M i)
    (C : Matrix A A ℂ) (hC : 0 ≤ C) (i j : B) : 0 ≤ gramArray M C i j := by
  have hp : 0 ≤ C * M j * C := by
    simpa only [hC.posSemidef.isHermitian.eq] using
      ((hM j).posSemidef.mul_mul_conjTranspose_same C).nonneg
  simpa only [gramArray, mul_assoc] using rt_mul_nonneg (M i) (C * M j * C) (hM i) hp

omit [Fintype B] in
theorem hermitian_square_trace_nonneg (T C : Matrix A A ℂ) (hT : T.IsHermitian)
    (hC : 0 ≤ C) : 0 ≤ Third.rt (T * C * T * C) := by
  let S := CFC.sqrt C
  have hS : S.IsHermitian := (CFC.sqrt_nonneg C).posSemidef.isHermitian
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self C hC
  have hSTS : (S * T * S).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, hS.eq, hT.eq, mul_assoc]
  have he : hsSq (S * T * S) = Third.rt (T * C * T * C) := by
    rw [hsSq, hSTS.eq, Third.rt, Third.rt]
    congr 1
    calc
      ((S * T * S) * (S * T * S)).trace = (S * (T * C * T) * S).trace := by
        congr 1
        rw [← hSS]
        noncomm_ring
      _ = ((T * C * T) * S * S).trace := by
        simpa only [mul_assoc] using trace_mul_comm S ((T * C * T) * S)
      _ = _ := by rw [mul_assoc (T * C * T), hSS]
  rw [← he]
  exact hsSq_nonneg _

/-- The outcome probability array is positive semidefinite as a real matrix. -/
theorem gramArray_posSemidef (M : B → Matrix A A ℂ) (hM : ∀ i, (M i).IsHermitian)
    (C : Matrix A A ℂ) (hC : 0 ≤ C) : (gramArray M C).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    intro i j
    simpa only [star_trivial] using gramArray_symmetric M C j i
  intro x
  let T : Matrix A A ℂ := ∑ i, (x i) • M i
  have hT : T.IsHermitian := by
    change (∑ i, x i • M i)ᴴ = ∑ i, x i • M i
    simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, (hM _).eq]
  have he : Third.rt (T * C * T * C) = star x ⬝ᵥ (gramArray M C *ᵥ x) := by
    simp only [T, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Third.rt, trace_sum, trace_smul, Complex.re_sum, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      dotProduct, mulVec, Pi.star_apply, star_trivial, gramArray]
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro j _
    have hs := gramArray_symmetric M C j i
    dsimp only [gramArray, Third.rt] at hs
    rw [hs]
    ring
  rw [← he]
  exact hermitian_square_trace_nonneg T C hT hC

omit [DecidableEq A] in
theorem gramArray_sum (M : B → Matrix A A ℂ) (C : Matrix A A ℂ) :
    (∑ i, ∑ j, gramArray M C i j) = Third.rt ((∑ i, M i) * C * (∑ i, M i) * C) := by
  simp only [gramArray, sum_mul, mul_sum, Third.rt, trace_sum, Complex.re_sum]
  exact sum_comm

omit [DecidableEq A] in
/-- The literal moment of the paired Born array is the paired tilted-effect score. -/
theorem gramArray_pairMoment (M : B → Matrix A A ℂ) (C : Matrix A A ℂ)
    (v : B → ℝ) :
    pairMoment (gramArray M C) v =
      Third.rt ((∑ i, Real.exp (v i) • M i) * C *
        (∑ i, Real.exp (v i) • M i) * C) := by
  rw [← gramArray_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [gramArray, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    rt_smul_real, Real.exp_add]
  ring

theorem gramArray_normalized (M : B → Matrix A A ℂ) (hM : ∑ i, M i = 1)
    (C : Matrix A A ℂ) (hC : C.IsHermitian) (hunit : hsSq C = 1) :
    (∑ i, ∑ j, gramArray M C i j) = 1 := by
  rw [gramArray_sum, hM, one_mul, mul_one]
  simpa only [hsSq, hC.eq] using hunit

omit [Fintype B] in
theorem trace_effect_mul_le (Y T : Matrix A A ℂ) (hY : Y ≤ 1) (hT : 0 ≤ T) :
    Third.rt (Y * T) ≤ Third.rt T := by
  have h := rt_mul_nonneg (1 - Y) T (sub_nonneg.mpr hY) hT
  simpa only [sub_mul, one_mul, Third.rt, trace_sub, Complex.sub_re, sub_nonneg] using h

theorem gramArray_subnormalized (M : B → Matrix A A ℂ) (hM : ∀ i, 0 ≤ M i)
    (hsum : (∑ i, M i) ≤ 1) (C : Matrix A A ℂ) (hC : 0 ≤ C)
    (hunit : hsSq C = 1) : (∑ i, ∑ j, gramArray M C i j) ≤ 1 := by
  let Y := ∑ i, M i
  have hY : 0 ≤ Y := sum_nonneg fun i _ => hM i
  have hp : 0 ≤ C * Y * C := by
    simpa only [hC.posSemidef.isHermitian.eq] using
      (hY.posSemidef.mul_mul_conjTranspose_same C).nonneg
  have hCC : 0 ≤ C * C := by
    simpa only [hC.posSemidef.isHermitian.eq] using (posSemidef_self_mul_conjTranspose C).nonneg
  have hfirst := trace_effect_mul_le Y (C * Y * C) hsum hp
  have hsecond := trace_effect_mul_le Y (C * C) hsum hCC
  have hcycle : Third.rt (C * Y * C) = Third.rt (Y * (C * C)) := by
    simpa only [Third.rt, mul_assoc] using congrArg Complex.re (trace_mul_comm C (Y * C))
  rw [gramArray_sum]
  change Third.rt (Y * C * Y * C) ≤ 1
  have hone : Third.rt (C * C) = 1 := by
    simpa only [hsSq, hC.posSemidef.isHermitian.eq] using hunit
  rw [hcycle] at hfirst
  rw [hone] at hsecond
  exact (show Third.rt (Y * C * Y * C) ≤ Third.rt (Y * (C * C)) by
    simpa only [mul_assoc] using hfirst).trans hsecond

omit [Fintype B] in
theorem hsSq_one : hsSq (1 : Matrix A A ℂ) = Fintype.card A := by
  simp only [hsSq, conjTranspose_one, mul_one, Third.rt, trace_one, Complex.natCast_re]

omit [Fintype B] [DecidableEq A] in
theorem hsSq_smul_real (c : ℝ) (X : Matrix A A ℂ) : hsSq (c • X) = c^2 * hsSq X := by
  simp only [hsSq_eq_sum, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← mul_sum]

/-- A positive Hilbert--Schmidt unit coefficient matrix in every nonzero dimension. -/
def normalizedIdentity (A : Type) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  (Real.sqrt (Fintype.card A : ℝ))⁻¹ • (1 : Matrix A A ℂ)

omit [Fintype B] in
theorem normalizedIdentity_nonneg : 0 ≤ normalizedIdentity A := by
  exact (PosSemidef.smul (PosSemidef.one : (1 : Matrix A A ℂ).PosSemidef)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).nonneg

omit [Fintype B] in
theorem normalizedIdentity_hsSq [Nonempty A] : hsSq (normalizedIdentity A) = 1 := by
  have hd : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < Real.sqrt (Fintype.card A : ℝ) := Real.sqrt_pos.mpr hd
  rw [normalizedIdentity, hsSq_smul_real, inv_pow,
    Real.sq_sqrt hd.le, hsSq_one, inv_mul_cancel₀ hd.ne']

end Arrays

section Laboratories
variable {L B : Type} [Fintype L] [DecidableEq L] [Fintype B]
  {H : L → Type} [∀ l, Fintype (H l)] [∀ l, DecidableEq (H l)]

/-- The paired array from actual normalized positive local coefficient matrices. -/
def gramLaw (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) : Matrix B B ℝ := gramArray M (productMatrix X)

/-- Finite classical mixtures of the actual positive-product pair laws. -/
def family (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) : Set (Matrix B B ℝ) :=
  convexHull ℝ (gramLaw M '' positiveTesters H)

omit [Fintype B] [∀ l, DecidableEq (H l)] in
theorem continuous_gramLaw (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    Continuous (gramLaw M) := by
  unfold gramLaw gramArray Third.rt productMatrix
  fun_prop

theorem family_compact (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) : IsCompact (family M) :=
  RepetitionConvex.isCompact_convexHull
    (positiveTesters_compact.image (continuous_gramLaw M))

omit [Fintype B] [∀ l, DecidableEq (H l)] in
theorem family_convex (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) : Convex ℝ (family M) :=
  convex_convexHull ℝ _

omit [Fintype B] [∀ l, DecidableEq (H l)] in
theorem gramLaw_mem_family (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : X ∈ positiveTesters H) : gramLaw M X ∈ family M :=
  subset_convexHull ℝ _ ⟨X,hX,rfl⟩

omit [Fintype B] in
theorem family_nonempty [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) : (family M).Nonempty := by
  obtain ⟨X,hX⟩ := positiveTesters_nonempty (H := H)
  exact ⟨_,gramLaw_mem_family M X hX⟩

omit [Fintype B] [∀ l, DecidableEq (H l)] in
theorem family_nonneg (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ i, 0 ≤ M i) {Q : Matrix B B ℝ} (hQ : Q ∈ family M) : ∀ i j, 0 ≤ Q i j := by
  apply (convexHull_min (t := {Q : Matrix B B ℝ | ∀ i j, 0 ≤ Q i j}) ?_ ?_) hQ
  · rintro Q ⟨X,hX,rfl⟩
    exact gramArray_nonneg M hM _
      (productMatrix_nonneg X fun l => (hX l (Set.mem_univ _)).1)
  · intro P hP Q hQ a b ha hb _ i j
    exact add_nonneg (mul_nonneg ha (hP i j)) (mul_nonneg hb (hQ i j))

omit [Fintype B] [∀ l, DecidableEq (H l)] in
theorem family_symmetric (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {Q : Matrix B B ℝ} (hQ : Q ∈ family M) : ∀ i j, Q i j = Q j i := by
  apply (convexHull_min (t := {Q : Matrix B B ℝ | ∀ i j, Q i j = Q j i}) ?_ ?_) hQ
  · rintro Q ⟨X,_,rfl⟩
    exact gramArray_symmetric M _
  · intro P hP Q hQ a b _ _ _ i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP i j, hQ i j]

theorem family_posSemidef (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ i, (M i).IsHermitian) {Q : Matrix B B ℝ} (hQ : Q ∈ family M) :
    Q.PosSemidef := by
  apply (convexHull_min (t := {Q : Matrix B B ℝ | Q.PosSemidef}) ?_ ?_) hQ
  · rintro Q ⟨X,hX,rfl⟩
    exact gramArray_posSemidef M hM _
      (productMatrix_nonneg X fun l => (hX l (Set.mem_univ _)).1)
  · intro P hP Q hQ a b ha hb _
    exact (hP.smul ha).add (hQ.smul hb)

theorem family_normalized (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∑ i, M i = 1) {Q : Matrix B B ℝ} (hQ : Q ∈ family M) :
    (∑ i, ∑ j, Q i j) = 1 := by
  apply (convexHull_min (t := {Q : Matrix B B ℝ | (∑ i, ∑ j, Q i j) = 1}) ?_ ?_) hQ
  · rintro Q ⟨X,hX,rfl⟩
    have hpos := productMatrix_nonneg X fun l => (hX l (Set.mem_univ _)).1
    apply gramArray_normalized M hM _ hpos.posSemidef.isHermitian
    rw [hsSq_productMatrix]
    simp only [(hX _ (Set.mem_univ _)).2, prod_const_one]
  · intro P hP Q hQ a b _ _ hab
    change (∑ i, ∑ j, P i j) = 1 at hP
    change (∑ i, ∑ j, Q i j) = 1 at hQ
    change (∑ i, ∑ j, (a * P i j + b * Q i j)) = 1
    simp only [sum_add_distrib, ← mul_sum, hP, hQ, mul_one, hab]

theorem family_subnormalized (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ i, 0 ≤ M i) (hsum : (∑ i, M i) ≤ 1)
    {Q : Matrix B B ℝ} (hQ : Q ∈ family M) : (∑ i, ∑ j, Q i j) ≤ 1 := by
  apply (convexHull_min (t := {Q : Matrix B B ℝ | (∑ i, ∑ j, Q i j) ≤ 1}) ?_ ?_) hQ
  · rintro Q ⟨X,hX,rfl⟩
    apply gramArray_subnormalized M hM hsum _
      (productMatrix_nonneg X fun l => (hX l (Set.mem_univ _)).1)
    rw [hsSq_productMatrix]
    simp only [(hX _ (Set.mem_univ _)).2, prod_const_one]
  · intro P hP Q hQ a b ha hb hab
    change (∑ i, ∑ j, (a * P i j + b * Q i j)) ≤ 1
    simp only [sum_add_distrib, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hP ha)
      (mul_le_mul_of_nonneg_left hQ hb)).trans_eq (by simpa only [mul_one] using hab)

omit [Fintype L] [DecidableEq L] in
theorem normalizedIdentity_mem_testers [∀ l, Nonempty (H l)] :
    (fun l => normalizedIdentity (H l)) ∈ positiveTesters H :=
  fun _ _ => ⟨normalizedIdentity_nonneg, normalizedIdentity_hsSq⟩

omit [DecidableEq L] in
theorem product_normalizedIdentity :
    productMatrix (fun l => normalizedIdentity (H l)) =
      (∏ l, (Real.sqrt (Fintype.card (H l) : ℝ))⁻¹) • (1 : Matrix (∀ l, H l) (∀ l, H l) ℂ) := by
  simp only [normalizedIdentity, RepetitionPrefactor.productMatrix_smul_real,
    RepetitionFiniteAssembly.productMatrix_one]

omit [Fintype B] in
/-- Every nonzero positive effect has a positive diagonal atom in one fixed,
physically realizable positive-product Gram law. -/
theorem family_positive_diagonal [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hMne : ∀ i, M i ≠ 0) :
    ∃ Q ∈ family M, ∀ i, 0 < Q i i := by
  let d : ℝ := ∏ l, (Real.sqrt (Fintype.card (H l) : ℝ))⁻¹
  have hd : 0 < d := prod_pos fun l _ => inv_pos.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  refine ⟨gramLaw M (fun l => normalizedIdentity (H l)),
    gramLaw_mem_family M _ normalizedIdentity_mem_testers, ?_⟩
  intro i
  have he : gramLaw M (fun l => normalizedIdentity (H l)) i i = d^2 * hsSq (M i) := by
    rw [gramLaw, gramArray, product_normalizedIdentity]
    change Third.rt (M i * (d • 1) * M i * (d • 1)) = d^2 * hsSq (M i)
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul,
      rt_smul_real, hsSq, (hM i).eq]
    ring
  rw [he]
  exact mul_pos (sq_pos_of_pos hd)
    (lt_of_le_of_ne (hsSq_nonneg _) (Ne.symm (fun h => hMne i ((hsSq_eq_zero_iff _).mp h))))

omit [∀ l, DecidableEq (H l)] in
theorem gramLaw_pairMoment_eq_pairScore
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (X : ∀ l, Matrix (H l) (H l) ℂ) (hX : ∀ l, 0 ≤ X l) (v : B → ℝ) :
    pairMoment (gramLaw M X) v =
      RepetitionPositivePair.pairScore (∑ i, Real.exp (v i) • M i) X := by
  rw [RepetitionPositivePair.pairScore_eq_trace _ X hX]
  exact gramArray_pairMoment M (productMatrix X) v

omit [∀ l, DecidableEq (H l)] in
/-- Every finite mixture of positive-product Gram laws obeys the actual paired support bound. -/
theorem family_pairMoment_le (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (v : B → ℝ) {Q : Matrix B B ℝ} (hQ : Q ∈ family M) :
    pairMoment Q v ≤ RepetitionOperational.support
      (localTensor (∑ i, Real.exp (v i) • M i) (∑ i, Real.exp (v i) • M i)ᵀ) := by
  let c := RepetitionOperational.support
    (localTensor (∑ i, Real.exp (v i) • M i) (∑ i, Real.exp (v i) • M i)ᵀ)
  apply (convexHull_min (t := {Q : Matrix B B ℝ | pairMoment Q v ≤ c}) ?_ ?_) hQ
  · rintro Q ⟨X,hX,rfl⟩
    change pairMoment (gramLaw M X) v ≤ c
    rw [gramLaw_pairMoment_eq_pairScore M X (fun l => (hX l (Set.mem_univ _)).1) v]
    exact RepetitionPositivePair.pairScore_le_support _ X
      (fun l => (hX l (Set.mem_univ _)).2)
  · intro P hP Q hQ a b ha hb hab
    change pairMoment (a • P + b • Q) v ≤ c
    have he : pairMoment (a • P + b • Q) v =
        a * pairMoment P v + b * pairMoment Q v := by
      simp only [pairMoment, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [he]
    exact (add_le_add (mul_le_mul_of_nonneg_left hP ha)
      (mul_le_mul_of_nonneg_left hQ hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- A physical Gram law attains the true conjugate-pair moment support. -/
theorem family_pairMoment_attained [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ i, 0 ≤ M i) (v : B → ℝ) :
    ∃ Q ∈ family M, pairMoment Q v = RepetitionOperational.support
      (localTensor (∑ i, Real.exp (v i) • M i) (∑ i, Real.exp (v i) • M i)ᵀ) := by
  have hY : 0 ≤ ∑ i, Real.exp (v i) • M i :=
    sum_nonneg fun i _ => ((hM i).posSemidef.smul (Real.exp_pos (v i)).le).nonneg
  obtain ⟨X,hXpos,hXunit,hXmax⟩ := RepetitionPositivePair.positive_pair_attained _ hY
  refine ⟨gramLaw M X, gramLaw_mem_family M X (fun l _ => ⟨hXpos l,hXunit l⟩), ?_⟩
  exact (gramLaw_pairMoment_eq_pairScore M X hXpos v).trans hXmax

/-- The compact Gram family's maximum is the actual physical conjugate-pair support. -/
theorem optimalMoment_family_eq_support [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ i, 0 ≤ M i) (v : B → ℝ) :
    RepetitionPairDuality.optimalMoment (family M) v = RepetitionOperational.support
      (localTensor (∑ i, Real.exp (v i) • M i) (∑ i, Real.exp (v i) • M i)ᵀ) := by
  apply le_antisymm
  · exact RepetitionPairDuality.optimalMoment_le (family M) (family_nonempty M) v _
      (fun _ hQ => family_pairMoment_le M v hQ)
  · obtain ⟨Q,hQ,hQmax⟩ := family_pairMoment_attained M hM v
    rw [← hQmax]
    exact RepetitionPairDuality.pairMoment_le_optimalMoment (family M) (family_compact M) v hQ

/-- The complete finite physical pair optimizer, including support faces.
Only the original effects, their completeness bound, and the positive target
marginal are supplied. Compactness, coercivity, attainment and the Gram
diagonal bound are consequences, rather than hypotheses. -/
theorem exists_physical_pair_optimizer [∀ l, Nonempty (H l)]
    (M : B → Matrix (∀ l, H l) (∀ l, H l) ℂ) (hM : ∀ i, 0 ≤ M i)
    (hsum : (∑ i, M i) ≤ 1) (hMne : ∀ i, M i ≠ 0)
    (r : B → ℝ) (hr : RepetitionClassical.IsProb r) (hrpos : ∀ i, 0 < r i) :
    ∃ v : B → ℝ, ∃ Q ∈ family M,
      IsPairProb (tilted Q v) ∧
      (∀ i, ∑ j, tilted Q v i j = r i) ∧
      (tilted Q v).PosSemidef ∧
      (∀ i, (r i)^2 ≤ tilted Q v i i) ∧
      (∀ R ∈ family M, pairMoment R v ≤ 1) ∧
      RepetitionOperational.support
        (localTensor (∑ i, Real.exp (v i) • M i) (∑ i, Real.exp (v i) • M i)ᵀ) = 1 ∧
      RepetitionPairDuality.logMoment (family M) v = 0 ∧
      RepetitionPairDuality.rate (family M) r = targetScore r v ∧
      RepetitionRelativeEntropy.kl (RepetitionPairDuality.asLaw (tilted Q v))
        (RepetitionPairDuality.asLaw Q) = 2 * RepetitionPairDuality.rate (family M) r := by
  obtain ⟨v,Q,hQ,hmarg,hbound,hlog,hrate,hkl⟩ :=
    RepetitionPairDuality.exists_rate_optimizer_subprob r hr hrpos (family M)
      (family_compact M) (family_convex M)
      (fun _ hP => family_nonneg M hM hP)
      (fun _ hP => family_subnormalized M hM hsum hP)
      (fun _ hP => family_symmetric M hP)
      (family_positive_diagonal M (fun i => (hM i).posSemidef.isHermitian) hMne)
  have hμprob := tilted_isPairProb r v hr Q (family_nonneg M hM hQ) hmarg
  have hμpsd := tilted_posSemidef Q
    (family_posSemidef M (fun i => (hM i).posSemidef.isHermitian) hQ) v
  refine ⟨v,Q,hQ,hμprob,hmarg,hμpsd,
    marginal_sq_le_diagonal r hr _ hμpsd hmarg,hbound,?_,hlog,hrate,hkl⟩
  rw [← optimalMoment_family_eq_support M hM v]
  apply le_antisymm
  · exact RepetitionPairDuality.optimalMoment_le (family M) (family_nonempty M) v 1 hbound
  · have hnorm : pairMoment Q v = 1 := hμprob.2
    rw [← hnorm]
    exact RepetitionPairDuality.pairMoment_le_optimalMoment (family M) (family_compact M) v hQ

#print axioms family_posSemidef
#print axioms family_positive_diagonal
#print axioms optimalMoment_family_eq_support
#print axioms exists_physical_pair_optimizer

end Laboratories
end Extensions.RepetitionPairFamily
