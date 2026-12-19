import Extensions.RepetitionRate
import Extensions.WernerQuantum

/-!
# Actual Werner scores in the laboratory repetition model

The coordinate maps below identify the two-laboratory product-coordinate model
used by `WernerQuantum` with the dependent-function laboratory coordinates used
by the general repetition theorem. The local vectors remain arbitrary complex
vectors. The two-column optimum is transported as a physical attained optimum,
not supplied as an abstract numerical premise.
-/

noncomputable section

namespace Extensions.RepetitionWernerBridge

open Matrix Finset RepetitionGram RepetitionMarginal RepetitionOperational
open RepetitionPrefactor RepetitionTensorPower RepetitionPurification RepetitionRate
open scoped Classical MatrixOrder ComplexOrder Kronecker

section BipartiteCoordinates

variable {A : Type} [Fintype A]

/-- The literal bipartite matrix, with its two laboratories indexed by `Fin 2`. -/
def embed (M : Matrix (A × A) (A × A) ℂ) :
    Matrix (Fin 2 → A) (Fin 2 → A) ℂ :=
  M.submatrix (finTwoArrowEquiv A) (finTwoArrowEquiv A)

omit [Fintype A] in
theorem embed_nonneg (M : Matrix (A × A) (A × A) ℂ) (hM : 0 ≤ M) :
    0 ≤ embed M := (hM.posSemidef.submatrix _).nonneg

omit [Fintype A] in
theorem embed_transpose (M : Matrix (A × A) (A × A) ℂ) :
    (embed M)ᵀ = embed Mᵀ := rfl

/-- The physical product-vector expectation is unchanged by the coordinate map. -/
theorem qform_embed (M : Matrix (A × A) (A × A) ℂ)
    (x : Fin 2 → A → ℂ) :
    qform (embed M) (productVector x) =
      WernerQuantum.expectation (fun p : A × A => x 0 p.1 * x 1 p.2) M := by
  have hp : productVector x =
      (fun p : A × A => x 0 p.1 * x 1 p.2) ∘ finTwoArrowEquiv A := by
    ext a
    simp only [productVector, Fin.prod_univ_two]
    rfl
  rw [hp, embed]
  exact RepetitionFiniteAssembly.qform_submatrix_equiv (finTwoArrowEquiv A) M
    (fun p : A × A => x 0 p.1 * x 1 p.2)

end BipartiteCoordinates

section WernerCoordinates

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- The reshaped two-column vector has exactly the same squared Hilbert norm. -/
theorem vecSq_matrix (X : Matrix D D ℂ) :
    vecSq (fun p : D × D => X p.1 p.2) = WernerQuantum.normSq X := by
  simp only [vecSq, WernerQuantum.normSq, Fintype.sum_prod_type]

/-- All pure two-column product scores agree under the actual coordinate map. -/
theorem productScores_embed_twoColumn (A B : ℝ) :
    RepetitionOperational.productScores
      (embed (WernerQuantum.twoColumnScore (D := D) A B)) =
        WernerQuantum.productScores (D := D) A B := by
  ext r
  constructor
  · rintro ⟨x, hx, hr⟩
    let X : Matrix D D ℂ := fun i j => x 0 (i, j)
    let Y : Matrix D D ℂ := fun i j => x 1 (i, j)
    refine ⟨X, Y, ?_, ?_, ?_⟩
    · exact (vecSq_matrix X).symm.trans (hx 0)
    · exact (vecSq_matrix Y).symm.trans (hx 1)
    · rw [qform_embed] at hr
      exact hr
  · rintro ⟨X, Y, hX, hY, hr⟩
    let x : Fin 2 → D × D → ℂ :=
      ![(fun p => X p.1 p.2), (fun p => Y p.1 p.2)]
    refine ⟨x, ?_, ?_⟩
    · intro l
      fin_cases l
      · exact (vecSq_matrix X).trans hX
      · exact (vecSq_matrix Y).trans hY
    · rw [qform_embed]
      exact hr

omit [Fintype D] [DecidableEq D] in
/-- Taking two copies and grouping within the laboratories gives exactly the
physical column tensor from the finite Werner calculation. -/
theorem copies_embed_two (M : Matrix (D × D) (D × D) ℂ) :
    copies (K := Fin 2) (embed M) =
      (embed (WernerQuantum.columnTensor M M)).submatrix
        (Equiv.piCongrRight (fun _ : Fin 2 => finTwoArrowEquiv D))
        (Equiv.piCongrRight (fun _ : Fin 2 => finTwoArrowEquiv D)) := by
  ext x y
  simp only [copies, Fin.prod_univ_two, embed, Matrix.submatrix_apply,
    WernerQuantum.columnTensor, Matrix.kronecker_apply,
    WernerQuantum.groupColumns, finTwoArrowEquiv_apply]
  rfl

omit [DecidableEq D] in
theorem support_copies_embed_two (M : Matrix (D × D) (D × D) ℂ) :
    support (copies (K := Fin 2) (embed M)) =
      support (embed (WernerQuantum.columnTensor M M)) := by
  rw [copies_embed_two, support_reindex]

end WernerCoordinates

section Attainment

variable {L : Type} [Fintype L] [DecidableEq L]
  {H : L → Type} [∀ l, Fintype (H l)]

/-- Reindexing each whole laboratory register preserves the actual set of pure
product scores, including the attaining vectors. -/
theorem productScores_reindex_subset {G : L → Type} [∀ l, Fintype (G l)]
    (e : ∀ l, G l ≃ H l) (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    productScores (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)) ⊆
      productScores Y := by
  rintro r ⟨x, hx, hr⟩
  let z : ∀ l, H l → ℂ := fun l a => x l ((e l).symm a)
  refine ⟨z, ?_, ?_⟩
  · intro l
    exact ((e l).symm.sum_comp (fun a => ‖x l a‖ ^ 2)).trans (hx l)
  · have hp : productVector x = (productVector z) ∘ Equiv.piCongrRight e := by
      ext a
      change (∏ l, x l (a l)) = ∏ l, x l ((e l).symm (e l (a l)))
      simp only [Equiv.symm_apply_apply]
    rw [hp] at hr
    have hq := RepetitionFiniteAssembly.qform_submatrix_equiv
      (Equiv.piCongrRight e) Y (productVector z)
    exact hq.symm.trans hr

theorem productScores_reindex {G : L → Type} [∀ l, Fintype (G l)]
    (e : ∀ l, G l ≃ H l) (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ) :
    productScores (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)) =
      productScores Y := by
  apply Set.Subset.antisymm (productScores_reindex_subset e Y)
  have h := productScores_reindex_subset (fun l => (e l).symm)
    (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e))
  have he : (Y.submatrix (Equiv.piCongrRight e) (Equiv.piCongrRight e)).submatrix
      (Equiv.piCongrRight (fun l => (e l).symm))
      (Equiv.piCongrRight (fun l => (e l).symm)) = Y := by
    ext a b
    change Y (fun l => e l ((e l).symm (a l)))
      (fun l => e l ((e l).symm (b l))) = Y a b
    simp only [Equiv.apply_symm_apply]
  rwa [he] at h

/-- Tensoring two actual normalized local vector families multiplies their
scores under the actual laboratory tensor product. -/
theorem productScores_localTensor_mul {G : L → Type} [∀ l, Fintype (G l)]
    (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (Z : Matrix (∀ l, G l) (∀ l, G l) ℂ) (hY : Y.IsHermitian)
    {a b : ℝ} (ha : a ∈ productScores Y) (hb : b ∈ productScores Z) :
    a * b ∈ productScores (localTensor Y Z) := by
  obtain ⟨x, hx, he⟩ := ha
  obtain ⟨y, hy, hf⟩ := hb
  refine ⟨fun l p => x l p.1 * y l p.2, ?_, ?_⟩
  · intro l
    rw [vecSq_tensorVector, hx, hy, mul_one]
  · rw [productVector_tensor_score Y Z hY, he, hf]

/-- Regrouping disjoint copy blocks preserves all actual product scores. -/
theorem productScores_copies_add (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (m n : ℕ) :
    productScores (copies (K := Fin (m + n)) Y) =
      productScores (localTensor (copies (K := Fin m) Y) (copies (K := Fin n) Y)) := by
  have h := congrArg productScores (copies_equiv
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) Y)
  rw [productScores_reindex] at h
  rw [← h, copies_sum, productScores_reindex]

/-- A physical attaining pair input gives a physical attaining value at every
even length by independent pairs inside each laboratory. -/
theorem productScores_even (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    (hY : 0 ≤ Y) {b : ℝ} (hb : b ∈ productScores (copies (K := Fin 2) Y))
    (n : ℕ) : b ^ n ∈ productScores (copies (K := Fin (2 * n)) Y) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, pow_zero]
    refine ⟨fun _ _ => 1, ?_, ?_⟩
    · intro l
      simp [vecSq]
    · simp [qform, copies, productVector, Matrix.mulVec, dotProduct]
  | succ n ih =>
    have h := productScores_localTensor_mul
      (copies (K := Fin (2 * n)) Y) (copies (K := Fin 2) Y)
      (copies_nonneg Y hY).posSemidef.isHermitian ih hb
    simpa only [← productScores_copies_add, Nat.mul_succ, pow_succ] using h

/-- A physical greatest product score identifies the totalized support whenever
the attained value is nonnegative. -/
theorem support_eq_of_isGreatest (Y : Matrix (∀ l, H l) (∀ l, H l) ℂ)
    {v : ℝ} (hv : 0 ≤ v) (h : IsGreatest (productScores Y) v) : support Y = v := by
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    rintro r (rfl | hr)
    · exact hv
    · exact h.2 hr
  · exact le_csSup ((productScores_bddAbove Y).insert 0) (Or.inr h.1)

end Attainment

section TwoCopyValues

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The exact two-column value transported to the general laboratory support. -/
theorem support_twoColumn (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : 2 ≤ Fintype.card D) :
    support (embed (WernerQuantum.twoColumnScore (D := D) A B)) =
      max (A ^ 2) (A ^ 2 - 2 * A * B / (Fintype.card D : ℝ) + B ^ 2) := by
  apply support_eq_of_isGreatest _ ((sq_nonneg A).trans (le_max_left _ _))
  rw [productScores_embed_twoColumn]
  exact WernerQuantum.twoColumn_optimum A B hA hB hd

/-- The one-column positive tilted score, in the same actual laboratory basis
as the general repetition theorem. -/
def tilted (u : ℝ) : Matrix (Fin 2 → D) (Fin 2 → D) ℂ :=
  embed (WernerQuantum.oneColumnScore ((1 + Real.exp u) / 2) ((Real.exp u - 1) / 2))

/-- The one-column antisymmetric projector in laboratory coordinates. -/
def antisymmetric : Matrix (Fin 2 → D) (Fin 2 → D) ℂ :=
  embed (WernerQuantum.antisymmetricProjector (D := D))

theorem tilted_nonneg (u : ℝ) : 0 ≤ tilted (D := D) u := by
  apply embed_nonneg
  rw [WernerQuantum.oneColumnScore_tilted]
  exact (WernerQuantum.symmetricProjector_posSemidef.add
    (WernerQuantum.antisymmetricProjector_posSemidef.smul (Real.exp_nonneg u))).nonneg

theorem antisymmetric_nonneg : 0 ≤ antisymmetric (D := D) :=
  embed_nonneg _ WernerQuantum.antisymmetricProjector_posSemidef.nonneg

omit [Fintype D] in
theorem swap_transpose :
    (WernerQuantum.permutationMatrix (Prod.swap : D × D → D × D))ᵀ =
      WernerQuantum.permutationMatrix Prod.swap := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [WernerQuantum.permutationMatrix, Matrix.transpose_apply,
    Prod.mk.injEq, and_comm, eq_comm]

omit [Fintype D] in
theorem antisymmetric_transpose : (antisymmetric (D := D))ᵀ = antisymmetric := by
  rw [antisymmetric, embed_transpose]
  congr 1
  simp only [WernerQuantum.antisymmetricProjector, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one, swap_transpose]

omit [Fintype D] in
theorem tilted_transpose (u : ℝ) : (tilted (D := D) u)ᵀ = tilted u := by
  rw [tilted, embed_transpose]
  congr 1
  simp only [WernerQuantum.oneColumnScore, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, swap_transpose]

end TwoCopyValues

end Extensions.RepetitionWernerBridge
