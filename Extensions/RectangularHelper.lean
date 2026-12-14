import Extensions.SchmidtEntropy

/-! Unequal terminal alphabets for the intrinsic finite helper optimum.

Actual local isometries embed the two terminal spaces in their disjoint sum.
Entropy and the full finite score set are preserved. The reverse direction
uses zero support of the average density and treats zero-weight branches
separately. The graph objective is defined on the original rectangular table.

Mathematical and technical work: ChatGPT. Research direction and orchestration:
Willy Nilsson.
-/

namespace Extensions.RectangularHelper
open Finset Matrix ComplexConjugate StarEntropy SchmidtEntropy HelperMeasurement
open scoped Matrix
noncomputable section

/-- The original rectangle inside the common padded alphabet. -/
def cell {A B : Type*} (e : A × B) : (A ⊕ B) × (A ⊕ B) :=
  (Sum.inl e.1, Sum.inr e.2)

/-- Extend a rectangular coefficient table by zero. -/
def pad {A B R : Type*} [Zero R] (v : A × B → R) : (A ⊕ B) × (A ⊕ B) → R
  | (Sum.inl a, Sum.inr b) => v (a, b)
  | _ => 0

/-- Restriction to the original terminal rectangle. -/
def restrict {A B R : Type*} (v : (A ⊕ B) × (A ⊕ B) → R) : A × B → R :=
  fun e => v (cell e)

theorem restrict_pad {A B R : Type*} [Zero R] (v : A × B → R) :
    restrict (pad v) = v := rfl

theorem sum_pad {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (v : A × B → R) : (∑ e, pad v e) = ∑ e, v e := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, pad]

theorem mass_pad {A B : Type*} [Fintype A] [Fintype B] (u : A × B → ℂ) :
    (∑ e, Complex.normSq (pad u e)) = ∑ e, Complex.normSq (u e) := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, pad]

section LocalIsometries

/-- The actual coefficient rule for independent local linear operators. -/
def localAction {A B C D : Type*} [Fintype A] [Fintype B]
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) (u : A × B → ℂ) : C × D → ℂ :=
  fun e => (L * coefficient u * Rᵀ) e.1 e.2

theorem coefficient_localAction {A B C D : Type*} [Fintype A] [Fintype B]
    (L : Matrix C A ℂ) (R : Matrix D B ℂ) (u : A × B → ℂ) :
    coefficient (localAction L R u) = L * coefficient u * Rᵀ := rfl

/-- A local isometry on the second terminal cancels under partial trace. -/
theorem density_localAction {A B C D : Type*} [Fintype A] [Fintype B]
    [Fintype D] [DecidableEq B] (L : Matrix C A ℂ) {R : Matrix D B ℂ}
    (hr : ortho R) (u : A × B → ℂ) :
    density (localAction L R u) = L * density u * Lᴴ := by
  have rr : Rᵀ * (Rᵀ)ᴴ = 1 := by
    ext i j
    have g := congrArg (starRingEnd ℂ) (hr i j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply, Complex.star_def, map_sum, map_mul] using g
  unfold density
  rw [coefficient_localAction, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = L * (coefficient u * (Rᵀ * (Rᵀ)ᴴ) * (coefficient u)ᴴ) * Lᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [rr, Matrix.mul_one]

/-- Intrinsic reduced-density entropy is unchanged by actual finite local
isometries. Neither normalized input nor supplied Schmidt data is required. -/
theorem entropy_localAction {A B C D : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {L : Matrix C A ℂ} {R : Matrix D B ℂ} (hl : ortho L) (hr : ortho R)
    (u : A × B → ℂ) : entanglementEntropy (localAction L R u) = entanglementEntropy u := by
  unfold entanglementEntropy
  rw [density_localAction L hr u, Matrix.mul_assoc, spectral_entropy_mul_comm,
    Matrix.mul_assoc, ortho_gram hl, Matrix.mul_one]

def leftEmbedding (A B : Type*) [DecidableEq A] [DecidableEq B] :
    Matrix (A ⊕ B) A ℂ := fun d a => if d = Sum.inl a then 1 else 0

def rightEmbedding (A B : Type*) [DecidableEq A] [DecidableEq B] :
    Matrix (A ⊕ B) B ℂ := fun d b => if d = Sum.inr b then 1 else 0

theorem left_isometry (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] : ortho (leftEmbedding A B) := by
  intro i j
  simp [leftEmbedding, mul_ite, eq_comm]

theorem right_isometry (A B : Type*) [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] : ortho (rightEmbedding A B) := by
  intro i j
  simp [rightEmbedding, mul_ite, eq_comm]

theorem padding_localAction {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (u : A × B → ℂ) :
    pad u = localAction (leftEmbedding A B) (rightEmbedding A B) u := by
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [pad, localAction, leftEmbedding, rightEmbedding, coefficient,
      Matrix.mul_apply, Matrix.transpose_apply, ite_mul, mul_ite]

theorem entropy_pad {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (u : A × B → ℂ) :
    entanglementEntropy (pad u) = entanglementEntropy u := by
  rw [padding_localAction]
  exact entropy_localAction (left_isometry A B) (right_isometry A B) u

end LocalIsometries

section Purification
variable {A B H Z : Type*} [Fintype A] [Fintype B] [Fintype H] [Fintype Z]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

/-- Local padding acts on the terminals; the actual helper is unchanged. -/
def padSource (ψ : A × B → H → ℂ) : (A ⊕ B) × (A ⊕ B) → H → ℂ :=
  fun e h => pad (fun f => ψ f h) e

omit [Fintype A] [Fintype B] [Fintype Z] [DecidableEq A] [DecidableEq B]
  [DecidableEq H] in
theorem branch_padding (K : Z → H → ℂ) (ψ : A × B → H → ℂ) (z : Z) :
    branch K (padSource ψ) z = pad (branch K ψ z) := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [branch, padSource, pad]

omit [Fintype A] [Fintype B] [Fintype Z] [DecidableEq H] in
theorem purifies_padding {p : A × B → ℝ} {ψ : A × B → H → ℂ}
    (h : PurificationTransport.Purifies p ψ) :
    PurificationTransport.Purifies (pad p) (padSource ψ) := by
  have he (e f : A × B) : (∑ a, ψ e a * conj (ψ f a)) =
      if e = f then (p e : ℂ) else 0 := by
    simpa [PurificationTransport.Purifies, reduced, Matrix.diagonal_apply] using
      congrFun (congrFun h e) f
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [reduced, padSource, pad, Matrix.diagonal_apply, he]

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq H] in
theorem ensemble_padding {p : A × B → ℝ} {v : Z → A × B → ℂ}
    (h : DiagonalEnsemble p v) : DiagonalEnsemble (pad p) (fun z => pad (v z)) := by
  have he (e f : A × B) : (∑ z, conj (v z e) * v z f) =
      if e = f then (p e : ℂ) else 0 := h e f
  rintro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pad, he]

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq H] in
theorem ensemble_restriction {p : A × B → ℝ} {v : Z → (A ⊕ B) × (A ⊕ B) → ℂ}
    (h : DiagonalEnsemble (pad p) v) : DiagonalEnsemble p (fun z => restrict (v z)) := by
  intro e f
  simpa [restrict, cell, pad, Prod.ext_iff] using h (cell e) (cell f)

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq H] in
/-- Positive-weight padded branches have no components outside the original
rectangle. Zero-weight vectors are deliberately not constrained here. -/
theorem occupied_branch {p : A × B → ℝ} {w : Z → ℝ}
    {u : Z → (A ⊕ B) × (A ⊕ B) → ℂ}
    (h : DiagonalEnsemble (pad p) (amplitude w u)) {z : Z} (hz : 0 < w z) :
    pad (restrict (u z)) = u z := by
  have hsqrt : (Real.sqrt (w z) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hz).ne'
  have zero (e : (A ⊕ B) × (A ⊕ B)) (he : pad p e = 0) : u z e = 0 := by
    have hh := HelperMeasurement.zero_support h he z
    exact (mul_eq_zero.mp hh).resolve_left hsqrt
  ext e
  rcases e with ⟨a | b, c | d⟩
  · exact (zero _ rfl).symm
  · rfl
  · exact (zero _ rfl).symm
  · exact (zero _ rfl).symm

end Purification

section Graph
variable {A B : Type} [Fintype A] [Fintype B]

/-- Stable subsets of the actual occupied rectangular cells. -/
def stable (p : A × B → ℝ) (s : Set (A × B)) : Prop :=
  (∀ e ∈ s, p e ≠ 0) ∧ ∀ e ∈ s, ∀ f ∈ s, e.1 = f.1 ∨ e.2 = f.2

def indicators (p : A × B → ℝ) : Set (A × B → ℝ) :=
  {u | ∃ s, stable p s ∧ u = s.indicator (fun _ => 1)}

def packing (p : A × B → ℝ) := convexHull ℝ (indicators p)

/-- The stable-set graph-entropy objective on the original rectangle. -/
def costs (p : A × B → ℝ) : Set ℝ :=
  {r | ∃ u ∈ packing p, (∀ e, p e ≠ 0 → 0 < u e) ∧ r = ent p u}

omit [Fintype A] [Fintype B] in
theorem stable_padding {p : A × B → ℝ} {s : Set (A × B)} (h : stable p s) :
    StarGraph.stable (pad p) (cell '' s) := by
  constructor
  · rintro _ ⟨e, he, rfl⟩
    exact h.1 e he
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    rcases h.2 e he f hf with same | same
    · exact Or.inl (congrArg Sum.inl same)
    · exact Or.inr (congrArg Sum.inr same)

omit [Fintype A] [Fintype B] in
theorem stable_restriction {p : A × B → ℝ} {s : Set ((A ⊕ B) × (A ⊕ B))}
    (h : StarGraph.stable (pad p) s) : stable p (cell ⁻¹' s) := by
  constructor
  · intro e he
    exact h.1 (cell e) he
  · intro e he f hf
    rcases h.2 (cell e) he (cell f) hf with same | same
    · exact Or.inl (Sum.inl.inj same)
    · exact Or.inr (Sum.inr.inj same)

omit [Fintype A] [Fintype B] in
private theorem indicator_padding (s : Set (A × B)) :
    pad (s.indicator (fun _ => (1 : ℝ))) =
      (cell '' s).indicator (fun _ => (1 : ℝ)) := by
  classical
  ext ⟨a, b⟩
  cases a <;> cases b <;>
    simp [pad, cell, Set.indicator, Set.mem_image, Prod.exists]

omit [Fintype A] [Fintype B] in
private theorem indicator_restriction (s : Set ((A ⊕ B) × (A ⊕ B))) :
    restrict (s.indicator (fun _ => (1 : ℝ))) =
      (cell ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
  classical
  ext e
  simp [restrict, Set.indicator]

def padLinear : (A × B → ℝ) →ₗ[ℝ] ((A ⊕ B) × (A ⊕ B) → ℝ) where
  toFun := pad
  map_add' u v := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [pad]
  map_smul' c u := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [pad]

def restrictLinear : (((A ⊕ B) × (A ⊕ B)) → ℝ) →ₗ[ℝ] (A × B → ℝ) where
  toFun := restrict
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype A] [Fintype B] in
theorem packing_padding {p u : A × B → ℝ} (h : u ∈ packing p) :
    pad u ∈ StarGraph.packing (pad p) := by
  have generators : (padLinear (A := A) (B := B)) '' indicators p ⊆
      StarGraph.indicators (pad p) := by
    rintro _ ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨cell '' s, stable_padding hs, indicator_padding s⟩
  apply convexHull_mono generators
  rw [← padLinear.image_convexHull]
  exact ⟨u, h, rfl⟩

omit [Fintype A] [Fintype B] in
theorem packing_restriction {p : A × B → ℝ} {u : (A ⊕ B) × (A ⊕ B) → ℝ}
    (h : u ∈ StarGraph.packing (pad p)) : restrict u ∈ packing p := by
  have generators : (restrictLinear (A := A) (B := B)) '' StarGraph.indicators (pad p) ⊆
      indicators p := by
    rintro _ ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨cell ⁻¹' s, stable_restriction hs, indicator_restriction s⟩
  apply convexHull_mono generators
  rw [← restrictLinear.image_convexHull]
  exact ⟨u, h, rfl⟩

theorem ent_restriction (p : A × B → ℝ) (u : (A ⊕ B) × (A ⊕ B) → ℝ) :
    ent (pad p) u = ent p (restrict u) := by
  simp [ent, Fintype.sum_prod_type, Fintype.sum_sum_type, pad, restrict, cell]

/-- Padding preserves the entire graph-cost set on the actual occupied
cells, not merely the value of one selected objective. -/
theorem costs_padding (p : A × B → ℝ) : StarGraph.costs (pad p) = costs p := by
  ext r
  constructor
  · rintro ⟨u, hu, positive, value⟩
    refine ⟨restrict u, packing_restriction hu, ?_, value.trans (ent_restriction p u)⟩
    intro e he
    exact positive (cell e) he
  · rintro ⟨u, hu, positive, value⟩
    refine ⟨pad u, packing_padding hu, ?_, ?_⟩
    · rintro ⟨a | b, c | d⟩ he
      · simp [pad] at he
      · exact positive (a, d) he
      · simp [pad] at he
      · simp [pad] at he
    · exact value.trans (by simpa only [restrict_pad] using (ent_restriction p (pad u)).symm)

end Graph

section Scores
variable {A B H : Type} [Fintype A] [Fintype B] [Fintype H]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

/-- Intrinsic entropy scores of actual normalized rectangular branch
vectors realized by complete instruments on the given finite helper. -/
def stateScores (ψ : A × B → H → ℂ) : Set ℝ :=
  {r | ∃ (Z : Type) (_ : Fintype Z) (w : Z → ℝ) (u : Z → A × B → ℂ),
    (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    (∀ z, (∑ e, Complex.normSq (u z e)) = 1) ∧
    PurificationTransport.RealizesFrom ψ (amplitude w u) ∧
    (∑ z, w z * entanglementEntropy (u z)) = r}

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B]
  [DecidableEq H] in
private theorem amplitude_padding {Z : Type} (w : Z → ℝ) (u : Z → A × B → ℂ) :
    amplitude w (fun z => pad (u z)) = fun z => pad (amplitude w u z) := by
  funext z ⟨a, b⟩
  cases a <;> cases b <;> simp [amplitude, pad]

omit [Fintype A] [Fintype B] [Fintype H] [DecidableEq A] [DecidableEq B]
  [DecidableEq H] in
private theorem pad_nonnegative {p : A × B → ℝ} (h : ∀ e, 0 ≤ p e) :
    ∀ e, 0 ≤ pad p e := by
  rintro ⟨a | b, c | d⟩ <;> simp [pad, h]

/-- Actual local padding preserves the complete finite helper score set.
The reverse direction removes unsupported coordinates from each occupied
branch, while replacing zero-weight branches by a normalized product state. -/
theorem state_scores_padding [Nonempty A] [Nonempty B]
    {p : A × B → ℝ} (hp : ∀ e, 0 ≤ p e) {ψ : A × B → H → ℂ}
    (h : PurificationTransport.Purifies p ψ) :
    stateScores ψ = SchmidtEntropy.stateScores (padSource ψ) := by
  classical
  have hpp := pad_nonnegative hp
  have hψ := purifies_padding h
  ext r
  constructor
  · rintro ⟨Z, iz, w, u, hw, one, unit, realizes, value⟩
    have ensemble := (PurificationTransport.realizes_iff hp h _).mp realizes
    refine ⟨Z, iz, w, (fun z => pad (u z)), hw, one, ?_, ?_, ?_⟩
    · intro z
      exact (mass_pad (u z)).trans (unit z)
    · apply (PurificationTransport.realizes_iff hpp hψ _).mpr
      simpa only [amplitude_padding] using ensemble_padding ensemble
    · simpa only [entropy_pad] using value
  · rintro ⟨Z, iz, w, u, hw, one, unit, realizes, value⟩
    have ensemble := (PurificationTransport.realizes_iff hpp hψ _).mp realizes
    let e₀ : A × B := (Classical.choice inferInstance, Classical.choice inferInstance)
    let fallback : A × B → ℂ := fun e => if e = e₀ then 1 else 0
    have fallback_unit : (∑ e, Complex.normSq (fallback e)) = 1 := by
      simp only [fallback]
      simp_rw [apply_ite Complex.normSq]
      simp
    let v : Z → A × B → ℂ := fun z => if w z = 0 then fallback else restrict (u z)
    have occupied (z : Z) (hz : w z ≠ 0) : pad (restrict (u z)) = u z :=
      occupied_branch ensemble (lt_of_le_of_ne (hw z) (Ne.symm hz))
    have unitv (z : Z) : (∑ e, Complex.normSq (v z e)) = 1 := by
      by_cases hz : w z = 0
      · simpa only [v, if_pos hz] using fallback_unit
      · have g := unit z
        rw [← occupied z hz, mass_pad] at g
        simpa only [v, if_neg hz] using g
    have amplitudes : amplitude w v = fun z => restrict (amplitude w u z) := by
      funext z e
      by_cases hz : w z = 0 <;> simp [v, hz, amplitude, restrict]
    refine ⟨Z, iz, w, v, hw, one, unitv, ?_, ?_⟩
    · apply (PurificationTransport.realizes_iff hp h _).mpr
      rw [amplitudes]
      exact ensemble_restriction ensemble
    · calc
        (∑ z, w z * entanglementEntropy (v z)) =
            ∑ z, w z * entanglementEntropy (u z) := by
          apply sum_congr rfl
          intro z _
          by_cases hz : w z = 0
          · simp [hz]
          · have vv : v z = restrict (u z) := by simp only [v, if_neg hz]
            rw [vv, ← entropy_pad (restrict (u z)), occupied z hz]
        _ = r := value

/-- The attained intrinsic finite helper optimum for unequal terminal
alphabets equals the graph entropy on the original rectangular support.
All state vectors, helper realizations and reduced-density entropies are
actual objects; no Schmidt decomposition is a premise. -/
theorem graph_entropy_assistance [Nonempty A] [Nonempty B] {p : A × B → ℝ}
    (hp : ∀ e, 0 ≤ p e) (one : (∑ e, p e) = 1)
    {ψ : A × B → H → ℂ} (h : PurificationTransport.Purifies p ψ) :
    ∃ r, IsGreatest (stateScores ψ) r ∧ IsLeast (costs p) r := by
  obtain ⟨r, greatest, least⟩ := SchmidtEntropy.graph_entropy_assistance
    (pad_nonnegative hp) ((sum_pad p).trans one) (purifies_padding h)
  rw [← state_scores_padding hp h] at greatest
  rw [costs_padding] at least
  exact ⟨r, greatest, least⟩

end Scores

end
end Extensions.RectangularHelper
