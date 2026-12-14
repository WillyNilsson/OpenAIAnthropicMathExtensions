import Extensions.SchmidtRepresentation

/-! Entropy of an actual reduced density and the exact finite score bridge.
The root-multiset definition is proved equal to the real Hermitian spectral
formula. It is not a supplied number attached to a chosen Schmidt list. -/
namespace Extensions.SchmidtEntropy
open Finset Matrix ComplexConjugate StarEntropy Polynomial
open scoped ComplexOrder Matrix
noncomputable section

variable {A B K : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

def eigenTerm (z : ℂ) : ℝ := z.re * Real.log z.re

def spectralEntropy (ρ : Matrix A A ℂ) : ℝ :=
  -(ρ.charpoly.roots.map eigenTerm).sum

def coefficient (u : A × B → ℂ) : Matrix A B ℂ := Matrix.of fun a b => u (a,b)

def density (u : A × B → ℂ) : Matrix A A ℂ :=
  coefficient u * (coefficient u)ᴴ

def entanglementEntropy (u : A × B → ℂ) : ℝ := spectralEntropy (density u)

omit [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem spectral_entropy_eigenvalues {ρ : Matrix A A ℂ} (h : ρ.IsHermitian) :
    spectralEntropy ρ = ent h.eigenvalues h.eigenvalues := by
  unfold spectralEntropy ent
  rw [h.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  simp [eigenTerm,Function.comp_def]

omit [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem spectral_entropy_diagonal (p : A → ℝ) :
    spectralEntropy (Matrix.diagonal (fun a => (p a : ℂ))) = ent p p := by
  unfold spectralEntropy
  rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp [Polynomial.roots_X_sub_C,eigenTerm,ent]
  · exact Finset.prod_ne_zero_iff.mpr (fun a _ => Polynomial.X_sub_C_ne_zero _)

private theorem zero_root_sum (n : ℕ) :
    ((n • ({0} : Multiset ℂ)).map eigenTerm).sum = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih,eigenTerm]

omit [Fintype K] [DecidableEq K] in
/-- The extra roots in the rectangular characteristic-polynomial identity
are zero, so they contribute no entropy. No dimension inequality is assumed. -/
theorem spectral_entropy_mul_comm (M : Matrix A B ℂ) (N : Matrix B A ℂ) :
    spectralEntropy (M*N) = spectralEntropy (N*M) := by
  have h := congrArg (fun p : ℂ[X] => (p.roots.map eigenTerm).sum)
    (Matrix.charpoly_mul_comm' M N)
  have nz₁ := mul_ne_zero (pow_ne_zero (Fintype.card B)
    (Polynomial.X_ne_zero : (X : ℂ[X]) ≠ 0)) (M*N).charpoly_monic.ne_zero
  have nz₂ := mul_ne_zero (pow_ne_zero (Fintype.card A)
    (Polynomial.X_ne_zero : (X : ℂ[X]) ≠ 0)) (N*M).charpoly_monic.ne_zero
  rw [Polynomial.roots_mul nz₁,Polynomial.roots_mul nz₂,
    Polynomial.roots_X_pow,Polynomial.roots_X_pow,
    Multiset.map_add,Multiset.map_add,Multiset.sum_add,Multiset.sum_add,
    zero_root_sum,zero_root_sum,zero_add,zero_add] at h
  exact congrArg Neg.neg h

omit [DecidableEq A] [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem density_positive (u : A × B → ℂ) : (density u).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (coefficient u)

omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem density_reduced (u : A × B → ℂ) :
    density u = HelperMeasurement.reduced (fun a b => u (a,b)) := by
  ext a b
  simp [density,coefficient,HelperMeasurement.reduced,Matrix.mul_apply,
    Matrix.conjTranspose_apply]

omit [DecidableEq A] [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem density_trace (u : A × B → ℂ) :
    (density u).trace = ((∑ e, Complex.normSq (u e) : ℝ) : ℂ) := by
  simp [density,coefficient,Matrix.trace,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.mul_conj,
    Fintype.sum_prod_type,Complex.ofReal_sum]

omit [DecidableEq A] [DecidableEq B] [Fintype K] [DecidableEq K] in
theorem density_normalized (u : A × B → ℂ)
    (one : (∑ e, Complex.normSq (u e)) = 1) :
    (density u).PosSemidef ∧ (density u).trace = 1 := by
  refine ⟨density_positive u,?_⟩
  rw [density_trace,one,Complex.ofReal_one]

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype K] in
theorem ortho_gram {L : Matrix A K ℂ} (h : ortho L) : Lᴴ*L = 1 := by
  ext i j
  exact h i j

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem coefficient_synthesis (L : Matrix A K ℂ) (R : Matrix B K ℂ) (c : K → ℂ) :
    coefficient (synthesis (joint L R) c) = (L * Matrix.diagonal c) * Rᵀ := by
  ext a b
  change (∑ i, L a i * R b i * c i) = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  exact sum_congr rfl fun i _ => by ring

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- The actual reduced density of a Schmidt-form vector, with arbitrary
finite local spaces and an arbitrary finite Schmidt index. -/
theorem density_synthesis (L : Matrix A K ℂ) {R : Matrix B K ℂ}
    (hr : ortho R) (c : K → ℂ) :
    density (synthesis (joint L R) c) =
      (L * Matrix.diagonal (fun i => (prob c i : ℂ))) * Lᴴ := by
  have rr : Rᵀ * (Rᵀ)ᴴ = 1 := by
    ext i j
    have g := congrArg (starRingEnd ℂ) (hr i j)
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Matrix.one_apply,Complex.star_def,map_sum,map_mul] using g
  have dd : Matrix.diagonal c * (Matrix.diagonal c)ᴴ =
      Matrix.diagonal (fun i => (prob c i : ℂ)) := by
    simp [Matrix.diagonal_mul_diagonal,Complex.mul_conj,prob]
  unfold density
  rw [coefficient_synthesis,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  calc
    _ = (L * Matrix.diagonal c) * (Rᵀ * (Rᵀ)ᴴ) *
        (Matrix.diagonal c)ᴴ * Lᴴ := by simp only [Matrix.mul_assoc]
    _ = L * (Matrix.diagonal c * (Matrix.diagonal c)ᴴ) * Lᴴ := by
      rw [rr]
      simp only [Matrix.mul_one,Matrix.mul_assoc]
    _ = _ := by rw [dd]

omit [DecidableEq B] in
/-- The entropy of any supplied Schmidt representation is exactly the
spectral entropy of the actual reduced density. Zero coefficients and
unequal local/Schmidt dimensions are included. -/
theorem synthesis_entropy {L : Matrix A K ℂ} {R : Matrix B K ℂ}
    (hl : ortho L) (hr : ortho R) (c : K → ℂ) :
    entanglementEntropy (synthesis (joint L R) c) = ent (prob c) (prob c) := by
  unfold entanglementEntropy
  rw [density_synthesis L hr c,Matrix.mul_assoc,spectral_entropy_mul_comm,
    Matrix.mul_assoc,ortho_gram hl,Matrix.mul_one,spectral_entropy_diagonal]

section Scores
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]

/-- Finite intrinsic entropy scores of normalized actual bipartite vectors
realized by complete instruments on the given helper purification. -/
def stateScores (ψ : D × D → H → ℂ) : Set ℝ :=
  {h | ∃ (Z : Type) (_ : Fintype Z) (w : Z → ℝ) (u : Z → D × D → ℂ),
    (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    (∀ z, (∑ e, Complex.normSq (u z e)) = 1) ∧
    PurificationTransport.RealizesFrom ψ (HelperMeasurement.amplitude w u) ∧
    (∑ z, w z * entanglementEntropy (u z)) = h}

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] in
theorem state_scores_eq (ψ : D × D → H → ℂ) :
    stateScores ψ = PurificationTransport.physicalScores ψ := by
  ext r
  constructor
  · rintro ⟨Z,iz,w,u,hw,one,unit,realizes,score⟩
    obtain ⟨L,R,c,hl,hr,hc,hu⟩ := SchmidtRepresentation.ensemble u unit
    refine ⟨Z,D,iz,inferInstance,inferInstance,w,L,R,c,hw,one,hl,hr,hc,?_,?_⟩
    · have vectors : (fun z => synthesis (joint (L z) (R z)) (c z)) = u := funext hu
      simpa only [vectors] using realizes
    · calc
        (∑ z, w z * ent (prob (c z)) (prob (c z))) =
            ∑ z, w z * entanglementEntropy (u z) := by
          refine sum_congr rfl fun z _ => ?_
          rw [← hu z,synthesis_entropy (hl z) (hr z)]
        _ = r := score
  · rintro ⟨Z,I,iz,ii,di,w,L,R,c,hw,one,hl,hr,hc,realizes,score⟩
    refine ⟨Z,iz,w,(fun z => synthesis (joint (L z) (R z)) (c z)),
      hw,one,?_,realizes,?_⟩
    · intro z
      have mass := (ortho.joint_ok (hl z) (hr z)).mass (c z)
      exact mass.trans (hc z)
    · calc
        (∑ z, w z * entanglementEntropy (synthesis (joint (L z) (R z)) (c z))) =
            ∑ z, w z * ent (prob (c z)) (prob (c z)) := by
          refine sum_congr rfl fun z _ => ?_
          rw [synthesis_entropy (hl z) (hr z)]
        _ = r := score

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype K] [DecidableEq K] in
/-- The finite attained helper optimum now uses the intrinsic spectral
entropy of actual branch densities; no Schmidt data are premises. -/
theorem graph_entropy_assistance [Nonempty D] {p : D × D → ℝ}
    (hp : ∀ e, 0 ≤ p e) (one : (∑ e, p e) = 1)
    {ψ : D × D → H → ℂ} (h : PurificationTransport.Purifies p ψ) :
    ∃ r, IsGreatest (stateScores ψ) r ∧ IsLeast (StarGraph.costs p) r := by
  rw [state_scores_eq]
  exact PurificationTransport.graph_entropy_assistance hp one h
end Scores

end
end Extensions.SchmidtEntropy
