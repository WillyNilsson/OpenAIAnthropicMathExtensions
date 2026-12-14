import Extensions.StarGraph
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A concrete helper-only measurement for every finite ensemble of a
diagonal state. The helper starts in the canonical purification. Its
Kraus operators are scalar-output bras, with explicit null outcomes on
zero-probability coordinates so completeness holds on the entire input
space. Neither full support nor strictly positive outcome weights is
assumed. This closes the physical realization gap for the finite
Schmidt-form ensemble scores used by `StarFactor.diagonal_assistance`.
It does not formalize arbitrary-purification equivalence or asymptotics. -/
namespace Extensions.HelperMeasurement
open Finset ComplexConjugate StarEntropy
open scoped ComplexOrder Matrix
noncomputable section

variable {E Z : Type*} [Fintype E] [DecidableEq E] [Fintype Z]

/-- Completeness of scalar-output Kraus operators, on the full helper
space: the sum of their positive effects is the identity. -/
def Complete (K : Z → E → ℂ) : Prop :=
  ∀ e f, (∑ z, conj (K z e) * K z f) = if e=f then 1 else 0

/-- Only the helper index is contracted. The other index is untouched. -/
def branch {A : Type*} (K : Z → E → ℂ) (ψ : A → E → ℂ) (z : Z) (a : A) :=
  ∑ e, ψ a e * K z e

/-- Coefficients of ∑ e, sqrt(p e) |e⟩ |e⟩. -/
def purification (p : E → ℝ) (a e : E) : ℂ :=
  if a=e then (Real.sqrt (p a) : ℂ) else 0

def amplitude (w : Z → ℝ) (u : Z → E → ℂ) (z : Z) (e : E) : ℂ :=
  (Real.sqrt (w z) : ℂ) * u z e

/-- A subnormalized finite ensemble has the given diagonal density. -/
def DiagonalEnsemble (p : E → ℝ) (v : Z → E → ℂ) : Prop :=
  ∀ e f, (∑ z, conj (v z e) * v z f) = if e=f then (p e : ℂ) else 0

omit [Fintype Z] in
theorem purification_branch (p : E → ℝ) (K : Z → E → ℂ) (z : Z) (e : E) :
    branch K (purification p) z e = (Real.sqrt (p e) : ℂ) * K z e := by
  simp [branch,purification,ite_mul]

theorem purification_mass {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (one : (∑ e, p e) = 1) :
    (∑ a, ∑ e, Complex.normSq (purification p a e)) = 1 := by
  simp only [purification]
  simp_rw [apply_ite Complex.normSq,Complex.normSq_ofReal,Complex.normSq_zero]
  simp only [sum_ite_eq,mem_univ,if_true]
  simpa only [Real.mul_self_sqrt (hp _)] using one

/-- Tracing out the helper register. -/
def reduced {A : Type*} (ψ : A → E → ℂ) : Matrix A A ℂ :=
  Matrix.of fun a b => ∑ e, ψ a e * conj (ψ b e)

theorem purification_reduced {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) :
    reduced (purification p) = Matrix.diagonal (fun e => (p e : ℂ)) := by
  ext a b
  by_cases ab : a=b
  · subst b
    simp [reduced,purification,ite_mul,
      ← Complex.ofReal_mul,Real.mul_self_sqrt (hp a)]
  · simp [reduced,purification,ite_mul,ab,Ne.symm ab]

omit [Fintype E] [DecidableEq E] [Fintype Z] in
theorem amplitude_pair {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z)
    (u : Z → E → ℂ) (z : Z) (e f : E) :
    conj (amplitude w u z e) * amplitude w u z f =
      (w z : ℂ) * (conj (u z e) * u z f) := by
  have sq : (Real.sqrt (w z) : ℂ) * (Real.sqrt (w z) : ℂ) = (w z : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hw z)]
  simp only [amplitude,map_mul,Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (w z) : ℂ) * (Real.sqrt (w z) : ℂ)) *
          (conj (u z e) * u z f) := by ring
    _ = _ := by rw [sq]

omit [Fintype E] in
theorem diagonal_mass {p : E → ℝ} {v : Z → E → ℂ}
    (hv : DiagonalEnsemble p v) (e : E) :
    (∑ z, Complex.normSq (v z e)) = p e := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  simpa using hv e e

omit [Fintype E] in
theorem zero_support {p : E → ℝ} {v : Z → E → ℂ}
    (hv : DiagonalEnsemble p v) {e : E} (he : p e = 0) (z : Z) : v z e = 0 := by
  have h := single_le_sum (s:=univ) (f:=fun a => Complex.normSq (v a e))
    (fun a _ => Complex.normSq_nonneg _) (mem_univ z)
  rw [diagonal_mass hv,he] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))

/-- An explicit scalar Kraus coefficient. Auxiliary outcomes complete
the identity on the kernel of the source state and have probability zero. -/
def kraus (p : E → ℝ) (v : Z → E → ℂ) : Z ⊕ E → E → ℂ
  | Sum.inl z, e => v z e / (Real.sqrt (p e) : ℂ)
  | Sum.inr a, e => if p a = 0 ∧ a=e then 1 else 0

theorem kraus_complete {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {v : Z → E → ℂ} (hv : DiagonalEnsemble p v) : Complete (kraus p v) := by
  intro e f
  rw [Fintype.sum_sum_type]
  have left : (∑ z, conj (kraus p v (Sum.inl z) e) * kraus p v (Sum.inl z) f) =
      (if e=f then (p e : ℂ) else 0) /
        ((Real.sqrt (p e) : ℂ) * (Real.sqrt (p f) : ℂ)) := by
    simp only [kraus,map_div₀,Complex.conj_ofReal,div_mul_div_comm,← sum_div]
    rw [hv e f]
  have right : (∑ a, conj (kraus p v (Sum.inr a) e) * kraus p v (Sum.inr a) f) =
      if p e = 0 ∧ e=f then 1 else 0 := by
    rw [sum_eq_single e]
    · by_cases pe : p e = 0 <;> by_cases ef : e=f <;> simp [kraus,pe,ef]
    · intro a _ ha
      simp [kraus,ha]
    · simp
  rw [left,right]
  by_cases same : e=f
  · subst f
    rw [if_pos rfl,← Complex.ofReal_mul,Real.mul_self_sqrt (hp e)]
    by_cases pe : p e = 0
    · simp [pe]
    · have ne : (p e : ℂ) ≠ 0 := by exact_mod_cast pe
      rw [div_self ne]
      simp [pe]
  · rw [if_neg same,zero_div,zero_add]
    simp [same]

theorem kraus_branch {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {v : Z → E → ℂ} (hv : DiagonalEnsemble p v) (z : Z) (e : E) :
    branch (kraus p v) (purification p) (Sum.inl z) e = v z e := by
  rw [purification_branch]
  by_cases pe : p e = 0
  · simp [kraus,pe,zero_support hv pe z]
  have pos : 0 < p e := lt_of_le_of_ne (hp e) (Ne.symm pe)
  have ne : (Real.sqrt (p e) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
  simp only [kraus]
  exact mul_div_cancel₀ _ ne

omit [Fintype Z] in
theorem null_branch (p : E → ℝ) (v : Z → E → ℂ) (a e : E) :
    branch (kraus p v) (purification p) (Sum.inr a) e = 0 := by
  rw [purification_branch]
  by_cases ae : a=e
  · subst a
    by_cases pe : p e = 0 <;> simp [kraus,pe]
  simp [kraus,ae]

/-- Completeness alone gives no signalling to the terminal register. -/
theorem branch_average {T : Type*} [Fintype T] {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e) {K : T → E → ℂ} (hk : Complete K) :
    DiagonalEnsemble p (branch K (purification p)) := by
  intro e f
  simp_rw [purification_branch,map_mul,Complex.conj_ofReal]
  have term (z : T) :
      ((Real.sqrt (p e) : ℂ) * conj (K z e)) * ((Real.sqrt (p f) : ℂ) * K z f) =
      ((Real.sqrt (p e) : ℂ) * (Real.sqrt (p f) : ℂ)) * (conj (K z e) * K z f) := by ring
  simp_rw [term,← mul_sum,hk e f]
  by_cases same : e=f
  · subst f
    rw [if_pos rfl,mul_one,← Complex.ofReal_mul,Real.mul_self_sqrt (hp e)]
    simp
  simp [same]

/-- Realization means an actual helper-only instrument, including its
zero-probability completion outcomes, rather than an assumed ensemble. -/
def Realizes (p : E → ℝ) (w : Z → ℝ) (u : Z → E → ℂ) : Prop :=
  ∃ K : Z ⊕ E → E → ℂ, Complete K ∧
    (∀ z e, branch K (purification p) (Sum.inl z) e = amplitude w u z e) ∧
    (∀ a e, branch K (purification p) (Sum.inr a) e = 0)

theorem realizes_iff {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (u : Z → E → ℂ) :
    Realizes p w u ↔
      ∀ e f, (∑ z, (w z : ℂ) * (conj (u z e) * u z f)) =
        if e=f then (p e : ℂ) else 0 := by
  constructor
  · rintro ⟨K,hk,good,null⟩ e f
    have h := branch_average hp hk e f
    rw [Fintype.sum_sum_type] at h
    simp_rw [good,null,amplitude_pair hw u,map_zero,zero_mul,sum_const_zero,add_zero] at h
    exact h
  · intro h
    have hv : DiagonalEnsemble p (amplitude w u) := by
      intro e f
      simpa only [amplitude_pair hw u] using h e f
    exact ⟨kraus p (amplitude w u),kraus_complete hp hv,kraus_branch hp hv,
      null_branch p (amplitude w u)⟩

/-- Positive effect associated to one scalar-output Kraus operator. -/
def effect (K : Z → E → ℂ) (z : Z) : Matrix E E ℂ :=
  Matrix.of fun e f => conj (K z e) * K z f

omit [DecidableEq E] [Fintype Z] in
theorem effect_positive (K : Z → E → ℂ) (z : Z) : (effect K z).PosSemidef := by
  let R : Matrix Unit E ℂ := fun _ e => K z e
  have h := Matrix.posSemidef_conjTranspose_mul_self R
  have eq : Rᴴ * R = effect K z := by
    ext e f
    change (∑ a : Unit, conj (R a e) * R a f) = conj (K z e) * K z f
    simp [R]
  rwa [eq] at h

omit [Fintype E] in
theorem effects_sum {K : Z → E → ℂ} (hk : Complete K) :
    (∑ z, effect K z) = (1 : Matrix E E ℂ) := by
  ext e f
  simpa [effect,Matrix.sum_apply,Matrix.one_apply] using hk e f

omit [DecidableEq E] [Fintype Z] in
theorem branch_synthesis {A : Type*} (K : Z → E → ℂ) (ψ : A → E → ℂ)
    (z : Z) (a : A) : branch K ψ z a = synthesis K (ψ a) z := by
  unfold branch synthesis
  exact sum_congr rfl fun e _ => mul_comm _ _

/-- Norm preservation for an arbitrary possibly entangled input. No
diagonal-state or Schmidt-form assumption enters instrument validity. -/
theorem total_mass {A : Type*} [Fintype A] {K : Z → E → ℂ}
    (hk : Complete K) (ψ : A → E → ℂ) :
    (∑ z, ∑ a, Complex.normSq (branch K ψ z a)) =
      ∑ a, ∑ e, Complex.normSq (ψ a e) := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  simp_rw [branch_synthesis]
  exact (show ortho K from hk).mass (ψ a)

omit [DecidableEq E] [Fintype Z] in
theorem amplitude_mass {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z)
    (u : Z → E → ℂ) (unit : ∀ z, (∑ e, Complex.normSq (u z e)) = 1) (z : Z) :
    (∑ e, Complex.normSq (amplitude w u z e)) = w z := by
  simp only [amplitude,map_mul,Complex.normSq_ofReal,Real.mul_self_sqrt (hw z)]
  rw [← mul_sum,unit z,mul_one]

section Density
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The Kraus bra acts on the helper and leaves an arbitrary ancilla intact. -/
def lifted (K : Z → E → ℂ) (z : Z) : Matrix A (A × E) ℂ :=
  Matrix.of fun a b => if a = b.1 then K z b.2 else 0

omit [DecidableEq E] [Fintype Z] in
theorem lifted_action (K : Z → E → ℂ) (ψ : A → E → ℂ) (z : Z) (a : A) :
    (lifted K z *ᵥ fun b => ψ b.1 b.2) a = branch K ψ z a := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,lifted,branch,mul_comm]

/-- The subnormalized mixed state after observing one helper outcome. -/
def postState (K : Z → E → ℂ) (ρ : Matrix (A × E) (A × E) ℂ) (z : Z) :
    Matrix A A ℂ := lifted K z * ρ * (lifted K z)ᴴ

omit [DecidableEq E] [Fintype Z] in
/-- Positivity holds with an arbitrary finite ancilla, the operational
complete-positivity condition for the helper's Kraus instrument. -/
theorem postState_positive (K : Z → E → ℂ) {ρ : Matrix (A × E) (A × E) ℂ}
    (hρ : ρ.PosSemidef) (z : Z) : (postState K ρ z).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (lifted K z)

omit [Fintype E] in
theorem lifted_complete {K : Z → E → ℂ} (hk : Complete K) :
    (∑ z, (lifted (A:=A) K z)ᴴ * lifted K z) = 1 := by
  ext ⟨a,e⟩ ⟨b,f⟩
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  by_cases ab : a=b
  · subst b
    simpa [lifted,Matrix.one_apply,ite_mul] using hk e f
  · have ba : b ≠ a := Ne.symm ab
    simp [lifted,ab,ba]

omit [DecidableEq E] [Fintype Z] in
/-- The density-matrix rule agrees with the coefficient-level branch
rule on every pure input, including inputs entangled with the ancilla. -/
theorem postState_pure (K : Z → E → ℂ) (ψ : A → E → ℂ) (z : Z) :
    postState K (Matrix.vecMulVec (fun b => ψ b.1 b.2)
      (fun b => conj (ψ b.1 b.2))) z =
      Matrix.vecMulVec (branch K ψ z) (fun a => conj (branch K ψ z a)) := by
  have inv : star (fun b : A × E => conj (ψ b.1 b.2)) =
      (fun b : A × E => ψ b.1 b.2) := by
    funext b
    change star (star (ψ b.1 b.2)) = ψ b.1 b.2
    exact star_star _
  simp only [postState,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_conjTranspose,inv]
  ext a b
  simp [Matrix.vecMulVec_apply,lifted_action]

/-- Completeness preserves total trace for every mixed input, even when
it is entangled with another finite register. -/
theorem postState_trace {K : Z → E → ℂ} (hk : Complete K)
    (ρ : Matrix (A × E) (A × E) ℂ) :
    (∑ z, (postState K ρ z).trace) = ρ.trace := by
  have cycle (z : Z) : (postState K ρ z).trace =
      ((lifted K z)ᴴ * lifted K z * ρ).trace :=
    Matrix.trace_mul_cycle _ _ _
  simp_rw [cycle]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,lifted_complete hk,Matrix.one_mul]

/-- A normalized positive input gives positive output states with total
probability one for this actual helper-only instrument. -/
theorem density_instrument {K : Z → E → ℂ} (hk : Complete K)
    {ρ : Matrix (A × E) (A × E) ℂ} (hρ : ρ.PosSemidef) (one : ρ.trace = 1) :
    (∀ z, (postState K ρ z).PosSemidef) ∧
      (∑ z, (postState K ρ z).trace) = 1 := by
  exact ⟨postState_positive K hρ, (postState_trace hk ρ).trans one⟩

theorem density_probabilities {K : Z → E → ℂ} (hk : Complete K)
    {ρ : Matrix (A × E) (A × E) ℂ} (hρ : ρ.PosSemidef) (one : ρ.trace = 1) :
    (∀ z, 0 ≤ (postState K ρ z).trace.re) ∧
      (∑ z, (postState K ρ z).trace.re) = 1 := by
  constructor
  · intro z
    exact (Complex.nonneg_iff.mp (postState_positive K hρ z).trace_nonneg).1
  · have h := congrArg Complex.re ((postState_trace hk ρ).trans one)
    simpa using h
end Density

/-- A finite diagonal ensemble is realized by a trace-preserving helper
instrument, with exactly its declared Born probabilities. Auxiliary
completion outcomes are null even when the source has zero entries. -/
theorem realize_normalized {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (one : (∑ e, p e) = 1) {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z)
    (u : Z → E → ℂ) (unit : ∀ z, (∑ e, Complex.normSq (u z e)) = 1)
    (ensemble : ∀ e f, (∑ z, (w z : ℂ) * (conj (u z e) * u z f)) =
      if e=f then (p e : ℂ) else 0) :
    ∃ K : Z ⊕ E → E → ℂ,
      Complete K ∧ (∀ z, (effect K z).PosSemidef) ∧ (∑ z, effect K z) = 1 ∧
      (∀ z e, branch K (purification p) (Sum.inl z) e = amplitude w u z e) ∧
      (∀ z, (∑ e, Complex.normSq (branch K (purification p) (Sum.inl z) e)) = w z) ∧
      (∀ a e, branch K (purification p) (Sum.inr a) e = 0) ∧
      (∑ z, ∑ e, Complex.normSq (branch K (purification p) z e)) = 1 := by
  obtain ⟨K,hk,good,null⟩ := (realizes_iff hp hw u).mpr ensemble
  refine ⟨K,hk,effect_positive K,effects_sum hk,good,?_,null,?_⟩
  · intro z
    simp_rw [good]
    exact amplitude_mass hw u unit z
  rw [total_mass hk,purification_mass hp one]

section Scores
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Finite helper instruments on the canonical diagonal purification.
The scored pure branches carry explicit Schmidt data, exactly as in
`StarMeasure.scores`; arbitrary-vector SVD existence is not assumed to
have been formalized. The helper uses scalar-output (rank at most one)
Kraus operators. Auxiliary outcomes have zero physical mass. -/
def physicalScores (p : D × D → ℝ) : Set ℝ :=
  {h | ∃ (Z K : Type) (_ : Fintype Z) (_ : Fintype K) (_ : DecidableEq K)
    (w : Z → ℝ) (L : Z → D → K → ℂ) (R : Z → D → K → ℂ) (c : Z → K → ℂ),
    (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    (∀ z, ortho (L z)) ∧ (∀ z, ortho (R z)) ∧ (∀ z, (∑ i, prob (c z) i) = 1) ∧
    Realizes p w (fun z => synthesis (joint (L z) (R z)) (c z)) ∧
    (∑ z, w z * ent (prob (c z)) (prob (c z))) = h}

theorem physical_scores_eq {p : D × D → ℝ} (hp : ∀ e, 0 ≤ p e) :
    physicalScores p = StarMeasure.scores p := by
  ext h
  constructor
  · rintro ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,realizes,score⟩
    exact ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,
      (realizes_iff hp hw _).mp realizes,score⟩
  · rintro ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,ensemble,score⟩
    exact ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,
      (realizes_iff hp hw _).mpr ensemble,score⟩

/-- The graph-price optimum is attained by a concrete helper-only
instrument on a normalized canonical purification. This closes the
measurement interpretation for the finite Schmidt-form score set. -/
theorem diagonal_assistance [Nonempty D] {p : D × D → ℝ}
    (hp : ∀ e, 0 ≤ p e) (one : (∑ e, p e) = 1) :
    ∃ h, IsGreatest (physicalScores p) h ∧ IsLeast (StarFactor.prices p) h := by
  rw [physical_scores_eq hp]
  exact StarFactor.diagonal_assistance hp one

/-- The concrete canonical-helper optimum equals the named graph entropy
on the occupied cells, with both extrema attained. The physical score
set still uses the explicit finite Schmidt data described above. -/
theorem graph_entropy_assistance [Nonempty D] {p : D × D → ℝ}
    (hp : ∀ e, 0 ≤ p e) (one : (∑ e, p e) = 1) :
    ∃ h, IsGreatest (physicalScores p) h ∧ IsLeast (StarGraph.costs p) h := by
  rw [physical_scores_eq hp]
  exact StarGraph.graph_entropy_assistance hp one
end Scores

end
end Extensions.HelperMeasurement
