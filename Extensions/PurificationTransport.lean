import Extensions.HelperMeasurement

/-! Finite purification-independent helper realization. The starting
state is an actual coefficient array with the specified reduced density,
and the complete instrument is constructed on its actual helper space.
No unitary equivalence of purifications is assumed. -/
namespace Extensions.PurificationTransport
open Finset ComplexConjugate HelperMeasurement
open scoped Matrix Classical
noncomputable section

variable {E H Z : Type*} [Fintype E] [DecidableEq E]
  [Fintype H] [DecidableEq H] [Fintype Z]

def Purifies (p : E → ℝ) (ψ : E → H → ℂ) : Prop :=
  reduced ψ = Matrix.diagonal (fun e => (p e : ℂ))

omit [Fintype E] [DecidableEq H] [Fintype Z] in
theorem gram {p : E → ℝ} {ψ : E → H → ℂ} (h : Purifies p ψ) (e f : E) :
    (∑ a, conj (ψ e a) * ψ f a) = if e=f then (p e : ℂ) else 0 := by
  have g := congrFun (congrFun h f) e
  by_cases ef : e=f
  · subst f
    simpa [reduced,Matrix.diagonal_apply,mul_comm] using g
  · simpa [reduced,Matrix.diagonal_apply,mul_comm,ef,Ne.symm ef] using g

omit [Fintype E] [DecidableEq H] [Fintype Z] in
theorem row_mass {p : E → ℝ} {ψ : E → H → ℂ} (h : Purifies p ψ) (e : E) :
    (∑ a, Complex.normSq (ψ e a)) = p e := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  simpa using gram h e e

omit [Fintype E] [DecidableEq H] [Fintype Z] in
theorem zero_row {p : E → ℝ} {ψ : E → H → ℂ} (h : Purifies p ψ)
    {e : E} (he : p e = 0) (a : H) : ψ e a = 0 := by
  have le := single_le_sum (s:=univ) (f:=fun a => Complex.normSq (ψ e a))
    (fun a _ => Complex.normSq_nonneg _) (mem_univ a)
  rw [row_mass h,he] at le
  exact Complex.normSq_eq_zero.mp (le_antisymm le (Complex.normSq_nonneg _))

def normalizer (p : E → ℝ) (ψ : E → H → ℂ) : Matrix H E ℂ :=
  fun a e => ψ e a / (Real.sqrt (p e) : ℂ)

def support (p : E → ℝ) : Matrix E E ℂ :=
  Matrix.diagonal fun e => if p e=0 then 0 else 1

omit [Fintype E] [DecidableEq H] [Fintype Z] in
theorem normalizer_gram {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) :
    (normalizer p ψ)ᴴ * normalizer p ψ = support p := by
  ext e f
  change (∑ a, conj (ψ e a / (Real.sqrt (p e) : ℂ)) *
    (ψ f a / (Real.sqrt (p f) : ℂ))) = support p e f
  simp only [map_div₀,Complex.conj_ofReal,div_mul_div_comm,← sum_div,gram h]
  by_cases ef : e=f
  · subst f
    rw [if_pos rfl,← Complex.ofReal_mul,Real.mul_self_sqrt (hp e)]
    by_cases pe : p e=0
    · simp [support,pe]
    · simp [support,pe,show (p e : ℂ) ≠ 0 by exact_mod_cast pe]
  · simp [support,ef]

omit [Fintype H] [DecidableEq H] [Fintype Z] in
theorem normalizer_support (p : E → ℝ) (ψ : E → H → ℂ) :
    normalizer p ψ * support p = normalizer p ψ := by
  ext a e
  rw [support,Matrix.mul_diagonal]
  by_cases pe : p e=0 <;> simp [normalizer,pe]

def projection (p : E → ℝ) (ψ : E → H → ℂ) : Matrix H H ℂ :=
  normalizer p ψ * (normalizer p ψ)ᴴ

omit [DecidableEq E] [Fintype H] [DecidableEq H] [Fintype Z] in
theorem projection_self_adjoint (p : E → ℝ) (ψ : E → H → ℂ) :
    (projection p ψ)ᴴ = projection p ψ := by
  simp [projection,Matrix.conjTranspose_mul]

omit [DecidableEq H] [Fintype Z] in
theorem projection_idempotent {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) :
    projection p ψ * projection p ψ = projection p ψ := by
  unfold projection
  calc
    _ = normalizer p ψ * ((normalizer p ψ)ᴴ * normalizer p ψ) *
        (normalizer p ψ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [normalizer_gram hp h,normalizer_support]

omit [DecidableEq H] [Fintype Z] in
theorem projection_action {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) :
    projection p ψ * normalizer p ψ = normalizer p ψ := by
  rw [projection,Matrix.mul_assoc,normalizer_gram hp h,normalizer_support]

omit [Fintype E] [DecidableEq H] [Fintype Z] in
theorem normalizer_source {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) (e : E) (a : H) :
    (Real.sqrt (p e) : ℂ) * normalizer p ψ a e = ψ e a := by
  by_cases pe : p e=0
  · simp [normalizer,pe,zero_row h pe a]
  have pos : 0 < p e := lt_of_le_of_ne (hp e) (Ne.symm pe)
  have nz : (Real.sqrt (p e) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
  exact mul_div_cancel₀ _ nz

def transport (p : E → ℝ) (ψ : E → H → ℂ) (K : Z → E → ℂ) : Z ⊕ H → H → ℂ
  | Sum.inl z, a => ((Matrix.of K) * (normalizer p ψ)ᴴ) z a
  | Sum.inr b, a => (1-projection p ψ) b a

theorem transport_complete {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) {K : Z → E → ℂ} (hk : Complete K) :
    Complete (transport p ψ K) := by
  have kk : (Matrix.of K)ᴴ * (Matrix.of K) = (1 : Matrix E E ℂ) := by
    ext e f
    exact hk e f
  have left : ((Matrix.of K) * (normalizer p ψ)ᴴ)ᴴ * ((Matrix.of K) * (normalizer p ψ)ᴴ) =
      projection p ψ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.of K)ᴴ (Matrix.of K),kk,Matrix.one_mul]
    rfl
  have right : (1-projection p ψ)ᴴ * (1-projection p ψ) =
      (1-projection p ψ : Matrix H H ℂ) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,projection_self_adjoint]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      projection_idempotent hp h,sub_self,sub_zero]
  intro a b
  rw [Fintype.sum_sum_type]
  change (((Matrix.of K) * (normalizer p ψ)ᴴ)ᴴ * ((Matrix.of K) * (normalizer p ψ)ᴴ)) a b +
    (((1-projection p ψ)ᴴ * (1-projection p ψ) : Matrix H H ℂ)) a b = (1 : Matrix H H ℂ) a b
  rw [left,right]
  simp

omit [Fintype Z] in
theorem transport_branch {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) (K : Z → E → ℂ) (z : Z) (e : E) :
    branch (transport p ψ K) ψ (Sum.inl z) e =
      (Real.sqrt (p e) : ℂ) * K z e := by
  have entry (f : E) : (∑ a, ψ e a * conj (normalizer p ψ a f)) =
      if e=f then (Real.sqrt (p e) : ℂ) else 0 := by
    have g := congrFun (congrFun (normalizer_gram hp h) f) e
    have swap : (∑ a, normalizer p ψ a e * conj (normalizer p ψ a f)) =
        support p f e := by simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm] using g
    have factor : (∑ a, ψ e a * conj (normalizer p ψ a f)) =
        (Real.sqrt (p e) : ℂ) * (∑ a, normalizer p ψ a e * conj (normalizer p ψ a f)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      calc
        _ = ((Real.sqrt (p e) : ℂ) * normalizer p ψ a e) *
            conj (normalizer p ψ a f) :=
          congrArg (fun x => x * conj (normalizer p ψ a f))
            (normalizer_source hp h e a).symm
        _ = _ := by ring
    rw [factor,swap]
    by_cases ef : e=f
    · subst f
      by_cases pe : p e=0 <;> simp [support,pe]
    · simp [support,ef,Ne.symm ef]
  unfold branch
  simp only [transport,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def,mul_sum]
  rw [sum_comm]
  have comm (f : E) : (∑ a, ψ e a * (K z f * conj (normalizer p ψ a f))) =
      K z f * (∑ a, ψ e a * conj (normalizer p ψ a f)) := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp_rw [comm,entry]
  simp [mul_comm]

omit [Fintype Z] in
theorem transport_null {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) (K : Z → E → ℂ) (a : H) (e : E) :
    branch (transport p ψ K) ψ (Sum.inr a) e = 0 := by
  have action : (1-projection p ψ) * normalizer p ψ = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,projection_action hp h,sub_self]
  have entry := congrFun (congrFun action a) e
  unfold branch
  simp only [transport]
  calc
    _ = (Real.sqrt (p e) : ℂ) *
      (∑ b, (1-projection p ψ) a b * normalizer p ψ b e) := by
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        calc
          _ = ((Real.sqrt (p e) : ℂ) * normalizer p ψ b e) *
              (1-projection p ψ) a b :=
            congrArg (fun x => x * (1-projection p ψ) a b)
              (normalizer_source hp h e b).symm
          _ = _ := by ring
    _ = 0 := by rw [show (∑ b, (1-projection p ψ) a b * normalizer p ψ b e) = 0 from entry,mul_zero]

/-- Every finite ensemble of the specified diagonal reduced state is
produced by a complete instrument on this purification's own helper
space. Two explicit sets of auxiliary outcomes have zero physical mass. -/
theorem realize_ensemble {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) {v : Z → E → ℂ}
    (hv : DiagonalEnsemble p v) :
    ∃ K : (Z ⊕ E) ⊕ H → H → ℂ, Complete K ∧
      (∀ z e, branch K ψ (Sum.inl (Sum.inl z)) e = v z e) ∧
      (∀ a e, branch K ψ (Sum.inl (Sum.inr a)) e = 0) ∧
      (∀ a e, branch K ψ (Sum.inr a) e = 0) := by
  refine ⟨transport p ψ (kraus p v),transport_complete hp h (kraus_complete hp hv),?_,?_,?_⟩
  · intro z e
    exact (transport_branch hp h (kraus p v) (Sum.inl z) e).trans
      ((purification_branch p (kraus p v) (Sum.inl z) e).symm.trans
        (kraus_branch hp hv z e))
  · intro a e
    exact (transport_branch hp h (kraus p v) (Sum.inr a) e).trans
      ((purification_branch p (kraus p v) (Sum.inr a) e).symm.trans
        (null_branch p v a e))
  · exact transport_null hp h _

omit [Fintype E] in
theorem branch_average {p : E → ℝ} {ψ : E → H → ℂ} (h : Purifies p ψ)
    {K : Z → H → ℂ} (hk : Complete K) :
    DiagonalEnsemble p (branch K ψ) := by
  intro e f
  have iso : StarEntropy.ortho K := hk
  have g := iso.constant.pair (ψ e) (ψ f)
  simp only [Complex.ofReal_one,one_mul] at g
  simp_rw [branch_synthesis]
  exact g.trans (gram h e f)

/-- The arbitrary-purification version of the earlier canonical
realization predicate. The whole target vector, not just its norm, is
specified for each outcome. -/
def RealizesFrom (ψ : E → H → ℂ) (v : Z → E → ℂ) : Prop :=
  ∃ K : (Z ⊕ E) ⊕ H → H → ℂ, Complete K ∧
    (∀ z e, branch K ψ (Sum.inl (Sum.inl z)) e = v z e) ∧
    (∀ a e, branch K ψ (Sum.inl (Sum.inr a)) e = 0) ∧
    (∀ a e, branch K ψ (Sum.inr a) e = 0)

theorem realizes_iff {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : E → H → ℂ} (h : Purifies p ψ) (v : Z → E → ℂ) :
    RealizesFrom ψ v ↔ DiagonalEnsemble p v := by
  constructor
  · rintro ⟨K,hk,good,null₁,null₂⟩ e f
    have g := branch_average h hk e f
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at g
    simpa only [good,null₁,null₂,map_zero,zero_mul,sum_const_zero,add_zero] using g
  · exact realize_ensemble hp h

omit [DecidableEq H] [Fintype Z] in
theorem purification_mass {p : E → ℝ} {ψ : E → H → ℂ} (h : Purifies p ψ)
    (one : (∑ e, p e) = 1) : (∑ e, ∑ a, Complex.normSq (ψ e a)) = 1 := by
  simp_rw [row_mass h]
  exact one

theorem realize_normalized {p : E → ℝ} (hp : ∀ e, 0 ≤ p e)
    (one : (∑ e, p e) = 1) {ψ : E → H → ℂ} (h : Purifies p ψ)
    {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (u : Z → E → ℂ)
    (unit : ∀ z, (∑ e, Complex.normSq (u z e)) = 1)
    (ensemble : ∀ e f, (∑ z, (w z : ℂ) * (conj (u z e) * u z f)) =
      if e=f then (p e : ℂ) else 0) :
    ∃ K : (Z ⊕ E) ⊕ H → H → ℂ, Complete K ∧
      (∀ z e, branch K ψ (Sum.inl (Sum.inl z)) e = amplitude w u z e) ∧
      (∀ z, (∑ e, Complex.normSq (branch K ψ (Sum.inl (Sum.inl z)) e)) = w z) ∧
      (∀ a e, branch K ψ (Sum.inl (Sum.inr a)) e = 0) ∧
      (∀ a e, branch K ψ (Sum.inr a) e = 0) ∧
      (∑ z, ∑ e, Complex.normSq (branch K ψ z e)) = 1 := by
  have hv : DiagonalEnsemble p (amplitude w u) := by
    intro e f
    simpa only [amplitude_pair hw u] using ensemble e f
  obtain ⟨K,hk,good,null₁,null₂⟩ := realize_ensemble hp h hv
  refine ⟨K,hk,good,?_,null₁,null₂,?_⟩
  · intro z
    simp_rw [good]
    exact amplitude_mass hw u unit z
  · rw [total_mass hk,purification_mass h one]

section Scores
open StarEntropy
variable {D : Type} [Fintype D] [DecidableEq D]

/-- Physical entropy scores for an actual finite purification. This
retains the explicitly supplied finite Schmidt data used by the existing
score theorem; only the canonical-purification restriction is removed. -/
def physicalScores (ψ : D × D → H → ℂ) : Set ℝ :=
  {h | ∃ (Z K : Type) (_ : Fintype Z) (_ : Fintype K) (_ : DecidableEq K)
    (w : Z → ℝ) (L : Z → D → K → ℂ) (R : Z → D → K → ℂ) (c : Z → K → ℂ),
    (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
    (∀ z, ortho (L z)) ∧ (∀ z, ortho (R z)) ∧ (∀ z, (∑ i, prob (c z) i) = 1) ∧
    RealizesFrom ψ (amplitude w (fun z => synthesis (joint (L z) (R z)) (c z))) ∧
    (∑ z, w z * ent (prob (c z)) (prob (c z))) = h}

omit [Fintype E] [DecidableEq E] [Fintype Z] in
theorem physical_scores_eq {p : D × D → ℝ} (hp : ∀ e, 0 ≤ p e)
    {ψ : D × D → H → ℂ} (h : Purifies p ψ) :
    physicalScores ψ = StarMeasure.scores p := by
  ext r
  constructor
  · rintro ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,realizes,score⟩
    have v := (realizes_iff hp h _).mp realizes
    refine ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,?_,score⟩
    intro e f
    simpa only [amplitude_pair hw] using v e f
  · rintro ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,ensemble,score⟩
    refine ⟨Z,K,iz,ik,dk,w,L,R,c,hw,one,hl,hr,hc,?_,score⟩
    apply (realizes_iff hp h _).mpr
    intro e f
    simpa only [amplitude_pair hw] using ensemble e f

omit [Fintype E] [DecidableEq E] [Fintype Z] in
/-- The finite physical optimum is independent of the chosen finite
purification of the diagonal state, with its graph-entropy value attained. -/
theorem graph_entropy_assistance [Nonempty D] {p : D × D → ℝ}
    (hp : ∀ e, 0 ≤ p e) (one : (∑ e, p e) = 1)
    {ψ : D × D → H → ℂ} (h : Purifies p ψ) :
    ∃ r, IsGreatest (physicalScores ψ) r ∧ IsLeast (StarGraph.costs p) r := by
  rw [physical_scores_eq hp h]
  exact StarGraph.graph_entropy_assistance hp one
end Scores

end
end Extensions.PurificationTransport
