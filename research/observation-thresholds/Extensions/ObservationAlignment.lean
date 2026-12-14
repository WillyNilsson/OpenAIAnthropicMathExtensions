import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix Finset
open scoped Matrix Kronecker ComplexConjugate
noncomputable section
namespace Extensions.ObservationAlignment

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
/-!
A finite-dimensional calibration lemma for a pair of unknown local bases.
The same probability distribution on pairs of permutations represents
every observed diagonal and every squared Hilbert-Schmidt orbit distance.
The weights come from the unitaries, independently of the two tables.
-/

def realDiag (x : α → ℝ) : Matrix α α ℂ := diagonal (fun i => (x i : ℂ))

def sqMass (U : Matrix α α ℂ) : Matrix α α ℝ :=
  Matrix.of fun i j => Complex.normSq (U i j)

def hsSq (X : Matrix α α ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

omit [DecidableEq α] in
theorem row_conj (X : Matrix α α ℂ) (i : α) :
    (X * Xᴴ) i i = ((∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Complex.mul_conj _

theorem mass_bistochastic (U : Matrix α α ℂ) (hU : U ∈ unitary (Matrix α α ℂ)) :
    sqMass U ∈ doublyStochastic ℝ α := by
  obtain ⟨hl,hr⟩ := hU
  rw [Matrix.star_eq_conjTranspose] at hl hr
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    apply Complex.ofReal_injective
    change ((∑ j, Complex.normSq (U i j) : ℝ) : ℂ) = _
    rw [← row_conj,hr]
    simp
  · intro j
    apply Complex.ofReal_injective
    change ((∑ i, Complex.normSq (U i j) : ℝ) : ℂ) = _
    have h := congrArg (fun M : Matrix α α ℂ => M j j) hl
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self, starRingEnd_apply, Complex.ofReal_one,
      Matrix.one_apply_eq] using h

theorem transport (U : Matrix α α ℂ) (hU : U ∈ unitary (Matrix α α ℂ)) :
    ∃ w : Equiv.Perm α → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      ∀ (i : α) (f : α → ℝ),
        (∑ j, Complex.normSq (U i j) * f j) = ∑ σ, w σ * f (σ i) := by
  obtain ⟨w,hn,h1,hw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (mass_bistochastic U hU)
  refine ⟨w,hn,h1,?_⟩
  intro i f
  change (∑ j, sqMass U i j * f j) = _
  rw [← hw]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]

theorem hs_right (X U : Matrix α α ℂ) (hU : U ∈ unitary (Matrix α α ℂ)) :
    hsSq (X * U) = hsSq X := by
  have hr := hU.2
  rw [Matrix.star_eq_conjTranspose] at hr
  unfold hsSq
  apply Finset.sum_congr rfl
  intro i _
  apply Complex.ofReal_injective
  rw [← row_conj,← row_conj, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc X U, hr, Matrix.mul_one]

theorem hs_intertwine (p q : α → ℝ) (U : Matrix α α ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) :
    hsSq (realDiag p - U * realDiag q * Uᴴ) =
      ∑ i, ∑ j, Complex.normSq (U i j) * (p i - q j)^2 := by
  have hl := hU.1
  rw [Matrix.star_eq_conjTranspose] at hl
  rw [← hs_right _ U hU, sub_mul, Matrix.mul_assoc (U * realDiag q), hl, mul_one]
  unfold hsSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.sub_apply, realDiag, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm _ (U i j), ← mul_sub, ← Complex.ofReal_sub, map_mul, Complex.normSq_ofReal, sq]

abbrev LocalPerm (α β : Type) := Equiv.Perm α × Equiv.Perm β

def act (s : LocalPerm α β) (i : α × β) : α × β := (s.1 i.1, s.2 i.2)

def discrepancy (p q : α × β → ℝ) (s : LocalPerm α β) : ℝ :=
  ∑ i, (p i - q (act s i))^2

/-- A common probability law of row-column permutations for all functions,
    with no distributional restriction on the local unitaries. -/
theorem local_transport (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) (hV : V ∈ unitary (Matrix β β ℂ)) :
    ∃ w : LocalPerm α β → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧
      ∀ (i : α × β) (f : α × β → ℝ),
        (∑ j, Complex.normSq ((U ⊗ₖ V) i j) * f j) = ∑ s, w s * f (act s i) := by
  obtain ⟨a,ha,ha1,ea⟩ := transport U hU
  obtain ⟨b,hb,hb1,eb⟩ := transport V hV
  refine ⟨fun s => a s.1 * b s.2, fun _ => mul_nonneg (ha _) (hb _), ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hb1, mul_one]
    exact ha1
  · rintro ⟨i,k⟩ f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, map_mul, mul_assoc, ← Finset.mul_sum, act]
    rw [ea]
    apply Finset.sum_congr rfl
    intro σ _
    rw [eb]

theorem rotated_diagonal (r : α → ℝ) (W : Matrix α α ℂ) (i : α) :
    (W * realDiag r * Wᴴ) i i =
       ((∑ j, Complex.normSq (W i j) * r j : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [realDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.ofReal_mul,
    ← Complex.mul_conj]
  change W i j * _ * star (W i j) = W i j * star (W i j) * _
  ring

/-- Decompose every observed diagonal and every physical squared distance
    with one and the same probability distribution on local permutations. -/
theorem calibration (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) (hV : V ∈ unitary (Matrix β β ℂ)) :
    ∃ w : LocalPerm α β → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧
      (∀ (r : α × β → ℝ) (i : α × β),
        ((U ⊗ₖ V) * realDiag r * (U ⊗ₖ V)ᴴ) i i =
          ((∑ s, w s * r (act s i) : ℝ) : ℂ)) ∧
      ∀ p q : α × β → ℝ,
        hsSq (realDiag p - (U ⊗ₖ V) * realDiag q * (U ⊗ₖ V)ᴴ) =
          ∑ s, w s * discrepancy p q s := by
  obtain ⟨w,hn,h1,hw⟩ := local_transport U V hU hV
  refine ⟨w,hn,h1,?_,?_⟩
  · intro r i
    rw [rotated_diagonal, hw]
  · intro p q
    rw [hs_intertwine _ _ _ (Matrix.kronecker_mem_unitary hU hV)]
    simp_rw [discrepancy, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun s i => w s * (p i - q (act s i)) ^ 2)]
    apply Finset.sum_congr rfl
    intro i _
    exact hw i (fun j => (p i - q j)^2)

/-- Permutations that are far apart in the diagonal problem force
    at least the same squared separation in every pair of local bases. -/
theorem permutation_lower (p q : α × β → ℝ) (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) (hV : V ∈ unitary (Matrix β β ℂ))
    (d : ℝ) (hd : ∀ s, d ≤ discrepancy p q s) :
    d ≤ hsSq (realDiag p - (U ⊗ₖ V) * realDiag q * (U ⊗ₖ V)ᴴ) := by
  obtain ⟨w,hn,h1,_,he⟩ := calibration U V hU hV
  rw [he]
  calc
    d = ∑ s, w s * d := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hd s) (hn s)

def response (z r : α × β → ℝ) (s : LocalPerm α β) : ℝ :=
    ∑ i, z i * r (act s i)

def observed (z : α × β → ℝ) (X : Matrix (α × β) (α × β) ℂ) : ℝ :=
    ∑ i, z i * (X i i).re

/-- If each relabeling preserving the nominal table preserves the score,
    the error in the actual expected score is quadratic in the mismatch
    of the two nominal densities. The scored table can be different. -/
theorem quadratic_score
    (p r z : α × β → ℝ) (U : Matrix α α ℂ) (V : Matrix β β ℂ)
    (hU : U ∈ unitary (Matrix α α ℂ)) (hV : V ∈ unitary (Matrix β β ℂ))
    (d L target : ℝ) (hL : 0 ≤ L)
    (gap : ∀ i j, p i ≠ p j → d^2 ≤ (p i - p j)^2)
    (symm : ∀ s, (∀ i, p i = p (act s i)) → response z r s = target)
    (loss : ∀ s, |response z r s - target| ≤ L) :
    d^2 * |observed z ((U ⊗ₖ V) * realDiag r * (U ⊗ₖ V)ᴴ) - target| ≤
      L * hsSq (realDiag p - (U ⊗ₖ V) * realDiag p * (U ⊗ₖ V)ᴴ) := by
  obtain ⟨w,hn,h1,hdiag,he⟩ := calibration U V hU hV
  have hp (s : LocalPerm α β) :
      d^2 * |response z r s - target| ≤ L * discrepancy p p s := by
    by_cases h : ∀ i, p i = p (act s i)
    · rw [symm s h, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hL (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have hb : d^2 ≤ discrepancy p p s := by
        apply le_trans (gap i (act s i) hi)
        exact Finset.single_le_sum (f := fun j => (p j - p (act s j))^2)
          (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [mul_comm (d^2)]
      exact mul_le_mul (loss s) hb (sq_nonneg _) hL
  have ht :
      observed z ((U ⊗ₖ V) * realDiag r * (U ⊗ₖ V)ᴴ) - target =
        ∑ s, w s * (response z r s - target) := by
    simp only [observed, hdiag, Complex.ofReal_re, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h1, one_mul, response]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ht, he]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg d))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul, abs_of_nonneg (hn s), mul_left_comm (d^2), mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hp s) (hn s)


/-! Robust transmission of an oriented axis by a chain of real matrices. -/

variable {ι : Type} [Fintype ι]

def corr (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

def residual (B : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ j, ∑ i, (B i j - x i * y j)^2

/-- Abstract one-step angular estimate. If the error budget is
    below the squared input correlation, the output faces forward. -/
theorem one_angle (a b c e : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (hu : a^2 ≤ 1) (he : e < a^2)
    (hr : c^2 + a^2 - 2*a*c*b ≤ e) :
    0 < b ∧ (1-b^2)*a^2 ≤ e ∧ 1-b^2 ≤ 1-a^2+e := by
  have hp : 0 < b := by
    by_contra! h
    have hm : 2*a*c*b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hc) h
    nlinarith only [hm, sq_nonneg c, hr, he]
  have hb : (1-b^2)*a^2 ≤ e := by nlinarith only [hr,sq_nonneg (c-a*b)]
  refine ⟨hp,hb,?_⟩
  apply (mul_le_mul_iff_left₀ (pow_pos ha 2)).mp
  have he' := mul_nonneg (sub_nonneg.mpr (le_of_lt he)) (sub_nonneg.mpr hu)
  nlinarith only [he',hb]

/-- The error of a normalized matrix step is controlled by its actual
    entrywise squared distance from the prescribed rank-one map. -/
theorem step_error (x y v w : ι → ℝ) (B : Matrix ι ι ℝ) (c : ℝ)
    (hv : (∑ i, v i ^ 2) = 1) (hw : (∑ j, w j ^ 2) = 1)
    (hy : (∑ j, y j ^ 2) = 1)
    (step : Bᵀ *ᵥ v = c • w) :
    c^2+(corr v x)^2-2*(corr v x)*c*(corr w y) ≤ residual B x y := by
  have he (j : ι) :
      c * w j - corr v x * y j = ∑ i, v i * (B i j - x i * y j) := by
    have e := congrFun step j
    change (∑ i, B i j * v i) = c * w j at e
    rw [← e, corr, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ j, (c * w j - corr v x * y j)^2 := by
      calc
        _ = c^2 * (∑ j, w j ^ 2) + (corr v x)^2 * (∑ j, y j ^ 2)
              - 2*(corr v x)*c*(corr w y) := by rw [hw,hy]; ring
        _ = _ := by
          simp only [show corr w y = ∑ i, w i * y i from rfl, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [he]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun i => B i j - x i * y j)
      rw [hv, one_mul] at h
      exact h

private theorem recent (a e : ℕ → ℝ) (n K : ℕ) (β : ℝ)
    (hβ : 0 < β) (hK : 4 ≤ (K : ℝ)*β^2)
    (hinit : 1 - (a 0)^2 ≤ β/2)
    (hprev : ∀ i < n, β/2 ≤ (a i)^2 ∧
        (1 - (a (i+1))^2) * (a i)^2 ≤ e i ∧
        1 - (a (i+1))^2 ≤ 1 - (a i)^2 + e i)
    (budget : ∀ i j, i ≤ j → j ≤ n+1 → j-i ≤ K →
                   ∑ t ∈ Ico i j, e t ≤ 1-β) :
    1 - (a n)^2 + e n ≤ 1-β/2 := by
  obtain ⟨k,hkn,hspan,hreset⟩ :
      ∃ k ≤ n, n+1-k ≤ K ∧ 1-(a k)^2 ≤ β/2 := by
    by_cases hn : n < K
    · exact ⟨0,Nat.zero_le _,by omega,hinit⟩
    have hh : ∃ t ∈ Ico (n-K) n, e t ≤ β^2/4 := by
      by_contra! h
      have hl := Finset.sum_le_sum (s := Ico (n-K) n)
        (f := fun _ => β^2/4) (g := e) (fun i hi => (h i hi).le)
      rw [Finset.sum_const,Nat.card_Ico,show n-(n-K)=K by omega,nsmul_eq_mul] at hl
      have hb := budget (n-K) n (by omega) (by omega) (by omega)
      linarith
    obtain ⟨j,hj,hsmall⟩ := hh
    rw [Finset.mem_Ico] at hj
    obtain ⟨hpos,hstep,_⟩ := hprev j hj.2
    refine ⟨j+1,by omega,by omega,?_⟩
    have hpos' : 0 < a j ^ 2 := by linarith
    apply (mul_le_mul_iff_left₀ hpos').mp
    nlinarith only [hstep,hsmall,mul_nonneg hβ.le (sub_nonneg.mpr hpos)]
  have tel : ∀ i, k ≤ i → i ≤ n →
      1-(a i)^2 ≤ 1-(a k)^2 + ∑ t ∈ Ico k i, e t := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro hin
      rw [Finset.sum_Ico_succ_top hi]
      linarith only [ih (by omega), (hprev i (by omega)).2.2]
  have last := budget k (n+1) (by omega) le_rfl hspan
  rw [Finset.sum_Ico_succ_top hkn] at last
  linarith only [last,hreset,tel n hkn le_rfl]

/-- An arbitrary finite chain, with true signs absorbed into the axes.
    A budget on short consecutive intervals suffices, even if the
    global squared Frobenius error is arbitrarily large. -/
theorem oriented_chain (x v : ℕ → ι → ℝ) (B : ℕ → Matrix ι ι ℝ)
    (c : ℕ → ℝ) (N K : ℕ) (β : ℝ)
    (hβ : 0 < β) (hK : 4 ≤ (K : ℝ)*β^2)
    (hx : ∀ i ≤ N, (∑ j, (x i j)^2) = 1)
    (hv : ∀ i ≤ N, (∑ j, (v i j)^2) = 1)
    (hc : ∀ i < N, 0 ≤ c i)
    (step : ∀ i < N, (B i)ᵀ *ᵥ v i = (c i) • v (i+1))
    (hstart : 0 < corr (v 0) (x 0))
    (hinit : 1 - (corr (v 0) (x 0))^2 ≤ β/2)
    (budget : ∀ i j, i ≤ j → j ≤ N → j-i ≤ K →
         ∑ t ∈ Ico i j, residual (B t) (x t) (x (t+1)) ≤ 1-β) :
    ∀ i ≤ N, 0 < corr (v i) (x i) ∧ β/2 ≤ (corr (v i) (x i))^2 := by
  let a := fun i => corr (v i) (x i)
  let e := fun i => residual (B i) (x i) (x (i+1))
  have step_good : ∀ n < N,
      0 < a n ∧ β/2 ≤ (a n)^2 ∧
        (1 - (a (n+1))^2) * (a n)^2 ≤ e n ∧
        1 - (a (n+1))^2 ≤ 1 - (a n)^2 + e n ∧
        0 < a (n+1) ∧ β/2 ≤ (a (n+1))^2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hqa := recent a e n K β hβ hK hinit
        (fun i hi => by
          have r := ih i hi (by omega)
          exact ⟨r.2.1,r.2.2.1,r.2.2.2.1⟩)
        (fun i j hij hj hs => budget i j hij (by omega) hs)
      have hp : 0 < a n ∧ β/2 ≤ (a n)^2 := by
        cases n with
        | zero =>
          refine ⟨hstart,?_⟩
          change 1-(a 0)^2 ≤ β/2 at hinit
          have hn0 := budget 0 0 le_rfl (Nat.zero_le _) (Nat.zero_le _)
          simp at hn0
          linarith
        | succ i => exact (ih i (by omega) (by omega)).2.2.2.2
      have hu : a n ^ 2 ≤ 1 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v n) (x n)
        rw [hv n hn.le,hx n hn.le, mul_one] at h
        exact h
      have hr := step_error (x n) (x (n+1)) (v n) (v (n+1)) (B n) (c n) (hv n hn.le) (hv (n+1) hn)
        (hx (n+1) hn) (step n hn)
      have ha := one_angle (a n) (a (n+1)) (c n) (e n)
        hp.1 (hc n hn) hu (by linarith) hr
      exact ⟨hp.1,hp.2,ha.2.1,ha.2.2,ha.1,by linarith only [hqa,ha.2.2]⟩
  rintro (_|i) hi
  · have hb := budget 0 0 le_rfl (Nat.zero_le _) (Nat.zero_le _)
    simp at hb
    exact ⟨hstart,by linarith⟩
  · exact (step_good i hi).2.2.2.2

#print axioms Extensions.ObservationAlignment.row_conj
#print axioms Extensions.ObservationAlignment.mass_bistochastic
#print axioms Extensions.ObservationAlignment.transport
#print axioms Extensions.ObservationAlignment.hs_right
#print axioms Extensions.ObservationAlignment.hs_intertwine
#print axioms Extensions.ObservationAlignment.local_transport
#print axioms Extensions.ObservationAlignment.rotated_diagonal
#print axioms Extensions.ObservationAlignment.calibration
#print axioms Extensions.ObservationAlignment.permutation_lower
#print axioms Extensions.ObservationAlignment.quadratic_score
#print axioms Extensions.ObservationAlignment.one_angle
#print axioms Extensions.ObservationAlignment.step_error
#print axioms Extensions.ObservationAlignment.oriented_chain

end Extensions.ObservationAlignment
