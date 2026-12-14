import Extensions.HelperPair
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Rotating a helper preserves the full density matrix of the two
terminal qubits. The upper bound compares even ensembles with a
different number of outcomes. -/
namespace Extensions.Qubit
open Finset ComplexConjugate Module
open scoped InnerProductSpace
noncomputable section

variable {n m k : ℕ}

def isometry (U : Fin m → Fin n → ℂ) : Prop :=
  ∀ i j, (∑ t, conj (U t i)*U t j) = if i=j then 1 else 0

def rotate (U : Fin m → Fin n → ℂ) (X : Fin n → Row) (t : Fin m) : Row :=
  fun i => ∑ j, U t j * X j i

def compose (V : Fin k → Fin m → ℂ) (U : Fin m → Fin n → ℂ) (t : Fin k) (i : Fin n) : ℂ :=
  ∑ j, V t j*U j i

theorem preserves {U : Fin m → Fin n → ℂ} (h : isometry U) (x y : Fin n → ℂ) :
    (∑ t, conj (∑ j, U t j * x j) * (∑ j, U t j*y j)) = ∑ j, conj (x j)*y j := by
  simp only [map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have e (j : Fin n) :
      ∑ t, conj (U t j)*conj (x j)*(U t i*y i) =
        (if j=i then 1 else 0)*conj (x j)*y i := by
    rw [← h j i,sum_mul,sum_mul]
    exact sum_congr rfl fun t _ => by ring
  simp_rw [e]
  simp

theorem comp_iso {V : Fin k → Fin m → ℂ} {U : Fin m → Fin n → ℂ}
    (hv : isometry V) (hu : isometry U) : isometry (compose V U) := by
  intro i j
  exact (preserves hv (fun t => U t i) (fun t => U t j)).trans (hu i j)

theorem comp_rotate (V : Fin k → Fin m → ℂ) (U : Fin m → Fin n → ℂ)
    (X : Fin n → Row) : rotate (compose V U) X = rotate V (rotate U X) := by
  funext t i
  simp only [rotate,compose,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def gram (X : Fin n → Row) (i j : Fin 4) := ∑ t, conj (X t i)*X t j
def normTotal (X : Fin n → Row) := ∑ t, mass (X t)
def cost (X : Fin n → Row) := ∑ t, ‖spin (X t)‖
def leftSpin (X : Fin n → Row) := ∑ t, spin (X t)
def rightSpin (X : Fin n → Row) := ∑ t, spin (sw (X t))
def gap (X : Fin n → Row) := max ‖leftSpin X‖ ‖rightSpin X‖

theorem gram_rotate {U : Fin m → Fin n → ℂ} (h : isometry U) (X : Fin n → Row) :
    gram (rotate U X) = gram X := by
  funext i j
  exact preserves h (fun t => X t i) (fun t => X t j)

theorem gram_diag (X : Fin n → Row) (i : Fin 4) :
    (gram X i i).re = ∑ t, Complex.normSq (X t i) := by
  unfold gram
  simp_rw [← Complex.normSq_eq_conj_mul_self]
  simp

theorem same_mass {X : Fin n → Row} {Y : Fin m → Row} (h : gram X = gram Y) :
    normTotal X = normTotal Y := by
  unfold normTotal mass
  rw [sum_comm,sum_comm (f:=fun i j => Complex.normSq (Y i j))]
  simp_rw [← gram_diag,h]

theorem same_left {X : Fin n → Row} {Y : Fin m → Row} (h : gram X = gram Y) :
    leftSpin X = leftSpin Y := by
  have he (i j : Fin 4) : (∑ t, conj (X t i)*X t j) =
      ∑ t, conj (Y t i)*Y t j := congrFun (congrFun h i) j
  have er := congrArg Complex.re (congrArg₂ (· + ·) (he 0 2) (he 1 3))
  have ei := congrArg Complex.im (congrArg₂ (· + ·) (he 0 2) (he 1 3))
  simp [sum_add_distrib] at er ei
  ext i
  fin_cases i
  · simp [leftSpin,spin,sum_add_distrib,sum_sub_distrib,← gram_diag,h]
  · simpa [leftSpin,spin,sum_add_distrib,← mul_sum] using congrArg (fun t : ℝ => 2*t) er
  · simpa [leftSpin,spin,sum_add_distrib,← mul_sum] using congrArg (fun t : ℝ => 2*t) ei

theorem same_right {X : Fin n → Row} {Y : Fin m → Row} (h : gram X = gram Y) :
    rightSpin X = rightSpin Y := by
  have e : gram (sw ∘ X) = gram (sw ∘ Y) := by
    funext i j
    let a : Fin 4 → Fin 4 := ![0,2,1,3]
    have g (t : Row) (k : Fin 4) : sw t k = t (a k) := by fin_cases k <;> rfl
    simp only [gram,Function.comp_apply,g]
    exact congrFun (congrFun h (a i)) (a j)
  exact same_left e

theorem same_gap {X : Fin n → Row} {Y : Fin m → Row} (h : gram X = gram Y) :
    gap X = gap Y := by
  rw [gap,gap,same_left h,same_right h]

theorem cost_bound (X : Fin n → Row) : gap X ≤ cost X := by
  unfold gap cost leftSpin rightSpin
  refine max_le (norm_sum_le _ _) ?_
  simpa only [lengths] using norm_sum_le univ (fun i => spin (sw (X i)))

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def result (X : Fin n → Row) (v : Vec n) : Row :=
  fun i => ∑ j, v j * X j i

def quaternionTest (X : Fin n → Row) : Vec n →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := defect (result X v)
  map_add' u v := by
    have e : result X (u+v) = result X u + result X v := by
      funext i
      simp [result,add_mul,sum_add_distrib]
    rw [e]
    ext i
    fin_cases i <;> simp [defect] <;> ring
  map_smul' t v := by
    have e : result X (t • v) = (t:ℂ) • result X v := by
      funext i
      simp [result,Complex.real_smul,mul_sum,mul_assoc]
    rw [e,magic_scale]
    rfl

theorem unit_magic (X : Fin n → Row) (hn : 3 ≤ n) :
    ∃ v : Vec n, ‖v‖ = 1 ∧ spin (result X v) = 0 := by
  have h : finrank ℝ (Fin 4 → ℝ) < finrank ℝ (Vec n) := by
    rw [← finrank_mul_finrank ℝ ℂ (Vec n),Complex.finrank_real_complex]
    simp [Vec]
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=quaternionTest X) h)
  refine ⟨‖v‖⁻¹ • v,?_,defect_zero ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nv)
  · exact LinearMap.mem_ker.mp (Submodule.smul_mem _ _ hv)

theorem complete_row (v : Vec (n+1)) (h : ‖v‖ = 1) :
    ∃ U : Fin (n+1) → Fin (n+1) → ℂ, isometry U ∧ ∀ j, U 0 j = v j := by
  let f : Fin (n+1) → Vec (n+1) := fun _ => v
  have ho : Orthonormal ℂ (({0} : Set (Fin (n+1))).domRestrict f) := by
    constructor
    · exact fun _ => h
    · intro i j e
      exact False.elim (e (Subsingleton.elim i j))
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by simp [Vec]) ho
  refine ⟨fun i j => b i j,?_,fun j => ?_⟩
  · intro i j
    have e := b.sum_inner_mul_inner (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      PiLp.single_apply,map_one,one_mul] at e
    simpa [mul_comm,eq_comm] using e
  · change b 0 j = v j
    rw [hb 0 (Set.mem_singleton _)]

theorem peel (X : Fin (n+1) → Row) (hn : 3 ≤ n+1) :
    ∃ U : Fin (n+1) → Fin (n+1) → ℂ,
      isometry U ∧ spin (rotate U X 0) = 0 := by
  obtain ⟨v,hv,hm⟩ := unit_magic X hn
  obtain ⟨U,hu,h⟩ := complete_row v hv
  refine ⟨U,hu,?_⟩
  have e : rotate U X 0 = result X v := by funext i; simp [rotate,h,result]
  rw [e,hm]

/- A nonzero unnormalized row is a Bell vector up to local unitaries
exactly when its spin vanishes. Zero rows contribute nothing. -/
open scoped Classical

def exceptions (X : Fin n → Row) : ℕ :=
  ∑ t, if spin (X t) = 0 then 0 else 1

def required (X : Fin n → Row) : ℕ :=
  if ‖leftSpin X‖ = ‖rightSpin X‖ then (if leftSpin X = 0 then 0 else 1) else 2

theorem same_required {X : Fin n → Row} {Y : Fin m → Row} (h : gram X = gram Y) :
    required X = required Y := by
  rw [required,required,same_left h,same_right h]

theorem zeros {X : Fin n → Row} (h : exceptions X = 0) :
    leftSpin X = 0 ∧ rightSpin X = 0 := by
  have g : ∀ t, spin (X t) = 0 := by
    intro t
    have e : (if spin (X t) = 0 then 0 else 1 : ℕ) ≤ exceptions X :=
      single_le_sum (f:=fun i => if spin (X i) = 0 then 0 else 1)
        (fun _ _ => Nat.zero_le _) (mem_univ t)
    by_contra ht
    simp [h,ht] at e
  have g' (i) : spin (sw (X i)) = 0 := norm_eq_zero.mp (by rw [lengths,g i,norm_zero])
  simp [leftSpin,rightSpin,g,g']

theorem remove_required {X : Fin (n+1) → Row} (h : spin (X 0) = 0) :
    required (X ∘ Fin.succ) = required X := by
  have g : spin (sw (X 0)) = 0 := norm_eq_zero.mp (by rw [lengths,h,norm_zero])
  simp only [required,leftSpin,rightSpin,Fin.sum_univ_succ,Function.comp_apply,h,g,zero_add]

theorem exceptions_bound {d : ℕ} (X : Fin d → Row) : required X ≤ exceptions X := by
  induction d with
  | zero => simp [required,exceptions,leftSpin,rightSpin]
  | succ d ih =>
    have e : exceptions X = (if spin (X 0)=0 then 0 else 1)+exceptions (X ∘ Fin.succ) := by
      simp only [exceptions,Fin.sum_univ_succ,Function.comp_apply]
    rw [e]
    by_cases h : spin (X 0) = 0
    · rw [if_pos h,zero_add,← remove_required h]
      exact ih _
    rw [if_neg h]
    by_cases hz : exceptions (X ∘ Fin.succ) = 0
    · obtain ⟨hl,hr⟩ := zeros hz
      have l : leftSpin X = spin (X 0) := by
        unfold leftSpin at *
        rw [Fin.sum_univ_succ,show (∑ i : Fin d, spin (X i.succ))=0 from hl,add_zero]
      have r : rightSpin X = spin (sw (X 0)) := by
        unfold rightSpin at *
        rw [Fin.sum_univ_succ,show (∑ i : Fin d, spin (sw (X i.succ)))=0 from hr,add_zero]
      simp [required,l,r,lengths,h]
    · unfold required
      split_ifs <;> omega

theorem no_cost {X : Fin n → Row} (h : cost X = 0) : exceptions X = 0 := by
  apply sum_eq_zero
  intro i hi
  have e : ‖spin (X i)‖ ≤ cost X := single_le_sum (f:=fun t => ‖spin (X t)‖)
    (fun _ _ => norm_nonneg _) hi
  exact if_pos (norm_eq_zero.mp (le_antisymm (e.trans_eq h) (norm_nonneg _)))

def unmixed (n : ℕ) (i j : Fin n) : ℂ := if i=j then 1 else 0

theorem id_iso (n : ℕ) : isometry (unmixed n) := by
  intro i j
  simp [unmixed,eq_comm]

theorem id_action (X : Fin n → Row) : rotate (unmixed n) X = X := by
  funext t i
  simp [rotate,unmixed]

def pairIso (u v : ℂ) : Fin 2 → Fin 2 → ℂ :=
  ![![u,v], ![-conj v,conj u]]

theorem pair_iso {u v : ℂ} (h : Complex.normSq u+Complex.normSq v=1) :
    isometry (pairIso u v) := by
  have hc := congrArg Complex.ofReal h
  simp only [Complex.ofReal_add,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] at hc
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ,pairIso] <;>
    first | ring1 | (rw [← hc]; ring)

theorem solve_two (X : Fin 2 → Row) :
    ∃ U : Fin 2 → Fin 2 → ℂ, isometry U ∧ cost (rotate U X) = gap X ∧
      exceptions (rotate U X) = required X := by
  have pick : ∃ U : Fin 2 → Fin 2 → ℂ, isometry U ∧ cost (rotate U X) = gap X ∧
      (‖leftSpin X‖ = ‖rightSpin X‖ → spin (rotate U X 0) = 0) := by
    by_cases hz : ‖leftSpin X‖ = ‖rightSpin X‖
    · obtain ⟨u,v,hu,e⟩ := tied_pair (X 0) (X 1)
        (by simpa [leftSpin,rightSpin,Fin.sum_univ_succ] using hz)
      have f : rotate (pairIso u v) X 0 = mix u v (X 0) (X 1) := by
        funext j
        simp [rotate,pairIso,Fin.sum_univ_succ,mix]
      refine ⟨pairIso u v,pair_iso hu,?_,fun _ => by rw [f,e]⟩
      have g := same_left (gram_rotate (pair_iso hu) X)
      simp [leftSpin,Fin.sum_univ_succ,f,e] at g
      rw [gap,max_eq_left hz.ge]
      simp [cost,Fin.sum_univ_succ,f,e,g,leftSpin]
    obtain ⟨u,v,hu,e⟩ := optimal_pair (X 0) (X 1)
    have f : rotate (pairIso u v) X 0 = mix u v (X 0) (X 1) := by
      funext j
      simp [rotate,pairIso,Fin.sum_univ_succ,mix]
    have g : rotate (pairIso u v) X 1 = mate u v (X 0) (X 1) := by
      funext j
      simp [rotate,pairIso,Fin.sum_univ_succ,mate,mix]
    refine ⟨pairIso u v,pair_iso hu,?_,fun h => False.elim (hz h)⟩
    simpa [cost,gap,leftSpin,rightSpin,Fin.sum_univ_succ,f,g] using e
  obtain ⟨U,h,c,z⟩ := pick
  refine ⟨U,h,c,le_antisymm ?_ ?_⟩
  · by_cases hz : ‖leftSpin X‖ = ‖rightSpin X‖
    · rw [required,if_pos hz]
      by_cases hl : leftSpin X = 0
      · rw [if_pos hl,no_cost (by rw [c,gap,max_eq_left hz.ge,hl,norm_zero])]
      · rw [if_neg hl]
        simp [exceptions,Fin.sum_univ_succ,z hz]
        split <;> omega
    · rw [required,if_neg hz]
      unfold exceptions
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
      split_ifs <;> omega
  · rw [← same_required (gram_rotate h X)]
    exact exceptions_bound _

def liftBlock (U : Fin n → Fin n → ℂ) : Fin (n+1) → Fin (n+1) → ℂ :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (U i))

theorem lifted_iso {U : Fin n → Fin n → ℂ} (h : isometry U) :
    isometry (liftBlock U) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Fin.sum_univ_succ,liftBlock,h _ _]
  exact Ne.symm (Fin.succ_ne_zero _)

theorem lifted_cost {X : Fin (n+1) → Row} (h : spin (X 0) = 0)
    (U : Fin n → Fin n → ℂ) :
    cost (rotate (liftBlock U) X) = cost (rotate U (X ∘ Fin.succ)) ∧
      exceptions (rotate (liftBlock U) X) = exceptions (rotate U (X ∘ Fin.succ)) := by
  have he : rotate (liftBlock U) X 0 = X 0 := by
    funext j
    simp [rotate,Fin.sum_univ_succ,liftBlock]
  have hf (i : Fin n) : rotate (liftBlock U) X i.succ = rotate U (X ∘ Fin.succ) i := by
    funext j
    simp [rotate,Fin.sum_univ_succ,liftBlock]
  simp only [cost,exceptions,Fin.sum_univ_succ,he,h,norm_zero,zero_add,if_true,hf,and_self]

theorem remove_zero {X : Fin (n+1) → Row} (h : spin (X 0) = 0) :
    gap (X ∘ Fin.succ) = gap X := by
  have g : spin (sw (X 0)) = 0 := norm_eq_zero.mp (by rw [lengths,h,norm_zero])
  simp only [gap,leftSpin,rightSpin,Fin.sum_univ_succ,Function.comp_apply,h,g,zero_add]

/-- A square isometry is a projective helper measurement. It needs
no additional outcomes, irrespective of the rank of the state. -/
theorem optimal_basis {d : ℕ} (X : Fin d → Row) :
    ∃ U : Fin d → Fin d → ℂ, isometry U ∧ cost (rotate U X) = gap X ∧
      exceptions (rotate U X) = required X := by
  induction d with
  | zero =>
    exact ⟨unmixed 0,id_iso _,by simp [cost,gap,exceptions,required,leftSpin,rightSpin]⟩
  | succ d ih =>
    match d with
    | 0 => exact ⟨unmixed 1,id_iso _,by
        rw [id_action]
        simp [cost,gap,exceptions,required,leftSpin,rightSpin,lengths]⟩
    | 1 => exact solve_two X
    | d+2 =>
      obtain ⟨V,hv,h0⟩ := peel X (by omega)
      obtain ⟨W,hw,he,hex⟩ := ih (rotate V X ∘ Fin.succ)
      refine ⟨compose (liftBlock W) V,comp_iso (lifted_iso hw) hv,?_⟩
      have hb := lifted_cost h0 W
      rw [comp_rotate,hb.1,he,remove_zero h0,same_gap (gram_rotate hv X),
        hb.2,hex,remove_required h0,same_required (gram_rotate hv X)]
      exact ⟨rfl,rfl⟩

/-- Sum of twice the smaller Schmidt weight, with the branch
probabilities included in the input amplitudes. -/
def bellYield (X : Fin n → Row) := ∑ t, (mass (X t) - ‖spin (X t)‖)

theorem yield_eq (X : Fin n → Row) : bellYield X = normTotal X - cost X := by
  simp only [bellYield,normTotal,cost,sum_sub_distrib]

def optimum (X : Fin n → Row) : ℝ :=
  min (normTotal X - ‖leftSpin X‖) (normTotal X - ‖rightSpin X‖)

theorem optimum_eq (X : Fin n → Row) : optimum X = normTotal X - gap X := by
  unfold optimum gap
  rcases le_total ‖leftSpin X‖ ‖rightSpin X‖ with h|h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
  · rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]

theorem bell_bound {X : Fin n → Row} {Y : Fin m → Row} (h : gram Y = gram X) :
    bellYield Y ≤ optimum X := by
  rw [yield_eq, optimum_eq,same_mass h, ← same_gap h]
  exact sub_le_sub_left (cost_bound _) _

theorem bell_basis (X : Fin n → Row) :
    ∃ U : Fin n → Fin n → ℂ, isometry U ∧ gram (rotate U X) = gram X ∧
      bellYield (rotate U X) = optimum X := by
  obtain ⟨U,h,e,_⟩ := optimal_basis X
  refine ⟨U,h,gram_rotate h X,?_⟩
  rw [yield_eq, optimum_eq,same_mass (gram_rotate h X),e]

/-- Pollock--Wang--Chitambar equality for arbitrary finite helper dimension,
over all finite complex ensembles of the same two-qubit state. -/
theorem bell_assistance (X : Fin n → Row) :
    IsGreatest {p | ∃ (m : ℕ) (Y : Fin m → Row), gram Y = gram X ∧ bellYield Y = p}
      (optimum X) := by
  obtain ⟨U,_,h,e⟩ := bell_basis X
  exact ⟨⟨n,rotate U X,h,e⟩,by rintro _ ⟨m,Y,f,rfl⟩; exact bell_bound f⟩

/-- The projective protocol also minimizes the number of positive
outcomes that are not already Bell. This lower bound does not require
the comparison ensembles to be optimal. -/
theorem sharp_count (X : Fin n → Row) :
    (∃ U : Fin n → Fin n → ℂ, isometry U ∧ gram (rotate U X) = gram X ∧
      bellYield (rotate U X) = optimum X ∧ exceptions (rotate U X) = required X) ∧
    IsLeast {k | ∃ (m : ℕ) (Y : Fin m → Row), gram Y = gram X ∧ exceptions Y = k}
      (required X) := by
  obtain ⟨U,h,e,f⟩ := optimal_basis X
  have g := gram_rotate h X
  refine ⟨⟨U,h,g,?_,f⟩,⟨n,rotate U X,g,f⟩,?_⟩
  · rw [yield_eq,optimum_eq,same_mass g,e]
  · rintro _ ⟨m,Y,s,rfl⟩
    rw [← same_required s]
    exact exceptions_bound _

end
end Extensions.Qubit
