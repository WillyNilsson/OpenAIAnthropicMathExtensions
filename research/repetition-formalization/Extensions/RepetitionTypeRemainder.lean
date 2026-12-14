import Extensions.RepetitionCountLocal
import Extensions.RepetitionCountTilt
import Extensions.RepetitionCountUniform

/-!
# Uniform bounded relative-entropy remainder for actual pair comparisons

Every local probability bound below is applied to the literal finite pair law.
Only a bounded number of singleton columns is used, and the final law is the
actual permutation average mixed equally with a faithful iid comparison.
-/
noncomputable section
namespace Extensions.RepetitionTypeRemainder
open Finset RepetitionClassical RepetitionCountLaw RepetitionCountTilt
  RepetitionCountUniform RepetitionEntropyRemainder RepetitionCountStirling
  RepetitionRelativeEntropy
open scoped Classical
set_option maxHeartbeats 400000

def lowerConstant (c η T F s δ B : ℝ) : ℝ :=
  Real.log 4 + F*|Real.log δ| + F*B + s + (2/(c*η))*(T+s*F^2)

def lowerQuadratic (c η : ℝ) : ℝ := 6/(c*η)

theorem lowerConstant_nonneg (c η T F s δ B : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hs : 0 ≤ s) (hB : 0 ≤ B) : 0 ≤ lowerConstant c η T F s δ B := by
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold lowerConstant
  positivity

theorem comparison_log_lower (c η T F N E s n score B δ p q : ℝ) (f : ℕ)
    (hc : 0 < c) (hη : 0 < η) (hN : 1 ≤ N) (hn : 0 < n)
    (hn3 : n ≤ 3*N) (hf : (f:ℝ) ≤ F) (hE : 0 ≤ E) (hs : 0 ≤ s)
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hlower : (1/2:ℝ)*Real.exp (-(E+T*N+s*(f:ℝ)^2)/(c*N*η/2) -
      (s-1)/2*Real.log n-s)*δ^f ≤ p)
    (hcomp : Real.exp (-score-(f:ℝ)*B)*p/2 ≤ q) :
    -score-(s-1)/2*Real.log n-lowerConstant c η T F s δ B -
      lowerQuadratic c η*(E/n) ≤ Real.log q := by
  let D := Real.exp (-score-(f:ℝ)*B)*
    ((1/2:ℝ)*Real.exp (-(E+T*N+s*(f:ℝ)^2)/(c*N*η/2) -(s-1)/2*Real.log n-s)*δ^f)/2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDq : D ≤ q := by
    apply le_trans _ hcomp
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le) (by norm_num)
  have he : D = Real.exp (-score-(f:ℝ)*B)*
      Real.exp (-(E+T*N+s*(f:ℝ)^2)/(c*N*η/2) -(s-1)/2*Real.log n-s)*δ^f/4 := by
    dsimp only [D]
    ring
  have hlogD : Real.log D = -score-(f:ℝ)*B -
      (E+T*N+s*(f:ℝ)^2)/(c*N*η/2) -(s-1)/2*Real.log n-s +
      (f:ℝ)*Real.log δ-Real.log 4 := by
    rw [he, Real.log_div (ne_of_gt (by positivity)) (by norm_num),
      Real.log_mul (ne_of_gt (by positivity)) (pow_ne_zero _ (ne_of_gt hδ)),
      Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, Real.log_pow]
    ring
  have hlog := Real.log_le_log hD hDq
  rw [hlogD] at hlog
  have hquad := exponent_uniform c η T F N f E s n hc hη hN hn hn3
    (Nat.cast_nonneg _) hf hE hs
  have hlogδ := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log δ)) (Nat.cast_nonneg f)
  have habs := mul_le_mul_of_nonneg_right hf (abs_nonneg (Real.log δ))
  have hBf := mul_le_mul_of_nonneg_right hf hB
  dsimp only [lowerConstant,lowerQuadratic]
  nlinarith

variable {A P S : Type*} [Fintype A] [Fintype P] [Fintype S]
 

omit [Fintype P] [Fintype S] in
theorem countCoordinate_interior {n : ℕ} (r : A → ℝ)
    (k : Counts (A := A) n) (c η : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hrlo : ∀ a, η ≤ r a) (hn : 0 < n)
    (hE : countDistance r k < (interiorRadius c η)^2*(n:ℝ)^2) :
    ∀ a, (η/2)*(n:ℝ) ≤ k.1 a := by
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hep : 0 < interiorRadius c η := by unfold interiorRadius; positivity
  have hroot : Real.sqrt (countDistance r k) < interiorRadius c η*(n:ℝ) := by
    apply (Real.sqrt_lt' (mul_pos hep hnp)).mpr
    simpa only [mul_pow] using hE
  have hce := mul_le_mul_of_nonneg_right hc1 hη.le
  have heps : interiorRadius c η ≤ η/2 := by dsimp only [interiorRadius]; nlinarith
  have hepsn := mul_le_mul_of_nonneg_right heps hnp.le
  intro a
  have hdev : |(k.1 a:ℝ)-(n:ℝ)*r a| ≤ Real.sqrt (countDistance r k) := by
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (fun b _ => sq_nonneg ((k.1 b:ℝ)-(n:ℝ)*r b)) (mem_univ a)
  have hlo := (abs_le.mp hdev).1
  have hrn := mul_le_mul_of_nonneg_left (hrlo a) hnp.le
  linarith

omit [Fintype A] in
theorem card_pairSites :
    (Fintype.card (PairSites P S):ℝ) = 2*(Fintype.card P:ℝ)+(Fintype.card S:ℝ) := by
  simp only [PairSites,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def varianceCoefficient (A : Type*) [Fintype A] : ℝ := 2*(1+4*Fintype.card A)

omit [Fintype P] [Fintype S] in
theorem varianceCoefficient_nonneg : 0 ≤ varianceCoefficient A := by
  unfold varianceCoefficient
  positivity

omit [Fintype P] [Fintype S] in
def scoreBound (v : A → ℝ) : ℝ := ∑ a, |v a|

omit [Fintype P] [Fintype S] in
theorem scoreBound_nonneg (v : A → ℝ) : 0 ≤ scoreBound v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A uniform local count bound for the actual untilted physical comparison law. -/
theorem comparison_log_count_lower [Nonempty A]
    (Q μ : A × A → ℝ) (r u v : A → ℝ) (hμ : IsProb μ) (hr : IsProb r)
    (hsym : ∀ i j, μ (i,j) = μ (j,i))
    (hmarg : ∀ i, ∑ j, μ (i,j) = r i) (hdiag : ∀ i, 0 < μ (i,i))
    (htilt : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2))
    (F η δ : ℝ) (hF : 0 ≤ F) (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hrlo : ∀ a, η ≤ r a) (hulo : ∀ a, δ ≤ u a)
    (hflo : Fintype.card A ≤ Fintype.card S) (hfhi : (Fintype.card S:ℝ) ≤ F)
    (hN : sizeThreshold (diagonalWeight μ) η (varianceCoefficient A) F ≤ Fintype.card P)
    (k : Counts (A := A) (Fintype.card (PairSites P S)))
    (hE : countDistance r k < (interiorRadius (diagonalWeight μ) η)^2*
      (Fintype.card (PairSites P S):ℝ)^2) :
    -countScore v k - ((Fintype.card A:ℝ)-1)/2*Real.log (Fintype.card (PairSites P S)) -
      lowerConstant (diagonalWeight μ) η (varianceCoefficient A) F (Fintype.card A) δ (scoreBound v) -
      lowerQuadratic (diagonalWeight μ) η *
        (countDistance r k/(Fintype.card (PairSites P S):ℝ)) ≤
      Real.log (countLaw (comparison (P := P) (S := S) Q u) k) := by
  have hc := diagonalWeight_pos μ hdiag
  have hcard := card_pairSites (P := P) (S := S)
  have hE' : countDistance r k < (interiorRadius (diagonalWeight μ) η)^2*
      (2*(Fintype.card P:ℝ)+(Fintype.card S:ℝ))^2 := by rw [← hcard]; exact hE
  obtain ⟨hNp,hnp,hn3,hmhalf,hinside⟩ := interior_conditions
    (diagonalWeight μ) η (varianceCoefficient A) F (Fintype.card P)
    (Fintype.card S) (countDistance r k) hc hη hη1 varianceCoefficient_nonneg
    hF (Nat.cast_nonneg _) hfhi hN hE'
  rw [← hcard] at hnp hn3
  change Real.sqrt (pairVarianceBudget A P) ≤ _ at hmhalf
  change Real.sqrt (countDistance r k)+Real.sqrt (pairVarianceBudget A P)+
    (Fintype.card S:ℝ) < _ at hinside
  have hfinite := pairSingleton_count_gaussian_lower (P := P) (S := S) μ r u hμ hr hsym hmarg hdiag k
    (Nat.cast_pos.mp hNp) hflo η δ hη hδ hrlo hulo hmhalf hinside
  have hN1 := (sizeThreshold_bounds (diagonalWeight μ) η (varianceCoefficient A) F
    (Fintype.card P) hc hη varianceCoefficient_nonneg hF hN).1
  have hu : ∀ a, 0 ≤ u a := fun a => hδ.le.trans (hulo a)
  have htiltbound := countLaw_untilt_lower (P := P) (S := S) Q μ u v hμ.1 hu htilt k
  have hcomp : Real.exp (-countScore v k-(Fintype.card S:ℝ)*(scoreBound v))*
      countLaw (pairSingleton (P := P) (S := S) μ u) k/2 ≤
      countLaw (comparison (P := P) (S := S) Q u) k :=
    (div_le_div_of_nonneg_right htiltbound (by norm_num)).trans
      (countLaw_comparison_half_pair (P := P) (S := S) Q u hu k)
  exact comparison_log_lower (diagonalWeight μ) η (varianceCoefficient A) F
    (Fintype.card P) (countDistance r k) (Fintype.card A)
    (Fintype.card (PairSites P S)) (countScore v k) (scoreBound v) δ
    (countLaw (pairSingleton (P := P) (S := S) μ u) k)
    (countLaw (comparison (P := P) (S := S) Q u) k) (Fintype.card S)
    hc hη hN1 hnp hn3 hfhi (countDistance_nonneg r k) (Nat.cast_nonneg _)
    (scoreBound_nonneg v) hδ hfinite hcomp

def upperConstant (η s : ℝ) : ℝ := s/2*|Real.log (η/2)|+1

def entropyConstant (c η T F s δ B G : ℝ) : ℝ :=
  lowerConstant c η T F s δ B + upperConstant η s + lowerQuadratic c η +
    G/(interiorRadius c η)^2

theorem entropyConstant_nonneg (c η T F s δ B G : ℝ)
    (hc : 0 < c) (hη : 0 < η) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hG : 0 ≤ G) :
    0 ≤ entropyConstant c η T F s δ B G := by
  have hl := lowerConstant_nonneg c η T F s δ B hc hη hT hF hs hB
  unfold entropyConstant upperConstant lowerQuadratic
  positivity

/-- Complete finite KL upper bound with a constant independent of the number of pairs. -/
theorem comparison_kl_upper [Nonempty A]
    (Q μ : A × A → ℝ) (r u v : A → ℝ) (hQ : ∀ z, 0 ≤ Q z)
    (hμ : IsProb μ) (hr : IsProb r)
    (hsym : ∀ i j, μ (i,j) = μ (j,i))
    (hmarg : ∀ i, ∑ j, μ (i,j) = r i) (hdiag : ∀ i, 0 < μ (i,i))
    (htilt : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2))
    (F η δ : ℝ) (hF : 0 ≤ F) (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hrlo : ∀ a, η ≤ r a) (hulo : ∀ a, δ ≤ u a)
    (hflo : Fintype.card A ≤ Fintype.card S) (hfhi : (Fintype.card S:ℝ) ≤ F)
    (hN : sizeThreshold (diagonalWeight μ) η (varianceCoefficient A) F ≤ Fintype.card P) :
    kl (iid (I := PairSites P S) r) (comparison Q u) ≤
      (Fintype.card (PairSites P S):ℝ)*(∑ a, r a*v a) +
      entropyConstant (diagonalWeight μ) η (varianceCoefficient A) F (Fintype.card A) δ
        (scoreBound v) (globalCoefficient r u v) := by
  let c := diagonalWeight μ
  let τ := (interiorRadius c η)^2
  let L := lowerConstant c η (varianceCoefficient A) F (Fintype.card A) δ (scoreBound v)
  let U := upperConstant η (Fintype.card A)
  let V := lowerQuadratic c η
  have hc : 0 < c := diagonalWeight_pos μ hdiag
  have hτ : 0 < τ := sq_pos_of_pos (by dsimp only [interiorRadius]; positivity)
  have hL : 0 ≤ L := lowerConstant_nonneg c η (varianceCoefficient A) F (Fintype.card A) δ
    (scoreBound v) hc hη varianceCoefficient_nonneg hF (Nat.cast_nonneg _) (scoreBound_nonneg v)
  have hU : 0 ≤ U := by dsimp only [U,upperConstant]; positivity
  have hV : 0 ≤ V := by dsimp only [V,lowerQuadratic]; positivity
  have hrpos : ∀ a, 0 < r a := fun a => hη.trans_le (hrlo a)
  have hupos : ∀ a, 0 < u a := fun a => hδ.trans_le (hulo a)
  have hN1 := (sizeThreshold_bounds c η (varianceCoefficient A) F
    (Fintype.card P) hc hη varianceCoefficient_nonneg hF hN).1
  have hnp : 0 < (Fintype.card (PairSites P S):ℝ) := by
    rw [card_pairSites]
    have hf : 0 ≤ (Fintype.card S:ℝ) := Nat.cast_nonneg _
    linarith
  have hn : 0 < Fintype.card (PairSites P S) := Nat.cast_pos.mp hnp
  have hq : ∀ x : PairSites P S → A, 0 < comparison Q u x :=
    comparison_pos_of_nonneg Q u hQ hupos
  have hqconst : ∀ x y : PairSites P S → A,
      wordCounts x = wordCounts y → comparison Q u x = comparison Q u y := by
    intro x y he
    obtain ⟨π,rfl⟩ := exists_wordPerm_of_counts_eq x y he
    exact comparison_wordPerm Q u π y
  have hglobal := global_count_log_ratio r u v hrpos hupos (comparison (P := P) (S := S) Q u)
    (comparison_half_iid_le Q u hQ (fun a => (hupos a).le)) hn
  have hlocal (k : Counts (A := A) (Fintype.card (PairSites P S)))
      (hk : countDistance r k < τ*(Fintype.card (PairSites P S):ℝ)^2) :
      Real.log (countLaw (iid r) k)-Real.log (countLaw (comparison Q u) k) ≤
        countScore v k + (L+U) + V*(countDistance r k/(Fintype.card (PairSites P S):ℝ)) := by
    have hcoord := countCoordinate_interior r k c η hc (diagonalWeight_lt_one μ hμ).le
      hη hrlo hn hk
    have hp := log_countMass_upper_prefactor (Fintype.card (PairSites P S)) hn r hr hrpos k
      (η/2) (by positivity) hcoord
    rw [countMass_eq_countLaw] at hp
    have hqlo := comparison_log_count_lower Q μ r u v hμ hr hsym hmarg hdiag htilt
      F η δ hF hη hη1 hδ hrlo hulo hflo hfhi hN k hk
    have hupp : -(Fintype.card A:ℝ)/2*Real.log (η/2)+1 ≤ U := by
      have h := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (η/2)))
        (show 0 ≤ (Fintype.card A:ℝ)/2 by positivity)
      dsimp only [U,upperConstant]
      nlinarith
    change -countScore v k-((Fintype.card A:ℝ)-1)/2*Real.log (Fintype.card (PairSites P S))-
      L - V*(countDistance r k/(Fintype.card (PairSites P S):ℝ)) ≤ _ at hqlo
    linarith
  have h := kl_le_of_count_local r hr (comparison (P := P) (S := S) Q u) hq hqconst v
    τ (L+U) V (globalCoefficient r u v) hn hτ (add_nonneg hL hU) hV
    (globalCoefficient_nonneg r u v) hlocal hglobal
  dsimp only [entropyConstant]
  dsimp only [L,U,V,τ,c] at h
  linarith

omit [Fintype P] [Fintype S] in
theorem exists_positive_lower_bound [Nonempty A] (r : A → ℝ) (hr : ∀ a, 0 < r a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ a, η ≤ r a := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (univ : Finset A) r Finset.univ_nonempty
  exact ⟨min 1 (r a),lt_min (by norm_num) (hr a),min_le_left _ _,
    fun b => (min_le_right _ _).trans (ha b (mem_univ b))⟩

omit [Fintype P] [Fintype S] in
/-- The actual pair/singleton comparison has a uniformly bounded KL remainder. -/
theorem exists_uniform_comparison_kl_bound [Nonempty A]
    (Q μ : A × A → ℝ) (r u v : A → ℝ) (hQ : ∀ z, 0 ≤ Q z)
    (hμ : IsProb μ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a) (hupos : ∀ a, 0 < u a)
    (hsym : ∀ i j, μ (i,j) = μ (j,i))
    (hmarg : ∀ i, ∑ j, μ (i,j) = r i) (hdiag : ∀ i, 0 < μ (i,i))
    (htilt : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ,
      Fintype.card A ≤ f → f ≤ Fintype.card A+1 →
      kl (iid (I := PairSites (Fin N) (Fin f)) r) (comparison Q u) ≤
        (Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*(∑ a, r a*v a)+C := by
  obtain ⟨η,hη,hη1,hrlo⟩ := exists_positive_lower_bound r hrpos
  obtain ⟨δ,hδ,_,hulo⟩ := exists_positive_lower_bound u hupos
  let F : ℝ := (Fintype.card A:ℝ)+1
  let C := entropyConstant (diagonalWeight μ) η (varianceCoefficient A) F
    (Fintype.card A) δ (scoreBound v) (globalCoefficient r u v)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hC : 0 ≤ C := entropyConstant_nonneg _ _ _ _ _ _ _ _
    (diagonalWeight_pos μ hdiag) hη varianceCoefficient_nonneg hF (Nat.cast_nonneg _)
    (scoreBound_nonneg v) (globalCoefficient_nonneg r u v)
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (sizeThreshold (diagonalWeight μ) η (varianceCoefficient A) F)
  refine ⟨C,hC,N₀,?_⟩
  intro N hN f hflo hfhi
  have hn : sizeThreshold (diagonalWeight μ) η (varianceCoefficient A) F ≤
      (Fintype.card (Fin N):ℝ) := by
    simp only [Fintype.card_fin]
    exact hN₀.trans (Nat.cast_le.mpr hN)
  have hflo' : Fintype.card A ≤ Fintype.card (Fin f) := by simpa using hflo
  have hfhi' : (Fintype.card (Fin f):ℝ) ≤ F := by
    dsimp only [F]
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hfhi
  have h := comparison_kl_upper (P := Fin N) (S := Fin f) Q μ r u v hQ hμ hr hsym hmarg hdiag htilt
    F η δ hF hη hη1 hδ hrlo hulo hflo' hfhi' hn
  have hP : (fun a b : Fin N => Classical.propDecidable (a = b)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  have hS : (fun a b : Fin f => Classical.propDecidable (a = b)) = instDecidableEqFin f :=
    Subsingleton.elim _ _
  simpa +instances only [hP,hS] using h

omit [Fintype P] [Fintype S] in
/-- The same explicit comparison attains every integral target type with the exact polynomial prefactor. -/
theorem exists_uniform_comparison_type_bound [Nonempty A]
    (Q μ : A × A → ℝ) (r u v : A → ℝ) (hQ : ∀ z, 0 ≤ Q z)
    (hμ : IsProb μ) (hr : IsProb r) (hrpos : ∀ a, 0 < r a) (hupos : ∀ a, 0 < u a)
    (hsym : ∀ i j, μ (i,j) = μ (j,i))
    (hmarg : ∀ i, ∑ j, μ (i,j) = r i) (hdiag : ∀ i, 0 < μ (i,i))
    (htilt : ∀ z, μ z = Q z*Real.exp (v z.1+v z.2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ f : ℕ,
      Fintype.card A ≤ f → f ≤ Fintype.card A+1 →
      ∀ k : Counts (A := A) (Fintype.card (PairSites (Fin N) (Fin f))),
      (∀ a, (k.1 a:ℝ) = (Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*r a) →
      Real.exp (-(Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*(∑ a, r a*v a) -
        ((Fintype.card A:ℝ)-1)/2*Real.log (Fintype.card (PairSites (Fin N) (Fin f))) - C) ≤
        countLaw (comparison (P := Fin N) (S := Fin f) Q u) k := by
  obtain ⟨η,hη,hη1,hrlo⟩ := exists_positive_lower_bound r hrpos
  obtain ⟨δ,hδ,_,hulo⟩ := exists_positive_lower_bound u hupos
  let F : ℝ := (Fintype.card A:ℝ)+1
  let C := lowerConstant (diagonalWeight μ) η (varianceCoefficient A) F
    (Fintype.card A) δ (scoreBound v)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hc := diagonalWeight_pos μ hdiag
  have hC : 0 ≤ C := lowerConstant_nonneg _ _ _ _ _ _ _ hc hη
    varianceCoefficient_nonneg hF (Nat.cast_nonneg _) (scoreBound_nonneg v)
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (sizeThreshold (diagonalWeight μ) η (varianceCoefficient A) F)
  refine ⟨C,hC,N₀,?_⟩
  intro N hN f hflo hfhi k hk
  have hn : sizeThreshold (diagonalWeight μ) η (varianceCoefficient A) F ≤
      (Fintype.card (Fin N):ℝ) := by
    simp only [Fintype.card_fin]
    exact hN₀.trans (Nat.cast_le.mpr hN)
  have hflo' : Fintype.card A ≤ Fintype.card (Fin f) := by simpa using hflo
  have hfhi' : (Fintype.card (Fin f):ℝ) ≤ F := by
    dsimp only [F]
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hfhi
  have hN1 := (sizeThreshold_bounds (diagonalWeight μ) η (varianceCoefficient A) F
    (Fintype.card (Fin N)) hc hη varianceCoefficient_nonneg hF hn).1
  have hnp : 0 < (Fintype.card (PairSites (Fin N) (Fin f)):ℝ) := by
    rw [card_pairSites]
    have hf : 0 ≤ (Fintype.card (Fin f):ℝ) := Nat.cast_nonneg _
    linarith
  have hE0 : countDistance r k = 0 := by
    simp only [countDistance,hk,sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
  have hScore : countScore v k = (Fintype.card (PairSites (Fin N) (Fin f)):ℝ)*
      (∑ a, r a*v a) := by
    simp only [countScore,hk,mul_assoc,Finset.mul_sum]
  have hE : countDistance r k < (interiorRadius (diagonalWeight μ) η)^2*
      (Fintype.card (PairSites (Fin N) (Fin f)):ℝ)^2 := by
    rw [hE0]
    unfold interiorRadius
    positivity
  have hlog := comparison_log_count_lower (P := Fin N) (S := Fin f) Q μ r u v hμ hr
    hsym hmarg hdiag htilt F η δ hF hη hη1 hδ hrlo hulo hflo' hfhi' hn k hE
  rw [hE0,zero_div,mul_zero,sub_zero,hScore] at hlog
  have hP : (fun a b : Fin N => Classical.propDecidable (a = b)) = instDecidableEqFin N :=
    Subsingleton.elim _ _
  have hS : (fun a b : Fin f => Classical.propDecidable (a = b)) = instDecidableEqFin f :=
    Subsingleton.elim _ _
  have hpos : 0 < countLaw (comparison (P := Fin N) (S := Fin f) Q u) k := by
    apply (div_pos (countMass_pos u hupos k) (show (0:ℝ) < 2 by norm_num)).trans_le
    exact countLaw_half_iid_le (I := PairSites (Fin N) (Fin f)) u
      (comparison (P := Fin N) (S := Fin f) Q u)
      (comparison_half_iid_le (P := Fin N) (S := Fin f) Q u hQ (fun a => (hupos a).le)) k
  calc
    _ ≤ Real.exp (Real.log (countLaw (comparison (P := Fin N) (S := Fin f) Q u) k)) :=
      Real.exp_le_exp.mpr (by simpa +instances only [countLaw,hP,hS,neg_mul] using hlog)
    _ = _ := Real.exp_log hpos

end Extensions.RepetitionTypeRemainder
