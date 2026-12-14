import Extensions.HelperBasis

/-! Marginal eigenvalue formulation of assisted Bell conversion.
The definition uses real eigenvalues with actual complex eigenvectors. -/
namespace Extensions.Qubit
open Finset ComplexConjugate Matrix
noncomputable section

abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ

def eigen (H : QMat) := {r : ℝ | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ H.mulVec v = (r:ℂ) • v}

def herm (a b : ℝ) (c : ℂ) : QMat := !![(a:ℂ),conj c;c,(b:ℂ)]

theorem eigen_iff (a b : ℝ) (c : ℂ) (r : ℝ) :
    r ∈ eigen (herm a b c) ↔ (a+b-2*r)^2=(a-b)^2+(2*c.re)^2+(2*c.im)^2 := by
  have eh : r ∈ eigen (herm a b c) ↔
      (herm a b c - (r:ℂ) • (1 : QMat)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    simp [eigen,Matrix.sub_mulVec,Matrix.smul_mulVec,sub_eq_zero]
  rw [eh,Matrix.det_fin_two]
  simp [herm,← Complex.normSq_eq_conj_mul_self]
  norm_cast
  rw [Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

theorem least_eigen (a b : ℝ) (c : ℂ) (g : ℝ) (hg : 0 ≤ g)
    (e : g^2=(a-b)^2+(2*c.re)^2+(2*c.im)^2) :
    IsLeast (eigen (herm a b c)) ((a+b-g)/2) := by
  constructor
  · rw [eigen_iff,← e]
    ring
  · intro r hr
    rw [eigen_iff,← e] at hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with h|h <;> linarith

variable {n : ℕ}

def d0 (X : Fin n → Row) :=
  ∑ t, (Complex.normSq (X t 0) + Complex.normSq (X t 1))
def d1 (X : Fin n → Row) :=
  ∑ t, (Complex.normSq (X t 2) + Complex.normSq (X t 3))
def off (X : Fin n → Row) :=
  ∑ t, (conj (X t 0)*X t 2 + conj (X t 1)*X t 3)

def reduced (X : Fin n → Row) := herm (d0 X) (d1 X) (off X)

theorem spin_gap (X : Fin n → Row) :
    ‖leftSpin X‖^2=(d0 X-d1 X)^2+(2*(off X).re)^2+(2*(off X).im)^2 := by
  simp [leftSpin,spin,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,
    Fin.sum_univ_succ,d0,d1,off,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

theorem mass_diag (X : Fin n → Row) : normTotal X = d0 X+d1 X := by
  simp [normTotal,mass,d0,d1,Fin.sum_univ_succ,sum_add_distrib,add_assoc]

theorem left_small (X : Fin n → Row) :
    IsLeast (eigen (reduced X)) ((normTotal X - ‖leftSpin X‖)/2) := by
  rw [mass_diag]
  exact least_eigen _ _ _ _ (norm_nonneg _) (spin_gap X)

theorem right_small (X : Fin n → Row) :
    IsLeast (eigen (reduced (sw ∘ X))) ((normTotal X - ‖rightSpin X‖)/2) := by
  have h : normTotal (sw ∘ X) = normTotal X := by
    unfold normTotal
    apply sum_congr rfl
    intro i _
    simp [mass,sw,Fin.sum_univ_succ]
    ring
  rw [← h]
  exact left_small (sw ∘ X)

def branch (x : Row) : QMat := reduced (fun _ : Fin 1 => x)

theorem branch_small (x : Row) :
    IsLeast (eigen (branch x)) ((mass x - ‖spin x‖)/2) := by
  simpa [branch,normTotal,leftSpin] using left_small (fun _ : Fin 1 => x)

def yields (X : Fin n → Row) (p : ℝ) :=
  ∃ q : Fin n → ℝ, (∀ t, IsLeast (eigen (branch (X t))) (q t)) ∧ p = 2*∑ t, q t

theorem yields_iff (X : Fin n → Row) (p : ℝ) : yields X p ↔ p = bellYield X := by
  constructor
  · rintro ⟨q,h,rfl⟩
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [(h i).unique (branch_small _)]
    ring
  · rintro rfl
    refine ⟨_,fun i => branch_small (X i),?_⟩
    unfold bellYield
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

/-- The projective protocol attains twice the lesser of the two
small marginal eigenvalues. No other finite pure ensemble can do better. -/
theorem pollock_wang_chitambar (X : Fin n → Row) {a b : ℝ}
    (ha : IsLeast (eigen (reduced X)) a)
    (hb : IsLeast (eigen (reduced (sw ∘ X))) b) :
    (∃ U : Fin n → Fin n → ℂ, isometry U ∧ gram (rotate U X) = gram X ∧
        yields (rotate U X) (2*min a b)) ∧
    IsGreatest {p | ∃ (m : ℕ) (Y : Fin m → Row), gram Y = gram X ∧ yields Y p}
      (2*min a b) := by
  have e : 2*min a b = optimum X := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),ha.unique (left_small X),
      hb.unique (right_small X)]
    unfold optimum
    congr 1 <;> ring
  rw [e]
  constructor
  · obtain ⟨U,hu,hg,he⟩ := bell_basis X
    exact ⟨U,hu,hg,(yields_iff _ _).mpr he.symm⟩
  · simpa only [yields_iff,eq_comm] using bell_assistance X

end
end Extensions.Qubit
