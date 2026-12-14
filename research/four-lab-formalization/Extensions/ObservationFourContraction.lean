import Extensions.ObservationTensorBlocks

/-!
# Actual four-party permutation contractions

This module fixes the common laboratory and permutation convention used by
the coded-core evaluation, the orthogonal-label argument and the actual Haar
averaging bridge. Every matrix index remains explicit.
-/

open Finset Matrix
open scoped Classical
noncomputable section

namespace Extensions.ObservationFourContraction

abbrev FourBasis (A B C D : Type*) := (A×B)×(C×D)
abbrev Grouped (M A B C D : Type*) := ((M→A)×(M→B))×((M→C)×(M→D))

def groupFourCopies {M A B C D : Type*} :
    (M → FourBasis A B C D) ≃ Grouped M A B C D where
  toFun x := ((fun i => (x i).1.1, fun i => (x i).1.2),
    (fun i => (x i).2.1, fun i => (x i).2.2))
  invFun x i := ((x.1.1 i,x.1.2 i),(x.2.1 i,x.2.2 i))
  left_inv x := by funext i; rfl
  right_inv x := rfl

/-- The literal entry contraction of the copied state by four local copy
permutations, with all four laboratories retained. -/
def fourContraction {M A B C D : Type*}
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M) : ℂ :=
  ∑ x : M → FourBasis A B C D, ∏ i : M,
    W (x i) (((x (πA i)).1.1,(x (πB i)).1.2),
      ((x (πC i)).2.1,(x (πD i)).2.2))

/-- The same contraction written with separate assignments at each laboratory. -/
theorem fourContraction_eq_sum_grouped {M A B C D : Type*}
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M) :
    fourContraction W πA πB πC πD =
      ∑ a : M→A, ∑ b : M→B, ∑ c : M→C, ∑ d : M→D,
        ∏ i : M, W ((a i,b i),(c i,d i))
          ((a (πA i),b (πB i)),(c (πC i),d (πD i))) := by
  unfold fourContraction
  calc
    _ = ∑ x : Grouped M A B C D, ∏ i : M,
        W ((x.1.1 i,x.1.2 i),(x.2.1 i,x.2.2 i))
          ((x.1.1 (πA i),x.1.2 (πB i)),(x.2.1 (πC i),x.2.2 (πD i))) :=
      (Equiv.sum_comp groupFourCopies.symm
        (fun x : M → FourBasis A B C D => ∏ i : M,
          W (x i) (((x (πA i)).1.1,(x (πB i)).1.2),
            ((x (πC i)).2.1,(x (πD i)).2.2)))).symm
    _ = _ := by simp only [Fintype.sum_prod_type]

private def groupABH {M A B C D : Type*} :
    (M → FourBasis A B C D) ≃ ((M→A)×((M→B)×(M→C×D))) where
  toFun x := (fun i => (x i).1.1, (fun i => (x i).1.2, fun i => (x i).2))
  invFun x i := ((x.1 i,x.2.1 i),x.2.2 i)
  left_inv x := by funext i; rfl
  right_inv x := rfl

/-- The two helper assignments may equivalently stay in a joint register. -/
theorem fourContraction_eq_sum_ABH {M A B C D : Type*}
    [Fintype M] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (W : Matrix (FourBasis A B C D) (FourBasis A B C D) ℂ)
    (πA πB πC πD : Equiv.Perm M) :
    fourContraction W πA πB πC πD =
      ∑ a : M→A, ∑ b : M→B, ∑ h : M→C×D,
        ∏ i : M, W ((a i,b i),h i)
          ((a (πA i),b (πB i)),((h (πC i)).1,(h (πD i)).2)) := by
  unfold fourContraction
  calc
    _ = ∑ x : ((M→A)×((M→B)×(M→C×D))), ∏ i : M,
        W ((x.1 i,x.2.1 i),x.2.2 i)
          ((x.1 (πA i),x.2.1 (πB i)),
            ((x.2.2 (πC i)).1,(x.2.2 (πD i)).2)) :=
      (Equiv.sum_comp groupABH.symm
        (fun x : M → FourBasis A B C D => ∏ i : M,
          W (x i) (((x (πA i)).1.1,(x (πB i)).1.2),
            ((x (πC i)).2.1,(x (πD i)).2.2)))).symm
    _ = _ := by simp only [Fintype.sum_prod_type]

end Extensions.ObservationFourContraction
