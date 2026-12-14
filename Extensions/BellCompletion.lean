import Extensions.Third
import Extensions.FormationCertificate
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Physical off-support completion for finite Bell formation

The matrices in this file act on the actual bipartite word space `I × I`.
`core C` embeds a real coefficient matrix on the equal-word subspace;
`offAbs C` is the diagonal mass added on unequal words.  Partial transpose
is `Third.pt`, not an abstract involution.
-/

noncomputable section

namespace Extensions
namespace BellCompletion

open Matrix Finset
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Mat (J : Type) := Matrix J J ℂ

/-- Isometric inclusion of the equal-word subspace. -/
def copyWord : Matrix (I × I) I ℂ :=
  Matrix.of fun p i => if p.1 = p.2 then if p.1 = i then 1 else 0 else 0

/-- The maximally correlated matrix with real coefficients `C`. -/
def core (C : Matrix I I ℝ) : Mat (I × I) :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (C p.1 q.1 : ℂ) else 0

/-- The projector onto equal words. -/
def equalWord : Mat (I × I) :=
  Matrix.diagonal fun p => if p.1 = p.2 then 1 else 0

/-- Nonnegative diagonal mass on unequal words. -/
def offAbs (C : Matrix I I ℝ) : Mat (I × I) :=
  Matrix.diagonal fun p => if p.1 = p.2 then 0 else ((|C p.1 p.2| : ℝ) : ℂ)

/-- The swap of the two word registers. -/
def swap : Mat (I × I) :=
  Matrix.of fun p q => if p.swap = q then 1 else 0

lemma core_eq_copy (C : Matrix I I ℝ) :
    core C = copyWord * C.map Complex.ofReal * copyWordᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      simp [core, copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply]
    · simp [core, copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply, hkl]
  · simp [core, copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply, hij]

lemma core_nonneg (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) : 0 ≤ core C := by
  rw [core_eq_copy]
  exact (hC.posSemidef.mul_mul_conjTranspose_same copyWord).nonneg

omit [Fintype I] in
lemma equalWord_nonneg : 0 ≤ (equalWord : Mat (I × I)) := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro p
  change (0 : ℂ) ≤ if p.1 = p.2 then 1 else 0
  split_ifs <;> simp

omit [Fintype I] in
lemma offAbs_nonneg (C : Matrix I I ℝ) : 0 ≤ offAbs C := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro p
  change (0 : ℂ) ≤ if p.1 = p.2 then 0 else ((|C p.1 p.2| : ℝ) : ℂ)
  split_ifs
  · exact le_rfl
  · exact_mod_cast abs_nonneg (C p.1 p.2)

omit [Fintype I] in
lemma swap_adjoint : (swap : Mat (I × I))ᴴ = swap := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [swap, Matrix.conjTranspose_apply, Prod.ext_iff, and_comm, eq_comm]

lemma swap_mul_self : (swap : Mat (I × I)) * swap = 1 := by
  ext p q
  simp only [Matrix.mul_apply, swap, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single p.swap]
  · simp [Matrix.one_apply]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma one_add_swap_nonneg : 0 ≤ (1 : Mat (I × I)) + swap := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self ((1 : Mat (I × I)) + swap)).nonneg
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, swap_adjoint,
    add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, swap_mul_self] at h
  have hh := (h.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg
  convert hh using 1
  module

lemma one_sub_swap_nonneg : 0 ≤ (1 : Mat (I × I)) - swap := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self ((1 : Mat (I × I)) - swap)).nonneg
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, swap_adjoint,
    sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, swap_mul_self] at h
  have hh := (h.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).nonneg
  convert hh using 1
  module

lemma diagonal_mul_swap (f : I × I → ℂ) :
    Matrix.diagonal f * (swap : Mat (I × I)) =
      Matrix.of (fun p q => if p.swap = q then f p else 0) := by
  ext p q
  rw [Matrix.diagonal_mul]
  simp [swap]

lemma swap_mul_diagonal (f : I × I → ℂ) :
    (swap : Mat (I × I)) * Matrix.diagonal f =
      Matrix.of (fun p q => if p.swap = q then f q else 0) := by
  ext p q
  rw [Matrix.mul_diagonal]
  simp [swap]

lemma diagonal_commute_swap (f : I × I → ℂ) (hf : ∀ p, f p.swap = f p) :
    Commute (Matrix.diagonal f) swap := by
  change Matrix.diagonal f * swap = swap * Matrix.diagonal f
  rw [diagonal_mul_swap, swap_mul_diagonal]
  ext p q
  by_cases h : p.swap = q
  · subst q
    simp [hf]
  · simp [h]

lemma diagonal_one_add_swap_nonneg (f : I × I → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hs : ∀ p, f p.swap = f p) :
    0 ≤ Matrix.diagonal (fun p => (f p : ℂ)) * (1 + swap) := by
  have hd : 0 ≤ Matrix.diagonal (fun p => (f p : ℂ)) := by
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.diagonal
    intro p
    change (0 : ℂ) ≤ (f p : ℂ)
    exact_mod_cast hf p
  exact Commute.mul_nonneg hd one_add_swap_nonneg
    ((Commute.one_right _).add_right (diagonal_commute_swap _ (by intro p; rw [hs p])))

lemma diagonal_one_sub_swap_nonneg (f : I × I → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hs : ∀ p, f p.swap = f p) :
    0 ≤ Matrix.diagonal (fun p => (f p : ℂ)) * (1 - swap) := by
  have hd : 0 ≤ Matrix.diagonal (fun p => (f p : ℂ)) := by
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.diagonal
    intro p
    change (0 : ℂ) ≤ (f p : ℂ)
    exact_mod_cast hf p
  exact Commute.mul_nonneg hd one_sub_swap_nonneg
    ((Commute.one_right _).sub_right (diagonal_commute_swap _ (by intro p; rw [hs p])))

/-- Positivity of every real weighted two-word swap block. -/
lemma abs_diagonal_add_swap_nonneg (f : I × I → ℝ)
    (hs : ∀ p, f p.swap = f p) :
    0 ≤ Matrix.diagonal (fun p => ((|f p| : ℝ) : ℂ)) +
      Matrix.diagonal (fun p => (f p : ℂ)) * swap := by
  let fp := fun p => (|f p| + f p) / 2
  let fm := fun p => (|f p| - f p) / 2
  have hp := diagonal_one_add_swap_nonneg fp
    (by intro p; dsimp [fp]; linarith [neg_abs_le (f p)])
    (by intro p; simp only [fp, hs p])
  have hm := diagonal_one_sub_swap_nonneg fm
    (by intro p; dsimp [fm]; linarith [le_abs_self (f p)])
    (by intro p; simp only [fm, hs p])
  have h := add_nonneg hp hm
  convert h using 1
  ext p q
  simp only [mul_add, mul_sub, mul_one, diagonal_mul_swap,
    Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  dsimp [fp, fm]
  split_ifs <;> push_cast <;> ring

lemma abs_diagonal_sub_swap_nonneg (f : I × I → ℝ)
    (hs : ∀ p, f p.swap = f p) :
    0 ≤ Matrix.diagonal (fun p => ((|f p| : ℝ) : ℂ)) -
      Matrix.diagonal (fun p => (f p : ℂ)) * swap := by
  have h := abs_diagonal_add_swap_nonneg (fun p => -f p)
    (by intro p; rw [hs p])
  convert h using 1
  ext p q
  simp only [diagonal_mul_swap, Matrix.add_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs <;> simp [sub_eq_add_neg]

/-- The off-diagonal coefficient on the two-word sectors. -/
def offCoefficient (C : Matrix I I ℝ) (p : I × I) : ℝ :=
  if p.1 = p.2 then 0 else C p.1 p.2

def offSwap (C : Matrix I I ℝ) : Mat (I × I) :=
  Matrix.diagonal (fun p => (offCoefficient C p : ℂ)) * swap

omit [Fintype I] in
lemma offCoefficient_swap (C : Matrix I I ℝ) (hs : ∀ i j, C j i = C i j)
    (p : I × I) : offCoefficient C p.swap = offCoefficient C p := by
  rcases p with ⟨i,j⟩
  dsimp [offCoefficient]
  rw [hs i j]
  simp only [eq_comm]

omit [Fintype I] in
lemma offAbs_eq_diagonal (C : Matrix I I ℝ) :
    offAbs C = Matrix.diagonal (fun p => ((|offCoefficient C p| : ℝ) : ℂ)) := by
  unfold offAbs
  congr 1
  funext p
  simp only [offCoefficient]
  split_ifs <;> simp

lemma offAbs_add_offSwap_nonneg (C : Matrix I I ℝ)
    (hs : ∀ i j, C j i = C i j) : 0 ≤ offAbs C + offSwap C := by
  rw [offAbs_eq_diagonal]
  exact abs_diagonal_add_swap_nonneg _ (offCoefficient_swap C hs)

lemma offAbs_sub_offSwap_nonneg (C : Matrix I I ℝ)
    (hs : ∀ i j, C j i = C i j) : 0 ≤ offAbs C - offSwap C := by
  rw [offAbs_eq_diagonal]
  exact abs_diagonal_sub_swap_nonneg _ (offCoefficient_swap C hs)

omit [Fintype I] in
lemma pt_diagonal (f : I × I → ℂ) :
    Third.pt (Matrix.diagonal f) = Matrix.diagonal f := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Third.pt, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp_all [eq_comm]

omit [Fintype I] [DecidableEq I] in
lemma pt_add (A B : Mat (I × I)) : Third.pt (A + B) = Third.pt A + Third.pt B := rfl

omit [Fintype I] [DecidableEq I] in
lemma pt_sub (A B : Mat (I × I)) : Third.pt (A - B) = Third.pt A - Third.pt B := rfl

omit [Fintype I] [DecidableEq I] in
lemma pt_smul (t : ℝ) (A : Mat (I × I)) : Third.pt (t • A) = t • Third.pt A := rfl

lemma pt_core (C : Matrix I I ℝ) (hs : ∀ i j, C j i = C i j)
    {a : ℝ} (hd : ∀ i, C i i = a) :
    Third.pt (core C) = a • equalWord + offSwap C := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Third.pt, Matrix.of_apply, core, offSwap, diagonal_mul_swap,
    Matrix.add_apply, Matrix.smul_apply, equalWord, Matrix.diagonal_apply,
    Prod.mk.injEq, Prod.swap_prod_mk, offCoefficient]
  split_ifs <;> simp_all [eq_comm]
  all_goals aesop

lemma copyWord_gram : (copyWord : Matrix (I × I) I ℂ) * copyWordᴴ = equalWord := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hij : i = j <;> by_cases hkl : k = l
  · subst j
    subst l
    simp [copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply, equalWord,
      Matrix.diagonal_apply]
  · simp [copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply, equalWord,
      Matrix.diagonal_apply, hij, hkl]
    aesop
  · simp [copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply, equalWord,
      Matrix.diagonal_apply, hij]
  · simp [copyWord, Matrix.mul_apply, Matrix.conjTranspose_apply, equalWord,
      Matrix.diagonal_apply, hij]

lemma core_le_scalar (C : Matrix I I ℝ) {b : ℝ}
    (hC : C.map Complex.ofReal ≤ b • (1 : Mat I)) :
    core C ≤ b • equalWord := by
  have h := (Matrix.le_iff.mp hC).mul_mul_conjTranspose_same copyWord
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, copyWord_gram, ← core_eq_copy] at h
  exact Matrix.le_iff.mpr h

lemma rt_add {J : Type} [Fintype J] (A B : Mat J) :
    Third.rt (A + B) = Third.rt A + Third.rt B := by
  simp [Third.rt, Matrix.trace_add]

lemma rt_smul {J : Type} [Fintype J] (t : ℝ) (A : Mat J) :
    Third.rt (t • A) = t * Third.rt A := by
  simp [Third.rt, Matrix.trace_smul]

lemma rt_equalWord : Third.rt (equalWord : Mat (I × I)) = Fintype.card I := by
  simp only [Third.rt, equalWord, Matrix.trace_diagonal]
  rw [Fintype.sum_prod_type]
  simp

lemma rt_core (C : Matrix I I ℝ) {a : ℝ} (hd : ∀ i, C i i = a) :
    Third.rt (core C) = (Fintype.card I : ℝ) * a := by
  simp [Third.rt, Matrix.trace, Matrix.diag, core, Fintype.sum_prod_type, hd]

/-- Entrywise coherence budget, equal to the partial-transpose trace norm
for a maximally correlated matrix. -/
def budget (C : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, |C i j|

lemma rt_offAbs (C : Matrix I I ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ i, C i i = a) :
    Third.rt (offAbs C) = budget C - (Fintype.card I : ℝ) * a := by
  have he : a • equalWord + offAbs C =
      Matrix.diagonal (fun p : I × I => ((|C p.1 p.2| : ℝ) : ℂ)) := by
    ext p q
    by_cases hpq : p = q
    · subst q
      simp only [Matrix.add_apply, Matrix.smul_apply, equalWord, offAbs,
        Matrix.diagonal_apply_eq]
      by_cases hp : p.1 = p.2
      · simp [hp, hd, abs_of_nonneg ha]
      · simp [hp]
    · simp [equalWord, offAbs, hpq]
  have hh := congrArg Third.rt he
  rw [rt_add, rt_smul, rt_equalWord] at hh
  have hr : Third.rt (Matrix.diagonal
      (fun p : I × I => ((|C p.1 p.2| : ℝ) : ℂ))) = budget C := by
    simp [Third.rt, Matrix.trace_diagonal, Fintype.sum_prod_type, budget]
  rw [hr] at hh
  linarith

/-- The physical output, with all additional mass outside equal words. -/
def completed (C : Matrix I I ℝ) (w : ℝ) : Mat (I × I) :=
  core C + w • offAbs C

/-- Positive retransposed majorant used by the dilution construction. -/
def majorant (C : Matrix I I ℝ) (a w : ℝ) : Mat (I × I) :=
  w • core C + ((1 - w) * a) • equalWord + offAbs C

lemma completed_nonneg (C : Matrix I I ℝ) (hC : 0 ≤ C.map Complex.ofReal)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ completed C w :=
  add_nonneg (core_nonneg C hC) ((offAbs_nonneg C).posSemidef.smul hw).nonneg

lemma majorant_nonneg (C : Matrix I I ℝ) (hC : 0 ≤ C.map Complex.ofReal)
    {a w : ℝ} (ha : 0 ≤ a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ majorant C a w := by
  exact add_nonneg
    (add_nonneg ((core_nonneg C hC).posSemidef.smul hw0).nonneg
      (equalWord_nonneg.posSemidef.smul (mul_nonneg (sub_nonneg.mpr hw1) ha)).nonneg)
    (offAbs_nonneg C)

/-- Both partial-transpose order bounds are proved on the actual word-pair
matrices. No matrix absolute-value identity is assumed. -/
theorem partialTranspose_bounds (C : Matrix I I ℝ)
    (hs : ∀ i j, C j i = C i j) {a w : ℝ} (hd : ∀ i, C i i = a)
    (ha : 0 ≤ a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ Third.pt (majorant C a w) - Third.pt (completed C w) ∧
    0 ≤ Third.pt (majorant C a w) + Third.pt (completed C w) := by
  have hp : Third.pt (equalWord : Mat (I × I)) = equalWord := pt_diagonal _
  have hn : Third.pt (offAbs C) = offAbs C := pt_diagonal _
  constructor
  · have h := ((offAbs_sub_offSwap_nonneg C hs).posSemidef.smul
      (sub_nonneg.mpr hw1)).nonneg
    convert h using 1
    dsimp [majorant, completed]
    rw [pt_add, pt_add, pt_smul, pt_smul, pt_add, pt_smul, hp, hn, pt_core C hs hd]
    module
  · have h := add_nonneg
      (equalWord_nonneg.posSemidef.smul (show 0 ≤ (2 : ℝ) * a by positivity)).nonneg
      ((offAbs_add_offSwap_nonneg C hs).posSemidef.smul
        (show 0 ≤ 1 + w by linarith)).nonneg
    convert h using 1
    dsimp [majorant, completed]
    rw [pt_add, pt_add, pt_smul, pt_smul, pt_add, pt_smul, hp, hn, pt_core C hs hd]
    module

/-- The ordinary domination needed in PPT dilution, including the branch
where the coefficient of the target-supported matrix is negative. -/
theorem completed_le_scaled_majorant (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) {a b M w : ℝ}
    (hbound : C.map Complex.ofReal ≤ b • (1 : Mat I))
    (ha : 0 ≤ a) (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hM : 1 ≤ M)
    (hbalance : M * w < 1 → (1 - M * w) * b ≤ M * (1 - w) * a) :
    completed C w ≤ M • majorant C a w := by
  have hM0 : 0 ≤ M := by linarith
  have hMw : 0 ≤ M - w := by linarith
  apply sub_nonneg.mp
  by_cases h : 1 ≤ M * w
  · have hh := add_nonneg
      (add_nonneg
        ((core_nonneg C hC).posSemidef.smul (sub_nonneg.mpr h)).nonneg
        (equalWord_nonneg.posSemidef.smul
          (mul_nonneg (mul_nonneg hM0 (sub_nonneg.mpr hw1)) ha)).nonneg)
      ((offAbs_nonneg C).posSemidef.smul hMw).nonneg
    convert hh using 1
    dsimp [majorant, completed]
    module
  · have he : 0 ≤ 1 - M * w := by linarith
    have hb := hbalance (lt_of_not_ge h)
    have hgap := Matrix.le_iff.mp (core_le_scalar C hbound)
    have hh := add_nonneg
      (add_nonneg (hgap.smul he).nonneg
        (equalWord_nonneg.posSemidef.smul (sub_nonneg.mpr hb)).nonneg)
      ((offAbs_nonneg C).posSemidef.smul hMw).nonneg
    convert hh using 1
    dsimp [majorant, completed]
    module

omit [Fintype I] in
lemma completed_equal_entries (C : Matrix I I ℝ) (w : ℝ) (i j : I) :
    completed C w (i,i) (j,j) = (C i j : ℂ) := by
  by_cases h : i = j
  · subst j
    simp [completed, core, offAbs]
  · simp [completed, core, offAbs, h]

/-- A normalized physical output and a positive PPT-dilution cover. -/
structure CompletionCertificate (C : Matrix I I ℝ) (M : ℝ) where
  state : Mat (I × I)
  cover : Mat (I × I)
  state_nonneg : 0 ≤ state
  state_trace : Third.rt state = 1
  cover_nonneg : 0 ≤ cover
  cover_trace : Third.rt cover ≤ M
  domination : state ≤ M • cover
  pt_upper : 0 ≤ Third.pt cover - Third.pt state
  pt_lower : 0 ≤ Third.pt cover + Third.pt state
  equal_entries : ∀ i j, state (i,i) (j,j) = (C i j : ℂ)
  added_nonneg : 0 ≤ state - core C
  off_diagonal : ∀ p q, p ≠ q → state p q = core C p q

/-- The high-budget construction, with its normalization and all ordinary
and partially transposed matrix inequalities proved together. -/
theorem completion_high [Nonempty I] (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) (hs : ∀ i j, C j i = C i j)
    {a M : ℝ} (hd : ∀ i, C i i = a) (ha : 0 ≤ a)
    (hmass : (Fintype.card I : ℝ) * a ≤ 1)
    (hB : 1 < budget C) (hBM : budget C ≤ M)
    (hbound : C.map Complex.ofReal ≤
      (budget C / (Fintype.card I : ℝ)) • (1 : Mat I)) :
    Nonempty (CompletionCertificate C M) := by
  let d : ℝ := Fintype.card I
  let alpha := d * a
  let w := (1 - alpha) / (budget C - alpha)
  have hdpos : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have halpha0 : 0 ≤ alpha := mul_nonneg (le_of_lt hdpos) ha
  have halpha1 : alpha ≤ 1 := hmass
  have hgap : alpha < budget C := lt_of_le_of_lt halpha1 hB
  obtain ⟨hw0, hw1, hwineq⟩ := FormationCertificate.completion_weight
    halpha0 halpha1 (le_of_lt hB) hBM hgap
  change 0 ≤ w at hw0
  change w ≤ 1 at hw1
  change 1 - M * w ≤ (1 - w) * alpha at hwineq
  have hM : 1 ≤ M := (le_of_lt hB).trans hBM
  have hytrace : Third.rt (completed C w) = 1 := by
    rw [completed, rt_add, rt_smul, rt_core C hd, rt_offAbs C ha hd]
    change alpha + w * (budget C - alpha) = 1
    dsimp [w]
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgap))]
    ring
  have httrace : Third.rt (majorant C a w) = budget C := by
    rw [majorant, rt_add, rt_add, rt_smul, rt_smul, rt_core C hd,
      rt_equalWord, rt_offAbs C ha hd]
    ring
  have hbal : M * w < 1 →
      (1 - M * w) * (budget C / d) ≤ M * (1 - w) * a := by
    intro he
    calc
      (1 - M * w) * (budget C / d) ≤ (1 - M * w) * (M / d) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hBM (le_of_lt hdpos)) (by linarith)
      _ ≤ ((1 - w) * alpha) * (M / d) :=
        mul_le_mul_of_nonneg_right hwineq (div_nonneg (by linarith) (le_of_lt hdpos))
      _ = M * (1 - w) * a := by
        dsimp [alpha]
        field_simp
  have hpt := partialTranspose_bounds C hs hd ha hw0 hw1
  refine ⟨{
    state := completed C w
    cover := majorant C a w
    state_nonneg := completed_nonneg C hC hw0
    state_trace := hytrace
    cover_nonneg := majorant_nonneg C hC ha hw0 hw1
    cover_trace := httrace ▸ hBM
    domination := completed_le_scaled_majorant C hC hbound ha hw0 hw1 hM hbal
    pt_upper := hpt.1
    pt_lower := hpt.2
    equal_entries := completed_equal_entries C w
    added_nonneg := by
      simpa [completed] using ((offAbs_nonneg C).posSemidef.smul hw0).nonneg
    off_diagonal := by
      intro p q hpq
      simp [completed, offAbs, hpq]
  }⟩

/-- A computational-basis product projector. -/
def basisProjector (p : I × I) : Mat (I × I) :=
  Matrix.diagonal fun q => if q = p then 1 else 0

omit [Fintype I] in
lemma basisProjector_nonneg (p : I × I) : 0 ≤ basisProjector p := by
  apply Matrix.PosSemidef.nonneg
  apply Matrix.PosSemidef.diagonal
  intro q
  change (0 : ℂ) ≤ if q = p then 1 else 0
  split_ifs <;> simp

lemma rt_basisProjector (p : I × I) : Third.rt (basisProjector p) = 1 := by
  simp [Third.rt, basisProjector, Matrix.trace_diagonal]

omit [Fintype I] in
lemma basisProjector_equal_entries (p : I × I) (hp : p.1 ≠ p.2) (i j : I) :
    basisProjector p (i,i) (j,j) = 0 := by
  simp only [basisProjector, Matrix.diagonal_apply, Prod.mk.injEq, and_self]
  split_ifs <;> aesop

lemma completed_one_pt_nonneg (C : Matrix I I ℝ)
    (hs : ∀ i j, C j i = C i j) {a : ℝ} (hd : ∀ i, C i i = a)
    (ha : 0 ≤ a) : 0 ≤ Third.pt (completed C 1) := by
  have h := add_nonneg (equalWord_nonneg.posSemidef.smul ha).nonneg
    (offAbs_add_offSwap_nonneg C hs)
  have hn : Third.pt (offAbs C) = offAbs C := pt_diagonal _
  convert h using 1
  rw [completed, one_smul, pt_add, pt_core C hs hd, hn]
  abel

/-- When the coherence budget is at most one, the completion is itself PPT.
An unequal-word product projector supplies any missing trace. -/
theorem completion_low [Nontrivial I] (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) (hs : ∀ i j, C j i = C i j)
    {a M : ℝ} (hd : ∀ i, C i i = a) (ha : 0 ≤ a)
    (hB : budget C ≤ 1) (hM : 1 ≤ M) :
    Nonempty (CompletionCertificate C M) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  let P := basisProjector (i,j)
  let Y := completed C 1 + (1 - budget C) • P
  have hP : 0 ≤ P := basisProjector_nonneg _
  have hY : 0 ≤ Y := add_nonneg (completed_nonneg C hC (by norm_num))
    (hP.posSemidef.smul (sub_nonneg.mpr hB)).nonneg
  have hYn : Third.rt Y = 1 := by
    dsimp [Y, P]
    rw [rt_add, rt_smul, rt_basisProjector, completed, rt_add, rt_smul,
      rt_core C hd, rt_offAbs C ha hd]
    ring
  have hYpt : 0 ≤ Third.pt Y := by
    have hppt : Third.pt (basisProjector (i,j)) = basisProjector (i,j) := pt_diagonal _
    dsimp [Y, P]
    rw [pt_add, pt_smul, hppt]
    exact add_nonneg (completed_one_pt_nonneg C hs hd ha)
      ((basisProjector_nonneg _).posSemidef.smul (sub_nonneg.mpr hB)).nonneg
  refine ⟨{
    state := Y
    cover := Y
    state_nonneg := hY
    state_trace := hYn
    cover_nonneg := hY
    cover_trace := hYn ▸ hM
    domination := ?_
    pt_upper := by simp
    pt_lower := add_nonneg hYpt hYpt
    equal_entries := ?_
    added_nonneg := ?_
    off_diagonal := ?_
  }⟩
  · apply sub_nonneg.mp
    have h := (hY.posSemidef.smul (sub_nonneg.mpr hM)).nonneg
    convert h using 1
    module
  · intro k l
    dsimp [Y, P]
    rw [completed_equal_entries, basisProjector_equal_entries _ hij]
    simp
  · have hh := add_nonneg (offAbs_nonneg C)
      (hP.posSemidef.smul (sub_nonneg.mpr hB)).nonneg
    convert hh using 1
    dsimp [Y, completed]
    module
  · intro p q hpq
    simp [Y, P, completed, offAbs, basisProjector, hpq]

/-- Complete finite off-support construction under the coefficient-matrix
hypotheses satisfied by a nonnegative Bell-sign law. The separate Fourier
identification supplies the scalar spectral bound in `hbound`. -/
theorem exists_completion [Nontrivial I] (C : Matrix I I ℝ)
    (hC : 0 ≤ C.map Complex.ofReal) (hs : ∀ i j, C j i = C i j)
    {a M : ℝ} (hd : ∀ i, C i i = a) (ha : 0 ≤ a)
    (hmass : (Fintype.card I : ℝ) * a ≤ 1) (hM : 1 ≤ M)
    (hBM : budget C ≤ M)
    (hbound : C.map Complex.ofReal ≤
      (budget C / (Fintype.card I : ℝ)) • (1 : Mat I)) :
    Nonempty (CompletionCertificate C M) := by
  by_cases hB : budget C ≤ 1
  · exact completion_low C hC hs hd ha hB hM
  · exact completion_high C hC hs hd ha hmass (lt_of_not_ge hB) hBM hbound

end BellCompletion

end Extensions
