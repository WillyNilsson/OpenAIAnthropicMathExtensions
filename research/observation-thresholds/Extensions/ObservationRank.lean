import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
A finite fourth-moment proof for arbitrary normalized complex matrix tuples.
The input identities are both matrix sums of squares, not moment identities.
The generic division ring and orbit-closure reduction are separate written steps.
-/
open Finset Matrix
open scoped Matrix ComplexConjugate
noncomputable section
namespace Extensions.ObservationRank

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

open Unitary

omit [Fintype ι] [DecidableEq ι] in
private lemma cs (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private lemma trhsq {A : Matrix n n ℂ} (h : A.IsHermitian) :
    (A * A).trace.re = ∑ i, (h.eigenvalues i)^2 := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, diagonal_mul_diagonal,
    conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp [Complex.re_sum, pow_two]

omit [DecidableEq n] in
private lemma cseigen (f : n → ℝ) :
    (∑ i, f i)^2 ≤ (Fintype.card {i // f i ≠ 0} : ℝ) * ∑ i, (f i)^2 := by
  let s := univ.filter (fun i => f i ≠ 0)
  rw [Fintype.card_subtype]
  have sub : s ⊆ univ := subset_univ s
  have he (i : n) (_ : i ∈ univ) (hi : i ∉ s) : f i = 0 := by
    simpa [s] using hi
  rw [← sum_subset sub he,
    ← sum_subset sub (f := fun i => f i ^ 2) (fun i hi hn => by simp [he i hi hn])]
  exact cs s f

/-- The trace inequality for the actual singular spectrum. -/
theorem rank_trace_bound (A : Matrix n n ℂ) (r : ℕ) (hr : A.rank ≤ r) :
    (A * Aᴴ).trace.re ^ 2 ≤ (r : ℝ) * ((A * Aᴴ) * (A * Aᴴ)).trace.re := by
  have h := isHermitian_mul_conjTranspose_self A
  have hle : (A * Aᴴ).rank ≤ r := (rank_mul_le_left _ _).trans hr
  rw [h.rank_eq_card_non_zero_eigs] at hle
  rw [trhsq h, h.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  exact (cseigen _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
    (sum_nonneg fun _ _ => sq_nonneg _))

private def ph (a : Fin 4) : ℂ := Complex.I ^ (a : ℕ)

private lemma ph_add (a b : Fin 4) : ph (a+b) = ph a * ph b := by
  fin_cases a <;> fin_cases b <;> norm_num [ph, Fin.add_def, pow_succ, Complex.I_mul_I]

private lemma ph_conj (a : Fin 4) : ph a * star (ph a) = 1 := by
  fin_cases a <;> norm_num [ph, Complex.star_def, pow_succ, Complex.I_mul_I]

private def word (i j k l : ι) (x : ι → Fin 4) : ℂ :=
  ph (x i) * star (ph (x j)) * (ph (x k) * star (ph (x l)))

private lemma char_sum_zero (i j k l : ι) (y : ι → Fin 4)
    (hy : word i j k l y ≠ 1) : ∑ x, word i j k l x = 0 := by
  have equiv := Equiv.sum_comp (Equiv.addRight y) (word i j k l)
  have he (x : ι → Fin 4) :
      word i j k l ((Equiv.addRight y) x) = word i j k l x * word i j k l y := by
    simp only [Equiv.coe_addRight, Pi.add_apply, word, ph_add, star_mul]
    ring
  simp_rw [he] at equiv
  rw [← sum_mul] at equiv
  exact (mul_eq_zero.mp (show (∑ x, word i j k l x) * (word i j k l y - 1) = 0 by
    rw [mul_sub, equiv, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hy)

private lemma phase_sum (i j k l : ι) :
    (∑ x, word i j k l x) =
    if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then (Fintype.card (ι → Fin 4) : ℂ)
    else 0 := by
  have hi : Complex.I ≠ 1 := fun e => by
    have := congrArg Complex.re e
    simp at this
  let δ : ι → ι → Fin 4 := fun a b => if a = b then 1 else 0
  by_cases a : i = j
  · subst j
    by_cases b : k = l
    · subst l
      simp only [word, ph_conj, one_mul]
      simp
    · rw [if_neg (by grind)]
      apply char_sum_zero i i k l (δ k)
      unfold word
      rw [ph_conj]
      simp [δ, b, ph, hi]
  · by_cases b : i = l
    · subst l
      by_cases c : k = j
      · subst j
        have aux (x : ι → Fin 4) : word i k k i x = 1 := by
          unfold word
          calc
            _ = ph (x i) * star (ph (x i)) * (ph (x k) * star (ph (x k))) := by ring
            _ = 1 := by rw [ph_conj, ph_conj, one_mul]
        simp [aux]
      · rw [if_neg (by grind)]
        apply char_sum_zero i j k i (δ k)
        have hg (x : ι → Fin 4) :
            word i j k i x = ph (x k) * star (ph (x j)) := by
          unfold word
          calc
            _ = ph (x k) * star (ph (x j)) * (ph (x i) * star (ph (x i))) := by ring
            _ = _ := by rw [ph_conj, mul_one]
        rw [hg]
        simp [δ,c,ph,hi]
    · rw [if_neg (by simp [a,b])]
      apply char_sum_zero i j k l (δ i)
      by_cases e : i = k
      · subst k
        norm_num [word, δ, a, b, ph, Complex.I_mul_I]
      · simp [word, δ, a, b, e, ph, hi]

private def crossM (A : ι → Matrix n n ℂ) (i j : ι) := A i * (A j)ᴴ

private def pencil (A : ι → Matrix n n ℂ) (v : ι → ℂ) :=
  ∑ i, v i • A i

private def W (A : ι → Matrix n n ℂ) (x : ι → Fin 4) :=
  pencil A (ph ∘ x) * (pencil A (ph ∘ x))ᴴ

omit [DecidableEq ι] [DecidableEq n] in
private lemma expandW (A : ι → Matrix n n ℂ) (x : ι → Fin 4) :
    W A x = ∑ i, ∑ j, (ph (x i) * star (ph (x j))) • crossM A i j := by
  simp only [W, pencil, crossM, conjTranspose_sum, conjTranspose_smul, sum_mul,
    mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Function.comp_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (star _)]

private lemma word_two (i j : ι) :
    (∑ x : ι → Fin 4, ph (x i) * star (ph (x j))) =
      if i = j then (Fintype.card (ι → Fin 4) : ℂ) else 0 := by
  have he (x : ι → Fin 4) :
      word i j i i x = ph (x i) * star (ph (x j)) := by
    rw [word, ph_conj, mul_one]
  simpa only [he, eq_self, and_true, true_and, or_self] using phase_sum i j i i

private lemma phase_first (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) :
    ∑ x, (W A x).trace = (Fintype.card (ι → Fin 4) : ℂ) * (Fintype.card n : ℂ) := by
  simp only [expandW, Matrix.trace_sum, trace_smul, smul_eq_mul]
  rw [sum_comm]
  have hi (i : ι) : (∑ x : ι → Fin 4, ∑ j,
      ph (x i) * star (ph (x j)) * (crossM A i j).trace) =
      (Fintype.card (ι → Fin 4) : ℂ) * (A i * (A i)ᴴ).trace := by
    rw [sum_comm]
    simp only [← sum_mul, word_two, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, crossM]
  simp_rw [hi]
  rw [← mul_sum, ← Matrix.trace_sum, h, trace_one]

private def quad (A : ι → Matrix n n ℂ) (i j k l : ι) :=
  (crossM A i j * crossM A k l).trace

omit [DecidableEq ι] [DecidableEq n] in
private lemma expand4 (A : ι → Matrix n n ℂ) (x : ι → Fin 4) :
    (W A x * W A x).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, word i j k l x * quad A i j k l := by
  simp only [expandW, sum_mul, mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_sum, trace_smul, smul_eq_mul, quad, word]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by rw [trace_mul_comm (crossM A k l)]

omit [DecidableEq ι] in
private lemma swap4 {α : Type} [Fintype α] (f : ι → ι → ι → ι → α → ℂ) :
    (∑ x, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l x) =
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ x, f i j k l x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

private lemma weighted4 (i j k l : ι) (q : ℂ) :
    (∑ x, word i j k l x * q) =
      (Fintype.card (ι → Fin 4) : ℂ) *
       ((if i = j then if k = l then q else 0 else 0) +
        (if i = l then if k = j then q else 0 else 0) -
        (if i = j then if i = k then if i = l then q else 0 else 0 else 0)) := by
  rw [← sum_mul, phase_sum]
  split_ifs <;> first | ring1 | grind

omit [DecidableEq n] in
private lemma phase_four (A : ι → Matrix n n ℂ) :
    ∑ x, (W A x * W A x).trace =
      (Fintype.card (ι → Fin 4) : ℂ) *
       ((∑ i, ∑ k, quad A i i k k) + (∑ i, ∑ j, quad A i j j i)
        - ∑ i, quad A i i i i) := by
  simp only [expand4]
  rw [swap4 (fun i j k l x => word i j k l x * quad A i j k l)]
  simp only [weighted4, ← mul_sum, sum_sub_distrib, sum_add_distrib,
    ← ite_sum_zero, sum_ite_eq, sum_ite_eq', mem_univ, if_true]

omit [DecidableEq ι] in
private lemma normalized_pairings (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) (g : ∑ i, (A i)ᴴ * A i = 1) :
    ((∑ i, ∑ k, quad A i i k k) + (∑ i, ∑ j, quad A i j j i)) =
      2 * (Fintype.card n : ℂ) := by
  have ha : (∑ i, ∑ k, quad A i i k k) = (Fintype.card n : ℂ) := by
    simp only [quad, crossM, ← Matrix.trace_sum, ← mul_sum, ← sum_mul, h, one_mul, trace_one]
  have tex (i j : ι) :
      quad A i j j i = ((A i)ᴴ * A i * ((A j)ᴴ * A j)).trace := by
    unfold quad crossM
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hb : (∑ i, ∑ j, quad A i j j i) = (Fintype.card n : ℂ) := by
    simp only [tex, ← Matrix.trace_sum, ← mul_sum, ← sum_mul, g, one_mul, trace_one]
  rw [ha,hb,two_mul]

private lemma phaseFirstRe (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) :
    ∑ x, (W A x).trace.re = (Fintype.card (ι → Fin 4) : ℝ) * (Fintype.card n : ℝ) := by
  rw [← Complex.re_sum, phase_first A h]
  generalize Fintype.card (ι → Fin 4) = u
  simp

omit [DecidableEq ι] in
private lemma basisFirstRe (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) :
    ∑ i, (A i * (A i)ᴴ).trace.re = (Fintype.card n : ℝ) := by
  simpa [Complex.re_sum, Matrix.trace_sum] using congrArg (fun M => (Matrix.trace M).re) h

private lemma fourthRe (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) (g : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ x, (W A x * W A x).trace.re =
      (Fintype.card (ι → Fin 4) : ℝ) *
       (2 * (Fintype.card n : ℝ) - ∑ i, ((A i * (A i)ᴴ) * (A i * (A i)ᴴ)).trace.re) := by
  have he := phase_four A
  rw [normalized_pairings A h g] at he
  rw [← Complex.re_sum, he]
  generalize Fintype.card (ι → Fin 4) = u
  simp [Complex.re_sum, quad, crossM]

private lemma bound_phase (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) (r : ℕ)
    (hr : ∀ v : ι → ℂ, (∑ i, v i • A i).rank ≤ r) :
    (Fintype.card (ι → Fin 4) : ℝ) * (Fintype.card n : ℝ)^2 ≤
        (r : ℝ) * ∑ x, (W A x * W A x).trace.re := by
  have hp : (0 : ℝ) < Fintype.card (ι → Fin 4) := by positivity
  have hc := cs univ (fun x => (W A x).trace.re)
  rw [phaseFirstRe A h, card_univ] at hc
  have he : (Fintype.card (ι → Fin 4) : ℝ) * (Fintype.card n : ℝ)^2 ≤
      ∑ x, (W A x).trace.re ^ 2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← mul_assoc, ← pow_two, ← mul_pow]
    exact hc
  apply he.trans
  rw [mul_sum]
  exact sum_le_sum fun x _ => rank_trace_bound _ r (hr (ph ∘ x))

omit [DecidableEq ι] in
private lemma bound_basis (A : ι → Matrix n n ℂ)
    (h : ∑ i, A i * (A i)ᴴ = 1) (r : ℕ)
    (hr : ∀ v : ι → ℂ, (∑ i, v i • A i).rank ≤ r) :
    (Fintype.card n : ℝ)^2 ≤ (Fintype.card ι : ℝ) *
        ((r : ℝ) * ∑ i, ((A i * (A i)ᴴ) * (A i * (A i)ᴴ)).trace.re) := by
  classical
  have hc := cs univ (fun i => (A i * (A i)ᴴ).trace.re)
  rw [basisFirstRe A h, card_univ] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hx : (A i).rank ≤ r := by
    simpa using hr (fun j => if i = j then 1 else 0)
  exact rank_trace_bound (A i) r hx

/-- For *any* complex square tuple with both matrix sums of squares equal
to the identity, the largest scalar rank is at least n(m+1)/(2m).
A finite average over fourth-root phases and over the individual generators
replaces a Gaussian integral. No spectral decomposition, support rank,
averaging identity or probability postulate is supplied by the caller. -/
theorem balanced_rank (A : ι → Matrix n n ℂ)
    (left : ∑ i, A i * (A i)ᴴ = 1) (right : ∑ i, (A i)ᴴ * A i = 1)
    (r : ℕ) (bound : ∀ v : ι → ℂ, (∑ i, v i • A i).rank ≤ r) :
    Fintype.card n * (Fintype.card ι + 1) ≤ 2 * Fintype.card ι * r := by
  have hp := bound_phase A left r bound
  rw [fourthRe A left right] at hp
  have hq := bound_basis A left r bound
  have hpos : (0 : ℝ) < Fintype.card (ι → Fin 4) := by positivity
  rw [mul_left_comm (r : ℝ)] at hp
  have h0 := (mul_le_mul_iff_right₀ hpos).mp hp
  have h1 := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  by_cases hn : Fintype.card n = 0
  · simp [hn]
  have hn' : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have result : (Fintype.card n : ℝ) * (Fintype.card ι + 1 : ℝ) ≤
      2 * (Fintype.card ι : ℝ) * (r : ℝ) := by
    apply (mul_le_mul_iff_right₀ hn').mp
    linarith only [h1,hq]
  exact_mod_cast result

#print axioms Extensions.ObservationRank.rank_trace_bound
#print axioms Extensions.ObservationRank.balanced_rank

end Extensions.ObservationRank
