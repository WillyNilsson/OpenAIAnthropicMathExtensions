import Extensions.BellWalsh

/-!
# Physical channel preparation of an arbitrary feasible Boolean sign law

The only data assumptions are nonnegativity, subnormalization and the
unnormalized Walsh one-norm budget. Matrix positivity, constant diagonals,
uniform absolute rows and the exact output Bell spectrum are derived.
-/

noncomputable section

namespace Extensions.BellWalshChannel

open Matrix Finset BellCompletion BellChannelInput BellPPTChannel BellWalsh
open scoped MatrixOrder ComplexOrder ComplexConjugate

variable {n : ℕ}

theorem added_row_zero {C : Matrix (Word n) (Word n) ℝ}
    {Y : Mat (Word n × Word n)}
    (heq : ∀ i j, Y (i,i) (j,j) = (C i j : ℂ))
    (hoff : ∀ p q, p ≠ q → Y p q = core C p q)
    (z : Word n) (v : Word n × Word n) :
    (Y - core C) (z,z) v = 0 := by
  by_cases hv : v.1 = v.2
  · rcases v with ⟨a,b⟩
    dsimp at hv
    subst b
    simp [Matrix.sub_apply, heq, core]
  · have hne : (z,z) ≠ v := by
      intro h
      rw [← h] at hv
      exact hv rfl
    rw [Matrix.sub_apply, hoff _ _ hne, sub_self]

theorem projector_mul_added_zero {C : Matrix (Word n) (Word n) ℝ}
    {Y : Mat (Word n × Word n)}
    (heq : ∀ i j, Y (i,i) (j,j) = (C i j : ℂ))
    (hoff : ∀ p q, p ≠ q → Y p q = core C p q) (s : Word n) :
    bellProjector s * (Y - core C) = 0 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hab : a = b
  · subst b
    rw [added_row_zero heq hoff]
    exact mul_zero _
  · simp [bellProjector_apply, hab]

/-- Every feasible nonnegative subnormalized Boolean sign law is the exact
Bell-sign law of an output of a completely PPT-preserving channel. The
positive added mass is orthogonal to every Bell-sign projector. -/
theorem formation_channel {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (hn : 0 < n) (q : Word n → ℝ)
    (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1)
    (hbudget : fourierBudget q ≤ (Fintype.card K : ℝ)) :
    ∃ L : PPTChannel (K := K) (I := Word n),
      0 ≤ L.map bell ∧ Third.rt (L.map bell) = 1 ∧
      0 ≤ L.map bell - mixture q ∧
      (∀ s, bellProjector s * (L.map bell - mixture q) = 0) ∧
      (∀ s, born (L.map bell) s = q s) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ha : 0 ≤ (∑ s, q s) / dimension n :=
    div_nonneg (Finset.sum_nonneg fun s _ => hq s) (dimension_pos n).le
  have hm : (Fintype.card (Word n) : ℝ) * ((∑ s, q s) / dimension n) ≤ 1 := by
    rw [card_word_real]
    have he : dimension n * ((∑ s, q s) / dimension n) = ∑ s, q s := by
      field_simp [(dimension_pos n).ne']
    rwa [he]
  have hb : budget (coefficient q) ≤ (Fintype.card K : ℝ) := by
    rwa [coefficient_budget]
  obtain ⟨L,hpos,htr,heq,hadd,hoff⟩ :=
    BellPPTChannel.formation_channel (K := K) (coefficient q) (coefficient_nonneg q hq)
      (coefficient_symm q) (coefficient_diagonal q) ha (coefficient_rows q) hm hb
  have hD : 0 ≤ L.map bell - mixture q := by rwa [mixture_eq_core]
  have hPD : ∀ s, bellProjector s * (L.map bell - mixture q) = 0 := by
    intro s
    rw [mixture_eq_core]
    exact projector_mul_added_zero heq hoff s
  refine ⟨L,hpos,htr,hD,hPD,?_⟩
  intro s
  have he : bellProjector s * L.map bell = bellProjector s * mixture q := by
    apply sub_eq_zero.mp
    simpa only [mul_sub] using hPD s
  change Third.rt (bellProjector s * L.map bell) = q s
  rw [he]
  exact born_mixture q s

/-- Natural-number resource dimension version; dimension one is included. -/
theorem formation_channel_fin (hn : 0 < n) (M : ℕ) (hM : 1 ≤ M)
    (q : Word n → ℝ) (hq : ∀ s, 0 ≤ q s) (hmass : ∑ s, q s ≤ 1)
    (hbudget : fourierBudget q ≤ (M : ℝ)) :
    ∃ L : PPTChannel (K := Fin M) (I := Word n),
      0 ≤ L.map bell ∧ Third.rt (L.map bell) = 1 ∧
      0 ≤ L.map bell - mixture q ∧
      (∀ s, bellProjector s * (L.map bell - mixture q) = 0) ∧
      (∀ s, born (L.map bell) s = q s) := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact formation_channel hn q hq hmass (by simpa using hbudget)

end Extensions.BellWalshChannel
