import Extensions.Astra0066

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Direct Raw Numerical

variable {m n B : ℕ} {a : Fin n}
    {A : ℕ → Fin (m+1) → Fin n → ℤ} {s : Fin (m+1) → Bool}

def fibreLiftRow (a : Fin n) (A : ℕ → Fin (m+1) → Fin n → ℤ)
    (s : Fin (m+1) → Bool) (z : ℕ) :
    Option (Fin (m+1)) → Option (Fin n ⊕ Slack.Indices s) → ℤ
  | none, none => -1
  | none, some (.inl j) => if j = a then 1 else 0
  | none, some (.inr _) => 0
  | some _, none => 0
  | some i, some (.inl j) => A z i j
  | some i, some (.inr j) => Slack.coeff s i j

theorem fibreLiftRow_comp (single : SingleEntry a A s)
    (i : Option (Fin (m+1))) (j : Option (Fin n ⊕ Slack.Indices s)) :
    LineInt (fun z => fibreLiftRow a A s z i j) := by
  cases i with
  | none =>
    rcases j with _ | (j | j) <;> exact line_int_const _
  | some i =>
    rcases j with _ | (j | j)
    · exact line_int_const _
    · change LineInt (fun z => A z i j)
      by_cases h : i ≠ 0 ∨ j ≠ a
      · have he : (fun z => A z i j) = (fun _ : ℕ => A 0 i j) :=
          funext fun z => single.2.2 z 0 i j h
        rw [he]
        exact line_int_const _
      · push Not at h
        simp only [h.1,h.2,single.2.1]
        exact line_int_nat Computable.id
    · exact line_int_const _

theorem fibreLift_bijection (single : SingleEntry a A s) :
    ∃ (d : ℕ) (D : AffineBoxData (Option (Fin (m+1))) (Fin n) d),
      Function.Injective D.col ∧
      ∀ B z b, Set.BijOn (fun u => u ∘ D.col) (D.fiber B z b)
        {x | Solves B A s z x ∧ b ≤ x a} := by
  let C := Option (Fin n ⊕ Slack.Indices s)
  let d := Fintype.card C
  let E : C ≃ Fin d := Fintype.equivFin _
  let old (j : Fin n) := E (some (.inl j))
  let D : AffineBoxData (Option (Fin (m+1))) (Fin n) d :=
    { matrix := fun z i j => fibreLiftRow a A s z i (E.symm j)
      col := old
      origin := fun _ i => i.elim 0 (Slack.rhs s)
      slope := fun _ i => i.elim 1 (fun _ => 0)
      matrix_comp := fun i j => fibreLiftRow_comp single i (E.symm j)
      origin_comp := fun _ => line_int_const _
      slope_comp := fun _ => line_int_const _ }
  let sl (u : Vec d) (k : Slack.Indices s) := u (E (some (.inr k)))
  have row (z : ℕ) (i : Fin (m+1)) (u : Vec d) :
      dot (D.matrix z (some i)) u =
        dot (A z i) (u ∘ old) + ∑ k, Slack.coeff s i k * (sl u k : ℤ) := by
    unfold dot
    rw [← E.sum_comp]
    change (∑ j : Option (Fin n ⊕ Slack.Indices s),
      D.matrix z (some i) (E j) * (u (E j) : ℤ)) = _
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp [D,fibreLiftRow,old,sl]
  have last (z : ℕ) (u : Vec d) :
      dot (D.matrix z none) u =
        -(u (E none) : ℤ) + (u (old a) : ℤ) := by
    unfold dot
    rw [← E.sum_comp]
    change (∑ j : Option (Fin n ⊕ Slack.Indices s),
      D.matrix z none (E j) * (u (E j) : ℤ)) = _
    rw [Fintype.sum_option,Fintype.sum_sum_type]
    simp [D,fibreLiftRow,old,ite_mul]
  refine ⟨d,D,?_,fun B z b => ?_⟩
  · intro i j h
    change E (some (.inl i)) = E (some (.inl j)) at h
    exact Sum.inl.inj (Option.some.inj (E.injective h))
  have decomp (u : Vec d) :
      u ∈ D.fiber B z b ↔
        (∀ j, rangeB B ((u ∘ old) j)) ∧ u (old a) = b + u (E none) ∧
        ∀ i, dot (A z i) (u ∘ old) +
          ∑ k, Slack.coeff s i k * (sl u k : ℤ) = Slack.rhs s i := by
    constructor
    · rintro ⟨he,hr⟩
      refine ⟨hr,?_,fun i => ?_⟩
      · have h := he none
        change dot (D.matrix z none) u = 0 + (b : ℤ) * 1 at h
        rw [last] at h
        omega
      · have h := he (some i)
        change dot (D.matrix z (some i)) u = Slack.rhs s i + (b : ℤ) * 0 at h
        simpa only [row,mul_zero,add_zero] using h
    · rintro ⟨hr,hb,he⟩
      refine ⟨fun i => ?_,hr⟩
      cases i with
      | none =>
        change dot (D.matrix z none) u = 0 + (b : ℤ) * 1
        rw [last]
        omega
      | some i =>
        change dot (D.matrix z (some i)) u = Slack.rhs s i + (b : ℤ) * 0
        rw [row,he,mul_zero,add_zero]
  have project (u : Vec d) (hu : u ∈ D.fiber B z b) :
      Solves B A s z (u ∘ old) ∧ b ≤ (u ∘ old) a := by
    obtain ⟨hr,hb,he⟩ := (decomp u).mp hu
    exact ⟨⟨hr,Slack.sound s (fun i => dot (A z i) (u ∘ old)) (sl u) he⟩,
      show b ≤ u (old a) by omega⟩
  refine ⟨fun u hu => project u hu,?_,?_⟩
  · intro u hu v hv h
    change u ∘ old = v ∘ old at h
    obtain ⟨_,ub,us⟩ := (decomp u).mp hu
    obtain ⟨_,vb,vs⟩ := (decomp v).mp hv
    rw [h] at us
    have one := (Slack.convert s (fun i => dot (A z i) (v ∘ old))).mp
      (project v hv).1.2
    have same : sl u = sl v := one.unique us vs
    funext j
    obtain ⟨_|(i|i),rfl⟩ := E.surjective j
    · have ha : u (old a) = v (old a) := congrFun h a
      omega
    · exact congrFun h i
    · exact congrFun same i
  · rintro x ⟨hx,hb⟩
    obtain ⟨y,hy⟩ := ((Slack.convert s (fun i => dot (A z i) x)).mp hx.2).exists
    let u : Vec d := fun j => (E.symm j).elim (x a - b) (Sum.elim x y)
    have ho : u ∘ old = x := by funext j; simp [u,old]
    have hs : sl u = y := by funext j; simp [sl,u]
    have hn : u (E none) = x a - b := by simp [u]
    refine ⟨u,(decomp u).mpr ?_,ho⟩
    have ha : u (old a) = x a := congrFun ho a
    rw [ho,hs,hn,ha]
    exact ⟨hx.1,by omega,hy⟩

end
end FixedQuery.Astra
