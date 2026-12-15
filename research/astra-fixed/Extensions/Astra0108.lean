import Extensions.Astra0107

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Local

variable {I V J : Type} {B : Blocks I}

def echoRowValue (a b : ℕ) (o : J) (c : J → ℤ) (z : ℤ)
    (ρ : J → Point) (S : Finset J) : ℤ :=
  (if o ∈ S then z else 0) + echoLinear a b S c ρ

theorem echoRowValue_split (a b : ℕ) (o : J) (c : J → ℤ) (z : ℤ)
    (ρ : J → Point) {L S : Finset J} (sub : L ⊆ S) :
    echoRowValue a b o c z ρ (SDiff.sdiff S L) + echoRowValue a b o c z ρ L =
      echoRowValue a b o c z ρ S := by
  have sum : echoLinear a b (SDiff.sdiff S L) c ρ + echoLinear a b L c ρ =
      echoLinear a b S c ρ := by
    unfold echoLinear
    exact Finset.sum_sdiff sub
  unfold echoRowValue
  rw [add_add_add_comm,sum]
  by_cases h : o ∈ L
  · simp [h,sub h]
  · simp [h]

def EchoGapDominates (p : J → ℕ) (val : Finset J → ℤ)
    (S : Finset J) : Prop :=
  ∀ L G : Finset J, L ⊆ S → G ⊆ S → L.Nonempty →
    Separation.Gap p L G → val G ≠ 0 → (val L).natAbs < (val G).natAbs

theorem EchoGapDominates.mono {p : J → ℕ} {val : Finset J → ℤ}
    {S T : Finset J} (h : EchoGapDominates p val S) (sub : T ⊆ S) :
    EchoGapDominates p val T :=
  fun L G hl hg => h L G (hl.trans sub) (hg.trans sub)

theorem echoAllRows_sat (l : List J) (f : J → Formula B V)
    (x : I) (ρ : V → Point) :
    (echoAllRows l f).sat x ρ ↔ ∀ i ∈ l, (f i).sat x ρ := by
  induction l with
  | nil => simp [echoAllRows,Formula.sat,Word.sat]
  | cons i l ih =>
    change ((f i).sat x ρ ∧ (echoAllRows l f).sat x ρ) ↔ _
    simp [ih]

theorem echoRowCases_sat (q : Formula B V) (l : List J)
    (f : J → Formula B V) (x : I) (ρ : V → Point) :
    (q.disj (.neg (echoAllRows l fun i => .neg (f i)))).sat x ρ ↔
      q.sat x ρ ∨ ∃ i ∈ l, (f i).sat x ρ := by
  rw [Formula.sat_disj]
  apply or_congr Iff.rfl
  rw [Formula.sat,echoAllRows_sat]
  constructor
  · intro no
    by_contra miss
    exact no (fun i hi hit => miss ⟨i,hi,hit⟩)
  · rintro ⟨i,hi,hit⟩ no
    exact no i hi hit

theorem echoGapFormula_sat (v : J → V) (L G : Finset J)
    (x : I) (ρ : V → Point) :
    (echoGapFormula B v L G).sat x ρ ↔
      Separation.Gap (fun i => (ρ (v i)).block) L G := by
  simp only [echoGapFormula,echoAllRows_sat,Finset.mem_toList,Separation.Gap]
  refine forall_congr' fun i => forall_congr' fun _ =>
    forall_congr' fun u => forall_congr' fun _ => ?_
  rw [Formula.sat,Word.sat,Word.sat_leAdd]
  exact Nat.not_le

theorem echoLocalSign_sat (a b : ℕ) (S : Finset J) (hs : S.Nonempty)
    (o : J) (v : J → V) (c : J → ℤ) (z : I → ℤ) (d : Bool)
    (x : I) (ρ : V → Point) (origin : (ρ (v o)).block = 0) :
    (echoLocalSign B a b S hs o v c z d).sat x ρ ↔
      echoSpan S (ρ ∘ v) ∧
        Separation.Row.side d (echoRowValue a b o c (z x) (ρ ∘ v) S) := by
  by_cases ho : o ∈ S
  · simp [echoLocalSign,ho,Formula.sat,echoOriginAtom,origin,echoRowValue]
  · simp [echoLocalSign,ho,Formula.sat,echoCoreAtom,echoRowValue]

theorem echoRowCover (ρ : J → Point) (S : Finset J) (P : Prop) :
    (echoSpan S ρ ∧ P ∨ ∃ L ∈ echoParts S,
      Separation.Gap (fun i => (ρ i).block) L (SDiff.sdiff S L) ∧ P) ↔ P := by
  constructor
  · rintro (⟨_,h⟩ | ⟨_,_,_,h⟩) <;> exact h
  · intro h
    by_cases tight : echoSpan S ρ
    · exact Or.inl ⟨tight,h⟩
    obtain ⟨L,sub,lo,hi,gap⟩ :=
      Separation.split (p := fun i => (ρ i).block) (S := S) tight
    exact Or.inr ⟨L,Finset.mem_filter.mpr
      ⟨Finset.mem_ssubsets.mpr sub,lo,hi⟩,gap,h⟩

theorem echoRowLex (d : Bool) (u w : ℤ)
    (mag : w ≠ 0 → u.natAbs < w.natAbs) :
    (Separation.Row.side d w ∧
      (¬ Separation.Row.side (!d) w ∨ Separation.Row.side d u)) ↔
      Separation.Row.side d (w+u) := by
  cases d <;> simp [Separation.Row.side] <;> omega

theorem echoRowTree_sat (a b : ℕ) (o : J) (v : J → V)
    (c : J → ℤ) (z : I → ℤ) (x : I) (ρ : V → Point)
    (origin : (ρ (v o)).block = 0)
    (n : ℕ) (S : Finset J) (d : Bool) (hs : S.Nonempty)
    (fuel : S.card ≤ n)
    (dom : EchoGapDominates (fun i => (ρ (v i)).block)
      (echoRowValue a b o c (z x) (ρ ∘ v)) S) :
    (echoRowTree B a b o v c z n S d).sat x ρ ↔
      Separation.Row.side d (echoRowValue a b o c (z x) (ρ ∘ v) S) := by
  induction n generalizing S d with
  | zero =>
    have := Finset.card_pos.mpr hs
    omega
  | succ n ih =>
    rw [echoRowTree,dif_pos hs,echoRowCases_sat,
      echoLocalSign_sat a b S hs o v c z d x ρ origin]
    simp only [Finset.mem_toList]
    refine Iff.trans ?_ (echoRowCover (ρ ∘ v) S _)
    refine or_congr Iff.rfl (exists_congr fun L => ?_)
    apply and_congr_right
    intro hL
    obtain ⟨low,lo,hi⟩ := Finset.mem_filter.mp hL
    have sub := Finset.mem_ssubsets.mp low
    have smaller : SDiff.sdiff S L ⊂ S := by
      refine ⟨Finset.sdiff_subset,?_⟩
      intro back
      obtain ⟨i,hiL⟩ := lo
      exact (Finset.mem_sdiff.mp (back (sub.1 hiL))).2 hiL
    have recSat (T : Finset J) (st : T ⊂ S) (ne : T.Nonempty) (e : Bool) :
        (echoRowTree B a b o v c z n T e).sat x ρ ↔
          Separation.Row.side e (echoRowValue a b o c (z x) (ρ ∘ v) T) := by
      have lt := Finset.card_lt_card st
      exact ih T e ne (by omega) (dom.mono st.1)
    rw [Formula.sat,echoGapFormula_sat]
    apply and_congr_right
    intro gap
    rw [Formula.sat,Formula.sat_disj,Formula.sat,
      recSat _ smaller hi d,recSat _ smaller hi (!d),recSat _ sub lo d,
      ← echoRowValue_split a b o c (z x) (ρ ∘ v) sub.1]
    exact echoRowLex d _ _
      (dom L (SDiff.sdiff S L) sub.1 Finset.sdiff_subset lo gap)

end
end FixedQuery.Astra
