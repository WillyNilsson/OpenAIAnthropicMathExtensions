import Extensions.Astra0057

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

variable {X : Type} [Primcodable X]

def ageBoundOr (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0)
    (fun i p => ageCodeOr p (f (i+1))) n

theorem ageBoundOr_computable {n : X → ℕ} {f : X → ℕ → ℕ}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => ageBoundOr (n x) (f x)) := by
  let step (x : X) (p : ℕ × ℕ) := ageCodeOr p.2 (f x (p.1+1))
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact ageCodeOr_computable.comp (snd.comp snd)
      (hf.comp fst (Primrec.succ.to_comp.comp (fst.comp snd)))
  exact Computable.nat_rec hn (hf.comp Computable.id (const 0)) hs

theorem ageMixedSat_either (B x p q : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageCodeOr p q) xs ↔
      ageMixedSat B x p xs ∨ ageMixedSat B x q xs :=
  ageIndexSat_or (ageMixedAtom B x) p q xs

theorem ageMixedSat_boundOr (B x n : ℕ) (f : ℕ → ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageBoundOr n f) xs ↔
      ∃ i ≤ n, ageMixedSat B x (f i) xs := by
  induction n with
  | zero => simp [ageBoundOr]
  | succ n ih =>
    change ageMixedSat B x (ageCodeOr (ageBoundOr n f) (f (n+1))) xs ↔ _
    rw [ageMixedSat_either,ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n+1,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases he : i = n+1
      · subst i
        exact Or.inr h
      exact Or.inl ⟨i,by omega,h⟩

def ageFreshEx (n z : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) z (fun _ p => ageCodeEx p) n

theorem ageFreshEx_computable : Computable₂ ageFreshEx := by
  let step (_ : ℕ × ℕ) (p : ℕ × ℕ) := ageCodeEx p.2
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact ageCodeEx_computable.comp (snd.comp snd)
  apply Computable₂.mk
  exact Computable.nat_rec fst snd hs

theorem ageFreshEx_step (n z : ℕ) :
    ageFreshEx (n+1) z = ageFreshEx n (ageCodeEx z) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ageCodeEx ih

theorem ageMixedSat_freshEx (B x n z : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageFreshEx n z) xs ↔
      ∃ us : List ℕ, us.length = n ∧ ageMixedSat B x z (us ++ xs) := by
  induction n generalizing z with
  | zero => simp [ageFreshEx]
  | succ n ih =>
    rw [ageFreshEx_step,ih]
    constructor
    · rintro ⟨us,hu,h⟩
      obtain ⟨i,hi⟩ := (ageIndexSat_ex (ageMixedAtom B x) z (us ++ xs)).mp h
      exact ⟨i :: us,by rw [List.length_cons,hu],hi⟩
    · rintro ⟨us,hu,h⟩
      cases us with
      | nil => simp at hu
      | cons i us =>
        refine ⟨us,Nat.succ.inj hu,?_⟩
        exact (ageIndexSat_ex (ageMixedAtom B x) z (us ++ xs)).mpr ⟨i,h⟩

def ageValueSweep (z d : ℕ) (s : ℕ × ℕ) (p : AgeMixed) : ℕ :=
  ageBoundOr z fun n =>
    ageBoundOr (d * agePeriod (z+1)) fun r =>
      ageFreshEx n (ageGuarded n (d + (1-d)) (ageNumerator r s p) z)

theorem ageValueSweep_computable {z d : X → ℕ} {s : X → ℕ × ℕ}
    {p : X → AgeMixed} (hz : Computable z) (hd : Computable d)
    (hs : Computable s) (hp : Computable p) :
    Computable (fun x => ageValueSweep (z x) (d x) (s x) (p x)) := by
  have hb := Primrec.nat_mul.to_comp.comp hd
    (agePeriod_computable.comp (Primrec.succ.to_comp.comp hz))
  have hd' := Primrec.nat_add.to_comp.comp hd
    (Primrec.nat_sub.to_comp.comp (const 1) hd)
  unfold ageValueSweep
  refine ageBoundOr_computable hz ?_
  apply Computable₂.mk
  refine ageBoundOr_computable (hb.comp fst) ?_
  apply Computable₂.mk
  have hx : Computable (fun u : (X × ℕ) × ℕ => u.1.1) := fst.comp fst
  have hn : Computable (fun u : (X × ℕ) × ℕ => u.1.2) := snd.comp fst
  exact ageFreshEx_computable.comp hn (ageGuarded_computable hn (hd'.comp hx)
    (ageNumerator_computable snd (hs.comp hx) (hp.comp hx)) (hz.comp hx))

theorem ageMixedSat_valueSweep (B x z d : ℕ) (s : ℕ × ℕ)
    (p : AgeMixed) (xs : List ℕ) :
    ageMixedSat B x (ageValueSweep z d s p) xs ↔
      ∃ us : List ℕ, us.length ≤ z ∧ ∃ r ≤ d * agePeriod (z+1),
        ∃ y : ℕ, (r : ℤ) + ageDiff s * ageMixedEval B p x (us ++ xs) =
          ((d + (1-d) : ℕ) : ℤ) * y ∧
          ageMixedSat B (Nat.pair y x) z xs := by
  have hd : 0 < d + (1-d) := by omega
  simp only [ageValueSweep,ageMixedSat_boundOr,ageMixedSat_freshEx]
  constructor
  · rintro ⟨n,hn,r,hr,us,hu,h⟩
    subst n
    refine ⟨us,hn,r,hr,?_⟩
    simpa only [ageMixedSat_guarded B x z us xs hd,ageMixedEval_numerator] using h
  · rintro ⟨us,hu,r,hr,h⟩
    refine ⟨us.length,hu,r,hr,us,rfl,?_⟩
    simpa only [ageMixedSat_guarded B x z us xs hd,ageMixedEval_numerator] using h

def ageValueEx (z : ℕ) : ℕ :=
  ageCodeOr (ageValueSweep z 1 (0,0) (ageMixedNat 0))
    (ageBoundOr z fun i =>
      let s := ageAffineHead (ageReadTest i).2.1
      let p := ageMixedTail (ageReadTest i).2
      ageCodeOr (ageValueSweep z (s.1-s.2) (0,1) p)
        (ageValueSweep z (s.2-s.1) (1,0) p))

theorem ageMixedSat_valueEx (B x z : ℕ) (xs : List ℕ) :
    ageMixedSat B x (ageValueEx z) xs ↔
      ∃ y : ℕ, ageMixedSat B (Nat.pair y x) z xs := by
  simp only [ageValueEx,ageMixedSat_either,ageMixedSat_boundOr,ageMixedSat_valueSweep]
  constructor
  · rintro (h | ⟨i,_,h | h⟩)
    all_goals
      obtain ⟨_,_,_,_,y,_,hy⟩ := h
      exact ⟨y,hy⟩
  · intro h
    let y := Nat.find h
    have hy : ageMixedSat B (Nat.pair y x) z xs := Nat.find_spec h
    have hq := agePeriod_pos (z+1)
    by_cases hl : y < agePeriod (z+1)
    · left
      refine ⟨[],Nat.zero_le z,y,by simpa only [one_mul] using hl.le,y,?_,hy⟩
      simp [ageDiff]
    have hlt : y - agePeriod (z+1) < y := by omega
    have hn := Nat.find_min h hlt
    obtain ⟨i,hi,us,hu,_,hc⟩ := ageMixed_boundary B x z y xs
      (by omega) (fun he => hn (he.mp hy))
    refine Or.inr ⟨i,hi,?_⟩
    rcases ageCrosses_residual _ _ _ _ hc with ⟨hd,r,hr,he⟩ | ⟨hd,r,hr,he⟩
    · left
      refine ⟨us,hu,r,hr,y,?_,hy⟩
      rw [Nat.sub_eq_zero_of_le hd,Nat.add_zero,
        show ageDiff (0,1) = -1 by decide,neg_one_mul,← sub_eq_add_neg]
      exact he
    · right
      refine ⟨us,hu,r,hr,y,?_,hy⟩
      rw [Nat.sub_eq_zero_of_le hd,Nat.add_zero,
        show ageDiff (1,0) = 1 by decide,one_mul]
      exact he

end
end FixedQuery.Astra
