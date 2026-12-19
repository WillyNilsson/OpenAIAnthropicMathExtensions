import Extensions.Astra0101

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def echoScan (f : ℕ → Bool) (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) []
    (fun i l => l ++ cond (f i) [i] []) n

theorem echoScan_succ (f : ℕ → Bool) (n : ℕ) :
    echoScan f (n+1) = echoScan f n ++ cond (f n) [n] [] := rfl

theorem echoScan_mem (f : ℕ → Bool) (n i : ℕ) :
    i ∈ echoScan f n ↔ i < n ∧ f i = true := by
  induction n with
  | zero => simp [echoScan]
  | succ n ih =>
    have last : i ∈ cond (f n) [n] [] ↔ i = n ∧ f n = true := by
      cases h : f n <;> simp
    rw [echoScan_succ,List.mem_append,ih,last]
    constructor
    · rintro (⟨lt,hit⟩ | ⟨rfl,hit⟩)
      · exact ⟨by omega,hit⟩
      · exact ⟨by omega,hit⟩
    · rintro ⟨lt,hit⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | h
      · exact Or.inl ⟨h,hit⟩
      · exact Or.inr ⟨h,h ▸ hit⟩

theorem echoScan_extend {f : ℕ → Bool} {m n : ℕ}
    (le : m ≤ n) (stop : ∀ i, f i = true → i < m) :
    echoScan f n = echoScan f m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => rfl
  | succ k ih =>
    have miss : f (m+k) = false := by
      cases h : f (m+k) with
      | false => rfl
      | true => exact ((stop _ h).not_ge (Nat.le_add_right _ _)).elim
    rw [Nat.add_succ,echoScan_succ,miss,cond_false,List.append_nil,
      ih (Nat.le_add_right m k)]

theorem echoScan_shift {f g : ℕ → Bool} {m n j : ℕ}
    (src : ∀ i, f i = true → i < m)
    (dst : ∀ i, g i = true → i < n)
    (image : ∀ i, g i = true ↔ ∃ u, f u = true ∧ i = u+j) :
    echoScan g n = (echoScan f m).map (fun i => i+j) := by
  have empty : echoScan g j = [] := by
    cases h : echoScan g j with
    | nil => rfl
    | cons i l =>
      have mem : i ∈ echoScan g j := by rw [h]; simp
      obtain ⟨lt,hit⟩ := (echoScan_mem g j i).mp mem
      obtain ⟨u,_,eq⟩ := (image i).mp hit
      omega
  have bits (i : ℕ) : g (i+j) = f i := by
    rw [Bool.eq_iff_iff,image]
    constructor
    · rintro ⟨u,hit,eq⟩
      exact (Nat.add_right_cancel eq).symm ▸ hit
    · exact fun hit => ⟨i,hit,rfl⟩
  have aux (k : ℕ) :
      echoScan g (k+j) = (echoScan f k).map (fun i => i+j) := by
    induction k with
    | zero => rw [Nat.zero_add,empty]; rfl
    | succ k ih =>
      rw [show k+1+j = k+j+1 by omega,echoScan_succ,echoScan_succ,
        List.map_append,ih,bits]
      cases f k <;> rfl
  calc
    _ = echoScan g (m+n+j) := (echoScan_extend (by omega) dst).symm
    _ = (echoScan f (m+n)).map (fun i => i+j) := aux (m+n)
    _ = _ := by rw [echoScan_extend (Nat.le_add_right m n) src]

theorem echoScan_comp {X : Type} [Primcodable X]
    {f : X → ℕ → Bool} {n : X → ℕ}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun x => echoScan (f x) (n x) := by
  let step (x : X) (p : ℕ × List ℕ) :=
    p.2 ++ cond (f x p.1) [p.1] []
  have hs : Computable₂ step := by
    apply Computable₂.mk
    exact Primrec.list_append.to_comp.comp (snd.comp snd)
      (Computable.cond (hf.comp fst (fst.comp snd))
        (Primrec.list_cons.to_comp.comp (fst.comp snd) (const [])) (const []))
  exact Computable.nat_rec hn (const []) hs

def echoSliceBit (a q x y i : ℕ) : Bool :=
  decide (a^x ≤ q^i) && decide (q^i+1 ≤ a^y)

def echoExponentList (a q x y : ℕ) : List ℕ :=
  echoScan (echoSliceBit a q x y) (a^y)

theorem echoSliceBit_spec (a q x y i : ℕ) :
    echoSliceBit a q x y i = true ↔ EchoSlice a q x y i := by
  simp only [echoSliceBit,Bool.and_eq_true,decide_eq_true_iff]
  rfl

theorem echoSliceBit_stop {a q x y : ℕ} (hq : 2 ≤ q) (i : ℕ)
    (hit : echoSliceBit a q x y i = true) : i < a^y := by
  have hi := ((echoSliceBit_spec a q x y i).mp hit).2
  have le := (echoTwoPow i).trans (Nat.pow_le_pow_left hq i)
  omega

theorem echoExponentList_mem {a q x y i : ℕ} (hq : 2 ≤ q) :
    i ∈ echoExponentList a q x y ↔ EchoSlice a q x y i := by
  rw [echoExponentList,echoScan_mem,← echoSliceBit_spec]
  exact ⟨And.right,fun hit => ⟨echoSliceBit_stop hq i hit,hit⟩⟩

theorem echoExponentList_comp (a q : ℕ) :
    Computable₂ (echoExponentList a q) := by
  apply Computable₂.mk
  have hf : Computable₂ (fun p : ℕ × ℕ => echoSliceBit a q p.1 p.2) := by
    apply Computable₂.mk
    have power := (ageRadixPower_computable q).comp
      (show Computable (fun p : (ℕ × ℕ) × ℕ => p.2) from snd)
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp
        ((ageRadixPower_computable a).comp (fst.comp fst)) power)
      (Primrec.nat_le.decide.to_comp.comp (Primrec.succ.to_comp.comp power)
        ((ageRadixPower_computable a).comp (snd.comp fst)))
  exact echoScan_comp ((ageRadixPower_computable a).comp snd) hf

theorem EchoWindowIso.enumerate {a q D x y u v j : ℕ}
    (copy : EchoWindowIso a q D x y u v j) (hq : 2 ≤ q) :
    echoExponentList a q u v =
      (echoExponentList a q x y).map (fun i => i+j) := by
  apply echoScan_shift (echoSliceBit_stop hq) (echoSliceBit_stop hq)
  intro i
  simp only [echoSliceBit_spec,copy.image]

end
end FixedQuery.Astra
