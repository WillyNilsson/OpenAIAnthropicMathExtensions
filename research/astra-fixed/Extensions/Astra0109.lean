import Extensions.Astra0108

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Raw

variable {X A : Type} [Primcodable X] [Primcodable A]

theorem line_list_bounded {u : X → ℕ} (hu : Computable u)
    {g : X × ℕ → List A} (hg : Computable g)
    (unique : ∀ p, (g p).Nodup)
    (separate : ∀ x i j y, y ∈ g (x,i) → y ∈ g (x,j) → i = j) :
    ∃ L : X → List A, Computable L ∧ ∀ x, (L x).Nodup ∧
      ∀ y, y ∈ L x ↔ ∃ i < u x, y ∈ g (x,i) := by
  let step (x : X) (p : ℕ × List A) := p.2 ++ g (x,p.1)
  have hs : Computable₂ step :=
    Primrec.list_append.to_comp.comp (snd.comp snd)
      (hg.comp (fst.pair (fst.comp snd)))
  refine ⟨_,nat_rec hu (const []) hs,fun x => ?_⟩
  let run (k : ℕ) := Nat.rec (motive := fun _ => List A) []
    (fun i l => step x (i,l)) k
  suffices aux : ∀ k, (run k).Nodup ∧
      ∀ y, y ∈ run k ↔ ∃ i < k, y ∈ g (x,i) from aux (u x)
  intro k
  induction k with
  | zero => simp [run]
  | succ k ih =>
    change (run k ++ g (x,k)).Nodup ∧
      ∀ y, y ∈ run k ++ g (x,k) ↔ ∃ i < k+1, y ∈ g (x,i)
    refine ⟨List.nodup_append.mpr ⟨ih.1,unique _,?_⟩,?_⟩
    · intro y hy w hw eq
      subst w
      obtain ⟨i,hi,hit⟩ := (ih.2 y).mp hy
      exact (Nat.ne_of_lt hi) (separate x i k y hit hw)
    · intro y
      rw [List.mem_append,ih.2]
      constructor
      · rintro (⟨i,hi,hit⟩ | hit)
        · exact ⟨i,by omega,hit⟩
        · exact ⟨k,by omega,hit⟩
      · rintro ⟨i,hi,hit⟩
        by_cases e : i = k
        · subst i
          exact Or.inr hit
        · exact Or.inl ⟨i,by omega,hit⟩

theorem line_vector_list (n : ℕ)
    (P : X → Vec n → Prop) (label : X → Vec n → A)
    (inj : ∀ x a b, P x a → P x b → label x a = label x b → a = b)
    {u : X → ℕ} (hu : Computable u)
    (eff : ∀ (Y : Type) [Primcodable Y] (f : Y → X) (a : Y → Vec n),
      Computable f → (∀ j, Computable (fun y => a y j)) →
      ComputablePred (fun y => P (f y) (a y)) ∧
        Computable (fun y => label (f y) (a y))) :
    ∃ L : X → List A, Computable L ∧ ∀ x, (L x).Nodup ∧
      ∀ y, y ∈ L x ↔ ∃ a : Vec n,
        (∀ j, a j < u x) ∧ P x a ∧ label x a = y := by
  induction n generalizing X with
  | zero =>
    let a : Vec 0 := fun _ => 0
    obtain ⟨hp,hf⟩ := eff X (fun x => x) (fun _ => a)
      Computable.id (fun _ => const 0)
    let L (x : X) := cond (decide (P x a)) [label x a] []
    have hc : Computable L :=
      Computable.cond hp.decide
        (Primrec.list_cons.to_comp.comp hf (const [])) (const [])
    refine ⟨L,hc,fun x => ⟨?_,?_⟩⟩
    · by_cases h : P x a <;> simp [L,h]
    · intro y
      have hm : y ∈ L x ↔ P x a ∧ label x a = y := by
        by_cases h : P x a <;> simp [L,h,eq_comm]
      rw [hm]
      constructor
      · exact fun h => ⟨a,fun j => Fin.elim0 j,h⟩
      · rintro ⟨b,_,hb⟩
        have he : b = a := funext fun j => Fin.elim0 j
        rw [he] at hb
        exact hb
  | succ n ih =>
    let Q (p : X × ℕ) (a : Vec n) := P p.1 (lineCons p.2 a)
    let tag (p : X × ℕ) (a : Vec n) := label p.1 (lineCons p.2 a)
    have hi : ∀ p a b, Q p a → Q p b → tag p a = tag p b → a = b := by
      intro p a b ha hb he
      have eq := inj p.1 (lineCons p.2 a) (lineCons p.2 b) ha hb he
      funext j
      simpa [lineCons] using congrFun eq j.succ
    obtain ⟨g,hg,spec⟩ := ih Q tag hi (hu.comp fst) (by
      intro Y _ f a hf ha
      refine eff Y (fun y => (f y).1) (fun y => lineCons (f y).2 (a y))
        (fst.comp hf) ?_
      intro j
      cases j using Fin.cases with
      | zero => simpa [lineCons] using snd.comp hf
      | succ j => simpa [lineCons] using ha j)
    have disjoint : ∀ x i j y, y ∈ g (x,i) → y ∈ g (x,j) → i = j := by
      intro x i j y hy hz
      obtain ⟨a,_,ha,ea⟩ := ((spec (x,i)).2 y).mp hy
      obtain ⟨b,_,hb,eb⟩ := ((spec (x,j)).2 y).mp hz
      have eq := inj x (lineCons i a) (lineCons j b) ha hb (ea.trans eb.symm)
      simpa [lineCons] using congrFun eq 0
    obtain ⟨L,hL,ok⟩ := line_list_bounded hu hg (fun p => (spec p).1) disjoint
    refine ⟨L,hL,fun x => ⟨(ok x).1,fun y => ((ok x).2 y).trans ?_⟩⟩
    constructor
    · rintro ⟨i,hix,hit⟩
      obtain ⟨a,ha,hp,he⟩ := ((spec (x,i)).2 y).mp hit
      refine ⟨lineCons i a,?_,hp,he⟩
      intro j
      cases j using Fin.cases with
      | zero => simpa [lineCons] using hix
      | succ j => simpa [lineCons] using ha j
    · rintro ⟨a,ha,hp,he⟩
      refine ⟨a 0,ha 0,((spec (x,a 0)).2 y).mpr
        ⟨fun j => a j.succ,fun j => ha j.succ,?_⟩⟩
      have eq : lineCons (a 0) (fun j : Fin n => a j.succ) = a := by
        funext j
        cases j using Fin.cases <;> simp [lineCons]
      change P x (lineCons (a 0) (fun j : Fin n => a j.succ)) ∧
        label x (lineCons (a 0) (fun j : Fin n => a j.succ)) = y
      rw [eq]
      exact ⟨hp,he⟩

end
end FixedQuery.Astra
