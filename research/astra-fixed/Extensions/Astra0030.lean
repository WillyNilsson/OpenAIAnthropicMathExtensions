import Extensions.Astra0029

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Eliminate

variable {A R J : Type} {n B : ℕ}

def LineNames (f : (A → ℤ) → ℤ) : Prop :=
  ∃ t : Term Empty A Empty, ∀ ρ, lineTermValue t ρ Empty.elim = f ρ

def LineDefines (P : (A → ℤ) → Prop) : Prop :=
  ∃ p : Query Empty Empty A Empty, ∀ ρ,
    p.sat Empty.elim Empty.elim ρ Empty.elim ↔ P ρ

theorem line_names_var (i : A) : LineNames (fun ρ => ρ i) :=
  ⟨.var i,fun _ => rfl⟩

theorem line_names_scale (c : ℤ) {f : (A → ℤ) → ℤ} (h : LineNames f) :
    LineNames (fun ρ => c * f ρ) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨.scale c t,fun ρ => congrArg (fun z => c * z) (ht ρ)⟩

theorem line_names_sum (s : Finset J) (f : J → (A → ℤ) → ℤ)
    (h : ∀ j, LineNames (f j)) :
    LineNames (fun ρ => ∑ j ∈ s, f j ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.lit 0,fun ρ => ?_⟩
    change (0 : ℤ) = ∑ j ∈ (∅ : Finset J), f j ρ
    simp
  | @insert i s hi ih =>
    obtain ⟨t,ht⟩ := h i
    obtain ⟨u,hu⟩ := ih
    refine ⟨.add t u,fun ρ => ?_⟩
    change lineTermValue t ρ Empty.elim + lineTermValue u ρ Empty.elim =
      ∑ j ∈ insert i s, f j ρ
    rw [ht,hu]
    change f i ρ + (∑ j ∈ s, f j ρ) = ∑ j ∈ insert i s, f j ρ
    rw [Finset.sum_insert hi]

theorem line_defines_and {P Q : (A → ℤ) → Prop}
    (h : LineDefines P) (k : LineDefines Q) :
    LineDefines (fun ρ => P ρ ∧ Q ρ) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨.conj p q,fun ρ => and_congr (hp ρ) (hq ρ)⟩

theorem line_defines_le {f g : (A → ℤ) → ℤ}
    (h : LineNames f) (k : LineNames g) :
    LineDefines (fun ρ => f ρ ≤ g ρ) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := k
  refine ⟨.pos (.add u (.scale (-1) t)),fun ρ => ?_⟩
  change 0 ≤ lineTermValue u ρ Empty.elim +
    (-1) * lineTermValue t ρ Empty.elim ↔ f ρ ≤ g ρ
  rw [ht,hu,neg_one_mul]
  omega

theorem line_defines_eq {f g : (A → ℤ) → ℤ}
    (h : LineNames f) (k : LineNames g) :
    LineDefines (fun ρ => f ρ = g ρ) := by
  obtain ⟨p,hp⟩ := line_defines_and (line_defines_le h k) (line_defines_le k h)
  refine ⟨p,fun ρ => (hp ρ).trans ?_⟩
  exact ⟨fun e => le_antisymm e.1 e.2,fun e => ⟨e.le,e.ge⟩⟩

theorem line_defines_all [Fintype J] (P : J → (A → ℤ) → Prop)
    (h : ∀ j, LineDefines (P j)) :
    LineDefines (fun ρ => ∀ j, P j ρ) := by
  classical
  have hs (s : Finset J) : LineDefines (fun ρ => ∀ j ∈ s, P j ρ) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨.pos (.lit 0),fun ρ => ?_⟩
      change (0 : ℤ) ≤ 0 ↔ ∀ j ∈ (∅ : Finset J), P j ρ
      simp
    | @insert i s _ ih =>
      simpa using line_defines_and (h i) ih
  simpa using hs Finset.univ

def lineCons {X : Type} (u : X) (v : Fin n → X) : Fin (n+1) → X :=
  Fin.cases (motive := fun _ => X) u v

theorem line_cons_map {X Y : Type} (f : X → Y) (u : X) (v : Fin n → X) :
    f ∘ lineCons u v = lineCons (f u) (f ∘ v) := by
  funext i
  cases i using Fin.cases <;> simp [lineCons]

theorem line_defines_vector (n : ℕ)
    (P : (A → ℤ) → (Fin n → ℤ) → Prop)
    (h : ∀ (V : Type) (a : A → V) (x : Fin n → V),
      LineDefines (fun ρ => P (ρ ∘ a) (ρ ∘ x))) :
    LineDefines (fun ρ => ∃ x : Fin n → ℕ, P ρ (fun i => (x i : ℤ))) := by
  induction n generalizing A with
  | zero =>
    obtain ⟨p,hp⟩ := h A (fun a => a) Fin.elim0
    refine ⟨p,fun ρ => (hp ρ).trans ?_⟩
    change P ρ (ρ ∘ (Fin.elim0 : Fin 0 → A)) ↔
      ∃ x : Fin 0 → ℕ, P ρ (fun i => (x i : ℤ))
    have he (x : Fin 0 → ℕ) :
        ρ ∘ (Fin.elim0 : Fin 0 → A) = fun i => (x i : ℤ) := by
      funext i
      exact Fin.elim0 i
    constructor
    · intro hx
      refine ⟨fun _ => 0,?_⟩
      rw [he (fun _ => 0)] at hx
      exact hx
    · rintro ⟨x,hx⟩
      rw [he x]
      exact hx
  | succ n ih =>
    let Q (ρ : Option A → ℤ) (y : Fin n → ℤ) :=
      P (ρ ∘ some) (lineCons (ρ none) y)
    have hQ : ∀ (V : Type) (a : Option A → V) (y : Fin n → V),
        LineDefines (fun ρ => Q (ρ ∘ a) (ρ ∘ y)) := by
      intro V a y
      obtain ⟨p,hp⟩ := h V (a ∘ some) (lineCons (a none) y)
      refine ⟨p,fun ρ => (hp ρ).trans ?_⟩
      change P (ρ ∘ a ∘ some) (ρ ∘ lineCons (a none) y) ↔
        P (ρ ∘ a ∘ some) (lineCons (ρ (a none)) (ρ ∘ y))
      rw [line_cons_map]
    obtain ⟨p,hp⟩ := ih Q hQ
    refine ⟨.value p,fun ρ => ?_⟩
    rw [Query.sat]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx⟩ := (hp _).mp hy
      refine ⟨lineCons y x,?_⟩
      change P ρ ((fun k : ℕ => (k : ℤ)) ∘ lineCons y x)
      rw [line_cons_map]
      exact hx
    · rintro ⟨x,hx⟩
      refine ⟨x 0,(hp _).mpr ⟨fun i => x i.succ,?_⟩⟩
      change P ρ (lineCons (x 0 : ℤ) (fun i : Fin n => (x i.succ : ℤ)))
      have he : lineCons (x 0 : ℤ) (fun i : Fin n => (x i.succ : ℤ)) =
          fun i => (x i : ℤ) := by
        funext i
        cases i using Fin.cases <;> simp [lineCons]
      rw [he]
      exact hx

def lineSystem (M : R → Fin n → ℤ) (col : J → Fin n)
    (ρ : R ⊕ Option J → ℤ) (v : Fin n → ℤ) : Prop :=
  (∀ i, (∑ j, M i j * v j) = ρ (.inl i)) ∧
  (∀ k, v (col k) = ρ (.inr (some k))) ∧
  ρ (.inr none) ≤ ∑ j, v j

theorem line_stable_projection [Fintype R] [Fintype J] (hB : 2 ≤ B)
    (M : R → Fin n → ℤ) (col : J → Fin n) :
    LineStable B (fun ρ => ∃ x : Fin n → ℕ,
      lineSystem M col ρ (fun i => (x i : ℤ))) := by
  have hd : LineDefines (fun ρ => ∃ x : Fin n → ℕ,
      lineSystem M col ρ (fun i => (x i : ℤ))) := by
    apply line_defines_vector n (lineSystem M col)
    intro V a x
    unfold lineSystem
    refine line_defines_and (line_defines_all _ (fun i => ?_))
      (line_defines_and (line_defines_all _ (fun k => ?_)) ?_)
    · exact line_defines_eq
        (line_names_sum Finset.univ (fun j ρ => M i j * ρ (x j))
          (fun j => line_names_scale _ (line_names_var _)))
        (line_names_var (a (.inl i)))
    · exact line_defines_eq (line_names_var (x (col k)))
        (line_names_var (a (.inr (some k))))
    · exact line_defines_le (line_names_var (a (.inr none)))
        (line_names_sum Finset.univ (fun j ρ => ρ (x j))
          (fun j => line_names_var (x j)))
  obtain ⟨p,hp⟩ := hd
  have he := funext fun ρ => propext (hp ρ)
  rw [← he]
  exact line_stable_query hB p Empty.elim

end
end FixedQuery.Astra
