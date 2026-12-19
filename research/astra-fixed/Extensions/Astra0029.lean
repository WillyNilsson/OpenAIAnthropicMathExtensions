import Extensions.Astra0028

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

open Eliminate

variable {A I ι β : Type} {B : ℕ}

theorem line_stable_neg {P : (A → ℤ) → Prop} (hp : LineStable B P) :
    LineStable B (fun ρ => ¬ P ρ) := by
  obtain ⟨C,K,hK,key,h⟩ := hp
  refine ⟨C,K,hK,key,?_⟩
  intro t ht l u v hl hu hv he
  exact not_congr (h t ht l u v hl hu hv he)

theorem line_stable_and {P Q : (A → ℤ) → Prop}
    (hp : LineStable B P) (hq : LineStable B Q) :
    LineStable B (fun ρ => P ρ ∧ Q ρ) := by
  obtain ⟨C,K,hK,f,hf⟩ := hp
  obtain ⟨D,L,hL,g,hg⟩ := hq
  refine ⟨C+D,K × L,inferInstance,fun u => (f u,g u),?_⟩
  intro t ht l u v hl hu hv he
  exact and_congr
    (hf t (by omega) l u v hl hu hv (congrArg Prod.fst he))
    (hg t (by omega) l u v hl hu hv (congrArg Prod.snd he))

theorem line_term_indices (p : Term Empty A I) (ρ : A → ℤ) (ν μ : I → ℕ) :
    lineTermValue p ρ ν = lineTermValue p ρ μ := by
  induction p with
  | lit | var => rfl
  | seq s _ => cases s
  | add _ _ ih jh => exact congrArg₂ (fun a b : ℤ => a + b) ih jh
  | scale z _ ih => exact congrArg (fun a : ℤ => z * a) ih

theorem line_form_indices (p : Form Empty Empty A I) (ρ : A → ℤ)
    (ν μ : I → ℕ) :
    p.sat Empty.elim Empty.elim ρ ν ↔ p.sat Empty.elim Empty.elim ρ μ := by
  induction p with
  | pos p =>
    change 0 ≤ lineTermValue p ρ ν ↔ 0 ≤ lineTermValue p ρ μ
    rw [line_term_indices p ρ ν μ]
  | dvd d _ p =>
    change (d : ℤ) ∣ lineTermValue p ρ ν ↔ (d : ℤ) ∣ lineTermValue p ρ μ
    rw [line_term_indices p ρ ν μ]
  | test u _ => cases u
  | neg _ ih => exact not_congr (ih ν μ)
  | conj _ _ ih jh => exact and_congr (ih ν μ) (jh ν μ)
  | ex _ ih => exact exists_congr fun k => ih (push k ν) (push k μ)

theorem line_stable_form (hB : 2 ≤ B) (p : Form Empty Empty A I)
    (ν : I → ℕ) :
    LineStable B (fun ρ => p.sat Empty.elim Empty.elim ρ ν) := by
  induction p with
  | pos p => exact line_stable_pos hB p ν
  | dvd d hd p => exact line_stable_dvd B d hd p ν
  | test u _ => cases u
  | neg _ ih => exact line_stable_neg (ih ν)
  | conj _ _ ih jh => exact line_stable_and (ih ν) (jh ν)
  | ex p ih =>
    have he (ρ : A → ℤ) :
        (Form.ex p).sat Empty.elim Empty.elim ρ ν ↔
          p.sat Empty.elim Empty.elim ρ (push 0 ν) := by
      constructor
      · rintro ⟨k,hk⟩
        exact (line_form_indices p ρ (push k ν) (push 0 ν)).mp hk
      · exact fun h => ⟨0,h⟩
    simp only [he]
    exact ih (push 0 ν)

theorem line_stable_query (hB : 2 ≤ B) (p : Query Empty Empty A I)
    (ν : I → ℕ) :
    LineStable B (fun ρ => p.sat Empty.elim Empty.elim ρ ν) := by
  have he : (fun ρ => p.sat Empty.elim Empty.elim ρ ν) =
      (fun ρ => p.compile.sat Empty.elim Empty.elim ρ ν) :=
    funext fun ρ => propext (Query.sat_compile Empty.elim Empty.elim ρ ν p).symm
  rw [he]
  exact line_stable_form hB p.compile ν

def lineEnv (B : ℕ) (a : A → ℤ) (x : ι → ℕ) : A ⊕ ι → ℤ :=
  Sum.elim a (fun i => ((x i * B ^ x i : ℕ) : ℤ))

theorem line_stable_transport (hB : 2 ≤ B)
    {P : (A ⊕ ι → ℤ) → Prop} (hp : LineStable B P)
    (a : β → A → ℤ) (cost : β → ℕ)
    (ha : ∀ b i, (a b i).natAbs ≤ B ^ cost b) :
    ∃ C : ℕ, LineTransport (fun b x => P (lineEnv B (a b) x))
      (fun b => cost b + C) := by
  classical
  obtain ⟨C,K,hK,key,hkey⟩ := hp
  refine ⟨C,?_⟩
  intro S _
  let high (z : ι → ℕ) : A ⊕ ι → ℤ :=
    Sum.elim (fun _ => 0)
      (fun i => if i ∈ S then ((z i * B ^ z i : ℕ) : ℤ) else 0)
  refine ⟨K,hK,fun z => key (high z),?_⟩
  intro b t x y ht hg hx hy he
  change cost b + C ≤ t at ht
  let low : A ⊕ ι → ℤ :=
    Sum.elim (a b) (fun i => if i ∈ S then 0 else ((x i * B ^ x i : ℕ) : ℤ))
  have hl : ∀ i, (low i).natAbs ≤ (t+1) * B ^ t := by
    rintro (j | i)
    · exact ((ha b j).trans (Nat.pow_le_pow_right (by omega : 0 < B)
        (by omega : cost b ≤ t))).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · by_cases hi : i ∈ S
      · simp [low,hi]
      · have hs := hg.2 i hi
        simp only [low,Sum.elim_inr,hi,if_false,Int.natAbs_natCast]
        exact Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (by omega : 0 < B) hs.le)
  have hd (z : ι → ℕ) (hz : ∀ i ∈ S, 2*t ≤ z i) :
      ∀ i, ((B ^ (2*t) : ℕ) : ℤ) ∣ high z i := by
    rintro (j | i)
    · exact dvd_zero _
    · by_cases hi : i ∈ S
      · simp only [high,Sum.elim_inr,hi,if_true]
        exact Int.natCast_dvd_natCast.mpr
          (dvd_mul_of_dvd_right (pow_dvd_pow B (hz i hi)) _)
      · simp [high,hi]
  have hadd (z : ι → ℕ) :
      low + high z = lineEnv B (a b) (fun i => if i ∈ S then z i else x i) := by
    funext j
    cases j with
    | inl j => simp [low,high,lineEnv]
    | inr i => by_cases hi : i ∈ S <;> simp [low,high,lineEnv,hi]
  have hs := hkey t (by omega) low (high x) (high y) hl (hd x hg.1) (hd y hy) he
  simp only [hadd,ite_self] at hs
  exact hs.mp hx

theorem line_stable_index_bound [Fintype ι] (hB : 2 ≤ B)
    {P : (A ⊕ ι → ℤ) → Prop} (hp : LineStable B P)
    (a : β → A → ℤ) (cost : β → ℕ)
    (ha : ∀ b i, (a b i).natAbs ≤ B ^ cost b)
    (hf : ∀ b, {x | P (lineEnv B (a b) x)}.Finite) :
    ∃ C : ℕ, ∀ b x, P (lineEnv B (a b) x) → ∀ i,
      x i < (cost b + C) * 2 ^ Fintype.card ι := by
  obtain ⟨D,ht⟩ := line_stable_transport hB hp a cost ha
  obtain ⟨E,he⟩ := line_finite_index_bound _ _ hf ht
  refine ⟨D+E,fun b x hx i => ?_⟩
  rw [← Nat.add_assoc]
  exact he b x hx i

end
end FixedQuery.Astra
