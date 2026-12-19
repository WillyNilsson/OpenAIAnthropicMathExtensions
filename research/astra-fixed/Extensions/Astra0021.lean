import Extensions.Astra0020

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def ageAffineAdd (p q : AgeAffine) : AgeAffine :=
  ((p.1.1 + q.1.1,p.1.2 + q.1.2),
    p.2.1 ++ q.2.1,p.2.2 ++ q.2.2)

def ageAffineNeg (p : AgeAffine) : AgeAffine :=
  ((p.1.2,p.1.1),p.2.2,p.2.1)

def ageAffineEdit (d : ℕ) (r : ℕ × ℕ → ℕ × ℕ) (p : AgeAffine) : AgeAffine :=
  ((d * p.1.1,d * p.1.2),p.2.1.map r,p.2.2.map r)

def ageAffineMul (d : ℕ) : AgeAffine → AgeAffine :=
  ageAffineEdit d (fun v => (v.1,d * v.2))

def ageAffineScale (s : ℕ × ℕ) (p : AgeAffine) : AgeAffine :=
  ageAffineAdd (ageAffineMul s.1 p) (ageAffineNeg (ageAffineMul s.2 p))

def ageAffineShift (n : ℕ) : AgeAffine → AgeAffine :=
  ageAffineEdit 1 (fun v => (v.1 + n,v.2))

theorem ageLinear_add (p q : AgeAffine) (f : ℕ → ℕ) :
    ageLinear (ageAffineAdd p q) f = ageLinear p f + ageLinear q f := by
  simp only [ageLinear,ageAffineAdd,ageDiff,ageDot,List.map_append,
    List.sum_append,Nat.cast_add]
  ring

theorem ageLinear_neg (p : AgeAffine) (f : ℕ → ℕ) :
    ageLinear (ageAffineNeg p) f = -ageLinear p f := by
  simp only [ageLinear,ageAffineNeg,ageDiff]
  ring

theorem ageLinear_edit (d : ℕ) (r : ℕ × ℕ → ℕ × ℕ) (p : AgeAffine)
    (f g : ℕ → ℕ)
    (h : ∀ v, (r v).2 * g (r v).1 = d * (v.2 * f v.1)) :
    ageLinear (ageAffineEdit d r p) g = (d : ℤ) * ageLinear p f := by
  have hd (L : AgeCoeffs) : ageDot (L.map r) g = d * ageDot L f := by
    induction L with
    | nil => simp [ageDot]
    | cons v L ih =>
      rw [List.map_cons,ageDot_cons,ageDot_cons,h,ih,mul_add]
  simp only [ageLinear,ageAffineEdit,ageDiff,hd,Nat.cast_mul]
  ring

theorem ageLinear_mul (d : ℕ) (p : AgeAffine) (f : ℕ → ℕ) :
    ageLinear (ageAffineMul d p) f = (d : ℤ) * ageLinear p f :=
  ageLinear_edit d _ p f f (fun v => Nat.mul_assoc d v.2 (f v.1))

theorem ageLinear_scale (s : ℕ × ℕ) (p : AgeAffine) (f : ℕ → ℕ) :
    ageLinear (ageAffineScale s p) f = ageDiff s * ageLinear p f := by
  rw [ageAffineScale,ageLinear_add,ageLinear_neg,ageLinear_mul,ageLinear_mul,ageDiff]
  ring

theorem ageLinear_shift (n : ℕ) (p : AgeAffine) (g : ℕ → ℕ) :
    ageLinear (ageAffineShift n p) g = ageLinear p (fun i => g (i+n)) := by
  simpa only [ageAffineShift,Nat.cast_one,one_mul] using
    ageLinear_edit 1 (fun v => (v.1+n,v.2)) p (fun i => g (i+n)) g
      (fun v => (one_mul (v.2 * g (v.1+n))).symm)

def ageHeadSignal (i : ℕ) : ℕ := cond (decide (i = 0)) 1 0

def ageTailEntry (v : ℕ × ℕ) : ℕ × ℕ :=
  (v.1-1,cond (decide (v.1 = 0)) 0 v.2)

def ageAffineHead (p : AgeAffine) : ℕ × ℕ :=
  (ageDot p.2.1 ageHeadSignal,ageDot p.2.2 ageHeadSignal)

def ageAffineTail : AgeAffine → AgeAffine :=
  ageAffineEdit 1 ageTailEntry

theorem ageLinear_split (p : AgeAffine) (f g : ℕ → ℕ) (y : ℕ)
    (hz : g 0 = y) (hs : ∀ i, g (i+1) = f i) :
    ageLinear p g =
      ageDiff (ageAffineHead p) * y + ageLinear (ageAffineTail p) f := by
  have he (v : ℕ × ℕ) :
      v.2 * g v.1 = v.2 * ageHeadSignal v.1 * y +
        (ageTailEntry v).2 * f (ageTailEntry v).1 := by
    rcases v with ⟨i,c⟩
    cases i with
    | zero => simp [ageHeadSignal,ageTailEntry,hz]
    | succ i => simp [ageHeadSignal,ageTailEntry,hs]
  have hd (L : AgeCoeffs) :
      ageDot L g = ageDot L ageHeadSignal * y + ageDot (L.map ageTailEntry) f := by
    induction L with
    | nil => simp [ageDot]
    | cons v L ih =>
      simp only [List.map_cons,ageDot_cons,he v,ih,add_mul]
      omega
  simp only [ageLinear,ageAffineTail,ageAffineEdit,ageAffineHead,ageDiff,
    hd,one_mul,Nat.cast_add,Nat.cast_mul]
  ring

variable {X : Type} [Primcodable X]

theorem ageAffineAdd_computable {p q : X → AgeAffine}
    (hp : Computable p) (hq : Computable q) :
    Computable (fun x => ageAffineAdd (p x) (q x)) := by
  have a := fst.comp hp
  have b := fst.comp hq
  have u := snd.comp hp
  have v := snd.comp hq
  exact ((Primrec.nat_add.to_comp.comp (fst.comp a) (fst.comp b)).pair
    (Primrec.nat_add.to_comp.comp (snd.comp a) (snd.comp b))).pair
      ((Primrec.list_append.to_comp.comp (fst.comp u) (fst.comp v)).pair
        (Primrec.list_append.to_comp.comp (snd.comp u) (snd.comp v)))

theorem ageAffineNeg_computable : Computable ageAffineNeg :=
  ((snd.comp fst).pair (fst.comp fst)).pair
    ((snd.comp snd).pair (fst.comp snd))

theorem ageAffineEdit_computable {d : X → ℕ} {r : X → ℕ × ℕ → ℕ × ℕ}
    {p : X → AgeAffine} (hd : Computable d) (hr : Computable₂ r)
    (hp : Computable p) :
    Computable (fun x => ageAffineEdit (d x) (r x) (p x)) := by
  have a := fst.comp hp
  have u := snd.comp hp
  exact ((Primrec.nat_mul.to_comp.comp hd (fst.comp a)).pair
    (Primrec.nat_mul.to_comp.comp hd (snd.comp a))).pair
      ((ageListMap_computable (0,0) (fst.comp u) hr).pair
        (ageListMap_computable (0,0) (snd.comp u) hr))

theorem ageAffineMul_computable {d : X → ℕ} {p : X → AgeAffine}
    (hd : Computable d) (hp : Computable p) :
    Computable (fun x => ageAffineMul (d x) (p x)) := by
  have hr : Computable₂ (fun x (v : ℕ × ℕ) => (v.1,d x * v.2)) := by
    apply Computable₂.mk
    exact (fst.comp snd).pair (Primrec.nat_mul.to_comp.comp (hd.comp fst) (snd.comp snd))
  exact ageAffineEdit_computable hd hr hp

theorem ageAffineScale_computable {s : X → ℕ × ℕ} {p : X → AgeAffine}
    (hs : Computable s) (hp : Computable p) :
    Computable (fun x => ageAffineScale (s x) (p x)) :=
  ageAffineAdd_computable (ageAffineMul_computable (fst.comp hs) hp)
    (ageAffineNeg_computable.comp (ageAffineMul_computable (snd.comp hs) hp))

theorem ageAffineShift_computable {n : X → ℕ} {p : X → AgeAffine}
    (hn : Computable n) (hp : Computable p) :
    Computable (fun x => ageAffineShift (n x) (p x)) := by
  have hr : Computable₂ (fun x (v : ℕ × ℕ) => (v.1+n x,v.2)) := by
    apply Computable₂.mk
    exact (Primrec.nat_add.to_comp.comp (fst.comp snd) (hn.comp fst)).pair (snd.comp snd)
  exact ageAffineEdit_computable (const 1) hr hp

theorem ageAffineHead_computable : Computable ageAffineHead := by
  have hf : Computable₂ (fun (_ : AgeAffine) => ageHeadSignal) := by
    apply Computable₂.mk
    exact Computable.cond (Primrec.eq.decide.to_comp.comp snd (const 0))
      (const 1) (const 0)
  exact (ageDot_computable (fst.comp snd) hf).pair (ageDot_computable (snd.comp snd) hf)

theorem ageAffineTail_computable : Computable ageAffineTail := by
  have ht : Computable ageTailEntry :=
    (Primrec.nat_sub.to_comp.comp fst (const 1)).pair
      (Computable.cond (Primrec.eq.decide.to_comp.comp fst (const 0)) (const 0) snd)
  have hr : Computable₂ (fun (_ : AgeAffine) => ageTailEntry) := by
    apply Computable₂.mk
    exact ht.comp snd
  exact ageAffineEdit_computable (const 1) hr Computable.id

end
end FixedQuery.Astra
