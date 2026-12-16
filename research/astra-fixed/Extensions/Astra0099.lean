import Extensions.Astra0098

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def EchoSlots (a p H k L T : ℕ) (l : List (ℤ × ℕ)) : Prop :=
  l.length ≤ k ∧ ∀ x ∈ l, x.1.natAbs ≤ H ∧ EchoSlice a p L T x.2

def echoSlotShift (j : ℕ) (l : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  l.map fun x => (x.1,x.2+j)

def echoSlotSum (p : ℕ) (l : List (ℤ × ℕ)) : ℤ :=
  (l.map (fun x : ℤ × ℕ => x.1 * (↑(p^x.2) : ℤ))).sum

theorem echoSlotSum_cons (p : ℕ) (x : ℤ × ℕ) (l : List (ℤ × ℕ)) :
    echoSlotSum p (x::l) = x.1 * (↑(p^x.2) : ℤ) + echoSlotSum p l := by
  simp [echoSlotSum]

theorem echoSlotSum_shift (p j : ℕ) (l : List (ℤ × ℕ)) :
    echoSlotSum p (echoSlotShift j l) = (↑(p^j) : ℤ) * echoSlotSum p l := by
  induction l with
  | nil => simp [echoSlotSum,echoSlotShift]
  | cons x l ih =>
    change echoSlotSum p ((x.1,x.2+j)::echoSlotShift j l) = _
    rw [echoSlotSum_cons,echoSlotSum_cons,ih,mul_add]
    simp only [pow_add,Nat.cast_mul]
    ac_rfl

variable {a b p C H k K R D L T h j : ℕ}

theorem EchoSlots.estimates {l : List (ℤ × ℕ)}
    (slots : EchoSlots a p H k L T l) (ha : 2 ≤ a) (late : R ≤ L) :
    EchoSums k (EchoPower p (a^R) H) (echoSlotSum p l) ∧
    (echoSlotSum p l).natAbs ≤ k*H*a^T := by
  obtain ⟨size,good⟩ := slots
  constructor
  · refine ⟨l.map (fun x : ℤ × ℕ => x.1 * (↑(p^x.2) : ℤ)),
      by simpa using size,?_,rfl⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨coef,lo,_⟩ := good x hx
    exact ⟨x.1,x.2,coef,(Nat.pow_le_pow_right (by omega) late).trans lo,rfl⟩
  · rw [Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right (H*a^T) size)
    clear size
    induction l with
    | nil => simp [echoSlotSum]
    | cons x l ih =>
      obtain ⟨coef,_,hi⟩ := good x (by simp)
      have tail := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
      rw [echoSlotSum_cons,List.length_cons,Nat.succ_mul,
        Nat.add_comm (l.length * (H*a^T))]
      apply (Int.natAbs_add_le _ _).trans
      apply Nat.add_le_add _ tail
      rw [Int.natAbs_mul]
      change x.1.natAbs * p^x.2 ≤ H*a^T
      exact Nat.mul_le_mul coef hi.le

theorem EchoSliceCopy.slots (copy : EchoSliceCopy a p D L T h j)
    {t u : ℕ} (lt : L ≤ t) (tu : t ≤ u) (ut : u ≤ T)
    (H k : ℕ) (l : List (ℤ × ℕ)) :
    EchoSlots a p H k (t+h) (u+h) l ↔
      ∃ s, EchoSlots a p H k t u s ∧ l = echoSlotShift j s := by
  constructor
  · rintro ⟨size,good⟩
    induction l generalizing k with
    | nil => exact ⟨[],⟨by simp,by simp⟩,rfl⟩
    | cons x l ih =>
      obtain ⟨coef,src⟩ := good x (by simp)
      obtain ⟨m,hm,eq⟩ := (copy.image t u lt tu ut x.2).mp src
      obtain ⟨s,⟨hs,ok⟩,he⟩ :=
        ih l.length le_rfl (fun y hy => good y (List.mem_cons_of_mem _ hy))
      refine ⟨(x.1,m)::s,⟨?_,?_⟩,?_⟩
      · simp only [List.length_cons] at size ⊢
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨coef,hm⟩
        exact ok y hy
      · change x::l = (x.1,m+j)::echoSlotShift j s
        rw [← eq,he]
  · rintro ⟨s,⟨hs,good⟩,rfl⟩
    refine ⟨by simpa [echoSlotShift] using hs,?_⟩
    intro x hx
    unfold echoSlotShift at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨coef,src⟩ := good y hy
    exact ⟨coef,(copy.image t u lt tu ut _).mpr ⟨y.2,src,rfl⟩⟩

structure EchoDiagramCopy (a b H k K R D L T h j : ℕ) : Prop where
  late : R ≤ L
  cut : EchoCutCopy a b H k K R T (k*H*a^T) h j
  first : EchoSliceCopy a a D L T h h
  second : EchoSliceCopy a b D L T h j

theorem EchoDiagramCopy.signs
    (copy : EchoDiagramCopy a b H k K R D L T h j)
    (ha : 2 ≤ a) {l s : List (ℤ × ℕ)}
    (left : EchoSlots a a H k L T l) (right : EchoSlots a b H k L T s) :
    (0 < echoSlotSum a l + echoSlotSum b s ↔
      0 < echoSlotSum a (echoSlotShift h l) + echoSlotSum b (echoSlotShift j s)) ∧
    (echoSlotSum a l + echoSlotSum b s < 0 ↔
      echoSlotSum a (echoSlotShift h l) + echoSlotSum b (echoSlotShift j s) < 0) := by
  obtain ⟨hu,_⟩ := left.estimates ha copy.late
  obtain ⟨hv,bound⟩ := right.estimates ha copy.late
  rw [echoSlotSum_shift,echoSlotSum_shift]
  exact copy.cut.signs _ _ ⟨hu,hv⟩ bound

theorem echoDiagramCopies {P : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P)
    (late : R ≤ L) (la : a*D ≤ L) (lb : b*D ≤ L) (T N : ℕ) :
    ∃ h j : ℕ, N < h ∧ N < j ∧ P ∣ h ∧ P ∣ j ∧
      EchoDiagramCopy a b H k K R D L T h j := by
  have pos := (echoRadius_spec ha hb ind near H k K).1
  obtain ⟨h,j,hh,hj,ph,pj,cut,first,second⟩ :=
    echoSliceCopies (T := T) ha hb ind near hr hp
      (pos.trans_le (hr.trans late)) la lb (k*H*a^T) N
  exact ⟨h,j,hh,hj,ph,pj,late,cut,first,second⟩

end
end FixedQuery.Astra
