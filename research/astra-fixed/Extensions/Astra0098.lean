import Extensions.Astra0097

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoPeriodCover (D : ℕ) :
    ∃ P > 0, ∀ d : ℕ, 0 < d → d ≤ D → d ∣ P := by
  induction D with
  | zero => exact ⟨1,by omega,fun d hd le => by omega⟩
  | succ D ih =>
    obtain ⟨P,hp,cover⟩ := ih
    refine ⟨P*(D+1),Nat.mul_pos hp (by omega),?_⟩
    intro d hd le
    rcases eq_or_lt_of_le le with eq | lt
    · subst d
      exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (cover d hd (by omega)) _

theorem echoPowerResidue {p d n j : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (period : ∀ i : ℕ, 0 < i → i ≤ d → i ∣ j) :
    p^(n+j) % d = p^n % d := by
  obtain ⟨i,l,il,ld,same⟩ :=
    echoReturnCollision (M := d) (fun r => p^r % d) (fun _ => Nat.mod_lt _ hd)
  have step (m : ℕ) (hm : d ≤ m) :
      p^(m+(l-i)) % d = p^m % d := by
    calc
      _ = p^(l+(m-i)) % d := by rw [show m+(l-i) = l+(m-i) by omega]
      _ = p^(i+(m-i)) % d := by
        rw [pow_add,pow_add,Nat.mul_mod,Nat.mul_mod (p^i),same]
      _ = _ := by rw [show i+(m-i) = m by omega]
  obtain ⟨q,rfl⟩ := period (l-i) (by omega) (by omega)
  clear period
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]

def EchoSlice (a p t u m : ℕ) : Prop :=
  a^t ≤ p^m ∧ p^m < a^u

structure EchoSliceCopy (a p D L T h j : ℕ) : Prop where
  image : ∀ t u, L ≤ t → t ≤ u → u ≤ T → ∀ n,
    EchoSlice a p (t+h) (u+h) n ↔
      ∃ m, EchoSlice a p t u m ∧ n = m+j
  residues : ∀ m, a^L ≤ p^m → ∀ d, 0 < d → d ≤ D →
    p^(m+j) % d = p^m % d

variable {a b p D L T h j : ℕ}

theorem echoSliceCopyOfRay (ha : 2 ≤ a) (hp : 2 ≤ p)
    (late : p*D ≤ L)
    (period : ∀ i : ℕ, 0 < i → i ≤ D → i ∣ j)
    (ray : ∀ t, L ≤ t → t ≤ T → ∀ n,
      a^(t+h) ≤ p^n ↔ ∃ m, a^t ≤ p^m ∧ n = m+j) :
    EchoSliceCopy a p D L T h j := by
  constructor
  · intro t u lt tu ut n
    constructor
    · rintro ⟨lo,hi⟩
      obtain ⟨m,hm,rfl⟩ := (ray t lt (tu.trans ut) n).mp lo
      refine ⟨m,⟨hm,?_⟩,rfl⟩
      by_contra bad
      exact hi.not_ge ((ray u (lt.trans tu) ut _).mpr
        ⟨m,Nat.le_of_not_gt bad,rfl⟩)
    · rintro ⟨m,⟨lo,hi⟩,rfl⟩
      refine ⟨(ray t lt (tu.trans ut) _).mpr ⟨m,lo,rfl⟩,?_⟩
      by_contra bad
      obtain ⟨r,hr,eq⟩ := (ray u (lt.trans tu) ut _).mp (Nat.le_of_not_gt bad)
      have e : m = r := by omega
      exact hi.not_ge (e.symm ▸ hr)
  · intro m hm d hd le
    have base : p ≤ a^p :=
      (Nat.le_succ p).trans ((echoTwoPow p).trans (Nat.pow_le_pow_left ha p))
    have lower : p^D ≤ p^m := by
      calc
        _ ≤ (a^p)^D := Nat.pow_le_pow_left base _
        _ = a^(p*D) := (pow_mul _ _ _).symm
        _ ≤ a^L := Nat.pow_le_pow_right (by omega) late
        _ ≤ p^m := hm
    have dm : D ≤ m := by
      by_contra bad
      exact lower.not_gt (Nat.pow_lt_pow_right (by omega : 1 < p) (by omega))
    exact echoPowerResidue hd (le.trans dm)
      (fun i hi bound => period i hi (bound.trans le))

theorem EchoSliceCopy.forward (copy : EchoSliceCopy a p D L T h j)
    (ha : 2 ≤ a) {t u m : ℕ} (lt : L ≤ t) (tu : t ≤ u) (ut : u ≤ T)
    (src : EchoSlice a p t u m) :
    EchoSlice a p (t+h) (u+h) (m+j) ∧
      ∀ d, 0 < d → d ≤ D → p^(m+j) % d = p^m % d :=
  ⟨(copy.image t u lt tu ut _).mpr ⟨m,src,rfl⟩,
    copy.residues m ((Nat.pow_le_pow_right (by omega) lt).trans src.1)⟩

theorem echoSliceCopies {C H k K R P : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ind : ∀ i, 0 < i → ∀ n : ℕ, a^i ≠ b^n)
    (near : EchoNearBound a b C)
    (hr : echoRadius a b C H k K ≤ R) (hp : 0 < P)
    (pos : 0 < L) (la : a*D ≤ L) (lb : b*D ≤ L) (Y N : ℕ) :
    ∃ h j : ℕ, N < h ∧ N < j ∧ P ∣ h ∧ P ∣ j ∧
      EchoCutCopy a b H k K R T Y h j ∧
      EchoSliceCopy a a D L T h h ∧ EchoSliceCopy a b D L T h j := by
  obtain ⟨q,hq,cover⟩ := echoPeriodCover D
  obtain ⟨h,j,hh,hj,ph,pj,copy⟩ :=
    echoCutCopies ha hb ind near hr (Nat.mul_pos hp hq) T Y N
  have per (v : ℕ) (hv : P*q ∣ v) (i : ℕ) (hi : 0 < i) (le : i ≤ D) :
      i ∣ v :=
    dvd_trans (dvd_mul_of_dvd_right (cover i hi le) P) hv
  refine ⟨h,j,hh,hj,dvd_trans (dvd_mul_right _ _) ph,
    dvd_trans (dvd_mul_right _ _) pj,copy,?_,?_⟩
  · apply echoSliceCopyOfRay ha ha la (per h ph)
    intro t _ _ n
    have exp (s r : ℕ) : a^s ≤ a^r ↔ s ≤ r := by
      constructor
      · intro e
        by_contra bad
        exact e.not_gt (Nat.pow_lt_pow_right (by omega : 1 < a) (by omega))
      · exact Nat.pow_le_pow_right (by omega)
    simp only [exp]
    constructor
    · intro le
      exact ⟨n-h,by omega,by omega⟩
    · rintro ⟨m,le,rfl⟩
      omega
  · exact echoSliceCopyOfRay ha hb lb (per j pj)
      (fun t lt ut => copy.second t ut (pos.trans_le lt))

end
end FixedQuery.Astra
