import Extensions.Astra0083

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

def echoBar (a K t : ℕ) : ℕ := ((a+1)*K+1)*a^t

theorem echoBar_ne {a : ℕ} (ha : 2 ≤ a) (K t x : ℕ) :
    echoBar a K t ≠ (a+1)*x := by
  have nd (i : ℕ) : ¬ a+1 ∣ a^i := by
    induction i with
    | zero =>
      rw [pow_zero]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      omega
    | succ i ih =>
      intro h
      rw [pow_succ] at h
      have hd : a+1 ∣ a^i*a+a^i := by
        rw [← Nat.mul_succ]
        exact dvd_mul_left _ _
      have he := Nat.dvd_sub hd h
      rw [Nat.add_sub_cancel_left] at he
      exact ih he
  intro eq
  unfold echoBar at eq
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at eq
  have hd : a+1 ∣ (a+1)*(K*a^t)+a^t := ⟨x,eq⟩
  have he := Nat.dvd_sub hd (dvd_mul_right (a+1) (K*a^t))
  rw [Nat.add_sub_cancel_left] at he
  exact nd t he

theorem echoBar_add (a K t h : ℕ) :
    echoBar a K (t+h) = echoBar a K t*a^h := by
  unfold echoBar
  rw [pow_add,Nat.mul_assoc]

def EchoSafe (a K t : ℕ) (z : ℤ) : Prop :=
  z = 0 ∨ echoBar a K t < (a+1)*z.natAbs

def EchoGood (a K t : ℕ) (S : ℤ → ℤ → Prop) : Prop :=
  ∀ u v, S u v → EchoSafe a K t (u+v)

def EchoEnvelope (L : ℕ → ℕ) (a E F h q : ℕ) (u v : ℤ) : Prop :=
  (u = 0 ∧ v = 0) ∨ ∃ m M : ℕ,
    v.natAbs ≤ a^(m+E) ∧
    a^m ≤ (u+v).natAbs*a^(L m) ∧
    a^M ≤ ((a^h : ℕ)*u+(q : ℤ)*v).natAbs*a^(L M) ∧
    h+m ≤ M+F

variable {L : ℕ → ℕ}

theorem EchoLoss.separator (hl : EchoLoss L)
    (a D K T E F : ℕ) (ha : 2 ≤ a) :
    ∃ N, ∀ h ≥ N, ∀ r q t : ℕ, t ≤ T → h ≤ r^D →
      r*((q : ℤ)-(a^h : ℕ)).natAbs ≤ a^h →
      ∀ u v : ℤ, EchoEnvelope L a E F h q u v →
        (EchoSafe a K t (u+v) ↔
          EchoSafe a K (t+h) ((a^h : ℕ)*u+(q : ℤ)*v)) := by
  let C := echoBar a K T
  obtain ⟨N,compare⟩ := hl.binCompare a D C (E+2) F ha
  refine ⟨N,?_⟩
  intro h hh r q t ht hr near u v env
  rcases env with ⟨rfl,rfl⟩ | ⟨m,M,size,low,high,align⟩
  · simp [EchoSafe]
  have cap : echoBar a K t < a^C := by
    have le : echoBar a K t ≤ C :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < a) ht)
    exact (Nat.lt_succ_of_le le).trans_le
      ((echoTwoPow C).trans (Nat.pow_le_pow_left ha C))
  let d : ℤ := ↑(a+1)
  let p : ℤ := ↑(a^h : ℕ)
  have mag (w : ℤ) : (d*w).natAbs = (a+1)*w.natAbs :=
    Int.natAbs_mul d w
  have orig : (d*u+d*v).natAbs = (a+1)*(u+v).natAbs := by
    rw [← mul_add,mag]
  have shifted : (p*(d*u)+(q : ℤ)*(d*v)).natAbs =
      (a+1)*(p*u+(q : ℤ)*v).natAbs := by
    rw [mul_left_comm p d u,mul_left_comm (q : ℤ) d v,← mul_add,mag]
  have enlarged (x : ℕ) : x ≤ (a+1)*x := by
    rw [Nat.succ_mul]
    omega
  have scale : a+1 ≤ a^2 := by
    rw [pow_two]
    have := Nat.mul_le_mul_right a ha
    omega
  have bound : (d*v).natAbs ≤ a^(m+(E+2)) := by
    rw [mag,← Nat.add_assoc,pow_add a (m+E),Nat.mul_comm (a^(m+E))]
    exact Nat.mul_le_mul scale size
  have first : a^m ≤ (d*u+d*v).natAbs*a^(L m) := by
    rw [orig]
    exact low.trans (Nat.mul_le_mul_right _ (enlarged _))
  have second : a^M ≤ (p*(d*u)+(q : ℤ)*(d*v)).natAbs*a^(L M) := by
    rw [shifted]
    exact high.trans (Nat.mul_le_mul_right _ (enlarged _))
  have cmp := compare h hh r q m M (echoBar a K t) (d*u) (d*v)
    hr cap near bound first (Or.inr ⟨second,align⟩)
  rw [orig,shifted] at cmp
  have nz (i : ℕ) (w : ℤ) (hw : a^i ≤ w.natAbs*a^(L i)) : w ≠ 0 := by
    intro eq
    rw [eq,Int.natAbs_zero,Nat.zero_mul] at hw
    exact (Nat.pow_pos (by omega : 0 < a) : 0 < a^i).not_ge hw
  unfold EchoSafe
  rw [or_iff_right (nz m _ low),or_iff_right (nz M _ high),echoBar_add]
  refine ⟨cmp.1,?_⟩
  intro large
  rcases lt_or_gt_of_ne (echoBar_ne ha K t (u+v).natAbs) with lt | gt
  · exact lt
  · exact (large.not_ge (cmp.2 gt).le).elim

theorem EchoLoss.cutTransfer (hl : EchoLoss L)
    (a D K T E F : ℕ) (ha : 2 ≤ a) :
    ∃ N, ∀ h ≥ N, ∀ r q t : ℕ, t ≤ T → h ≤ r^D →
      r*((q : ℤ)-(a^h : ℕ)).natAbs ≤ a^h →
      ∀ S S' : ℤ → ℤ → Prop,
        (∀ x y, S' x y ↔ ∃ u v, S u v ∧
          x = (a^h : ℕ)*u ∧ y = (q : ℤ)*v) →
        (∀ u v, S u v → EchoEnvelope L a E F h q u v) →
        (EchoGood a K t S ↔ EchoGood a K (t+h) S') := by
  obtain ⟨N,sep⟩ := hl.separator a D K T E F ha
  refine ⟨N,?_⟩
  intro h hh r q t ht hr near S S' move bound
  have same (u v : ℤ) (hu : S u v) :=
    sep h hh r q t ht hr near u v (bound u v hu)
  constructor
  · intro good x y hxy
    obtain ⟨u,v,hu,rfl,rfl⟩ := (move x y).mp hxy
    exact (same u v hu).mp (good u v hu)
  · intro good u v hu
    exact (same u v hu).mpr
      (good _ _ ((move _ _).mpr ⟨u,v,hu,rfl,rfl⟩))

end
end FixedQuery.Astra
