import Extensions.Astra0095

namespace FixedQuery.Astra
open FixedQuery Computable
open scoped Classical
noncomputable section

theorem echoReturnCollision {M : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i, f i < M) :
    ∃ i l : ℕ, i < l ∧ l ≤ M ∧ f i = f l := by
  let g : Fin (M+1) → Fin M := fun i => ⟨f i.val,bound i.val⟩
  by_contra bad
  have inj : Function.Injective g := by
    intro i l eq
    have same : f i.val = f l.val := congrArg Fin.val eq
    apply Fin.ext
    rcases lt_trichotomy i.val l.val with lt | e | gt
    · exact (bad ⟨i.val,l.val,lt,by omega,same⟩).elim
    · exact e
    · exact (bad ⟨l.val,i.val,gt,by omega,same.symm⟩).elim
  have card := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at card
  omega

theorem echoReturnBucket {r n y p q : ℕ}
    (hy : 0 < y) (hq : 0 < q)
    (base : r ≤ n/y) (same : n/y = n*p/(y*q)) :
    r*((q : ℤ)-p).natAbs ≤ p := by
  have bracket (x z k : ℕ) (hz : 0 < z) (e : k = x/z) :
      k*z ≤ x ∧ x ≤ (k+1)*z := by
    subst k
    exact ⟨Nat.div_mul_le_self _ _,
      ((Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _)).le⟩
  let d := n/y
  obtain ⟨lo,hi⟩ := bracket n y d hy rfl
  obtain ⟨lo',hi'⟩ := bracket (n*p) (y*q) d (Nat.mul_pos hy hq) same
  have left : d*q ≤ d*p+p := by
    rw [← Nat.succ_mul]
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      d*q*y = d*(y*q) := by ac_rfl
      _ ≤ n*p := lo'
      _ ≤ (d+1)*y*p := Nat.mul_le_mul_right _ hi
      _ = (d+1)*p*y := by ac_rfl
  have right : d*p ≤ d*q+q := by
    rw [← Nat.succ_mul]
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      d*p*y = d*y*p := by ac_rfl
      _ ≤ n*p := Nat.mul_le_mul_right _ lo
      _ ≤ (d+1)*(y*q) := hi'
      _ = (d+1)*q*y := by ac_rfl
  apply (Nat.mul_le_mul_right _ base).trans
  change d*((q : ℤ)-p).natAbs ≤ p
  rcases le_total p q with le | le
  · have e : d*((q : ℤ)-p).natAbs+d*p = d*q := by
      rw [← Nat.mul_add,show ((q : ℤ)-p).natAbs+p = q by omega]
    omega
  · have e : d*((q : ℤ)-p).natAbs+d*q = d*p := by
      rw [← Nat.mul_add,show ((q : ℤ)-p).natAbs+q = p by omega]
    omega

theorem echoSimultaneousReturn {a b P : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : 0 < P) (N : ℕ) :
    ∃ S, ∀ r ≥ S, ∃ h j : ℕ,
      N < h ∧ N < j ∧ P ∣ h ∧ P ∣ j ∧ h ≤ r^2 ∧
      r*((b^j : ℕ)-(a^h : ℕ) : ℤ).natAbs ≤ a^h := by
  let B := b^P
  let w := b*(P*(N+1))
  have hB : 2 ≤ B := by
    apply hb.trans
    simpa [B] using Nat.pow_le_pow_right (by omega : 0 < b)
      (show 1 ≤ P from hp)
  have hw : N+1 ≤ w := by
    unfold w
    rw [← Nat.mul_assoc]
    simpa using Nat.mul_le_mul_right (N+1)
      (show 1 ≤ b*P from Nat.mul_pos (by omega) hp)
  have step : B^(N+1) ≤ a^w := by
    unfold B w
    rw [← pow_mul,pow_mul a]
    exact Nat.pow_le_pow_left ((Nat.le_succ b).trans
      ((echoTwoPow b).trans (Nat.pow_le_pow_left ha b))) _
  refine ⟨w*B,?_⟩
  intro r hr
  have pr : 0 < r :=
    (Nat.mul_pos (by omega : 0 < w) (by omega : 0 < B)).trans_le hr
  let X (i : ℕ) := a^(w*i)
  have ex (i : ℕ) : ∃ k, EchoBin B k (X i) :=
    echoBin_exists hB (Nat.pow_pos (by omega))
  let k (i : ℕ) := Classical.choose (ex i)
  let Y (i : ℕ) := B^(k i)
  have bin (i : ℕ) : Y i ≤ X i ∧ X i < B^(k i+1) :=
    Classical.choose_spec (ex i)
  have py (i : ℕ) : 0 < Y i := Nat.pow_pos (by omega)
  let f (i : ℕ) := r*X i/Y i
  have cap (i : ℕ) : f i < r*B := by
    apply (Nat.div_lt_iff_lt_mul (py i)).mpr
    rw [Nat.mul_assoc,Nat.mul_comm B (Y i)]
    apply Nat.mul_lt_mul_of_pos_left _ pr
    unfold Y
    rw [← pow_succ]
    exact (bin i).2
  obtain ⟨i,l,il,top,same⟩ := echoReturnCollision f cap
  let v := l-i
  have ev : l = i+v := by unfold v; omega
  have pv : 1 ≤ v := by omega
  let h := w*v
  have wh : w ≤ h := by simpa [h] using Nat.mul_le_mul_left w pv
  have sx : X l = X i*a^h := by
    unfold X h
    rw [ev,Nat.mul_add,pow_add]
  have low : B^(k i+(N+1)) ≤ X l := by
    rw [pow_add,sx]
    exact Nat.mul_le_mul (bin i).1
      (step.trans (Nat.pow_le_pow_right (by omega) wh))
  have growth : k i+(N+1) ≤ k l := by
    by_contra bad
    exact (bin l).2.not_ge ((Nat.pow_le_pow_right (by omega : 0 < B)
      (by omega : k l+1 ≤ k i+(N+1))).trans low)
  let u := k l-k i
  have eu : k l = k i+u := by unfold u; omega
  have pu : N+1 ≤ u := by omega
  let j := P*u
  have uj : u ≤ j := by simpa [j] using Nat.mul_le_mul_right u hp
  have sy : Y l = Y i*b^j := by
    unfold Y
    rw [eu,pow_add]
    unfold B j
    rw [pow_mul b P u]
  have speed : h ≤ r^2 := by
    calc
      h ≤ w*(r*B) := Nat.mul_le_mul_left _ (by omega : v ≤ r*B)
      _ = w*B*r := by ac_rfl
      _ ≤ r*r := Nat.mul_le_mul_right _ hr
      _ = r^2 := (pow_two r).symm
  refine ⟨h,j,by omega,by omega,⟨b*((N+1)*v),?_⟩,⟨u,rfl⟩,speed,?_⟩
  · unfold h w
    ac_rfl
  · change r*X i/Y i = r*X l/Y l at same
    rw [sx,sy,← Nat.mul_assoc] at same
    exact echoReturnBucket (py i) (Nat.pow_pos (by omega : 0 < b))
      ((Nat.le_div_iff_mul_le (py i)).mpr
        (Nat.mul_le_mul_left r (bin i).1)) same

end
end FixedQuery.Astra
