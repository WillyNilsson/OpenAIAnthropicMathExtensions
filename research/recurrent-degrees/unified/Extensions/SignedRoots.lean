import Extensions.TwoRoots

/-! A reduction for all signed integer roots and initial values.
Split into the even and odd subsequences. For a negative dominant
root one branch is eventually invisible. For a negative smaller root,
the sign of that power isolates the even observations. -/
namespace Extensions.SignedRoots
open TwoRoots FixedQuery Jump Substitution Clipping Recurrences Content Solutions Formula Terms Clock Pooling

abbrev Seq := ℕ → ℤ
def sq (r : ℤ) := r.natAbs^2
def poly (r s : ℤ) (i : Fin 2) : ℤ := if i.val = 0 then -r*s else r+s
def part (u : Seq) (i n : ℕ) := u (2*n+i)
def seen (u : Seq) (x : ℕ) := ∃ i, (x:ℤ) = u i
def delta (r : ℤ) (u : Seq) := u 1 - r*u 0

def Active (r s : ℤ) (u : Seq) :=
  r+s ≠ 0 ∧ delta r u ≠ 0 ∧ delta s u ≠ 0 ∧ (s < 0 ∨ 0 < delta r u)

variable {r s : ℤ} {u : Seq}

theorem square (r : ℤ) : (sq r:ℤ) = r^2 := by simp [sq,sq_abs]

theorem swap (r s : ℤ) : poly r s = poly s r := by
  funext i; simp [poly,mul_comm,add_comm]

theorem step (e : Equation (poly r s) u) (n : ℕ) :
    u (n+2) = -r*s*u n + (r+s)*u (n+1) := by
  simpa [poly,Fin.sum_univ_succ] using e n

theorem stride (e : Equation (poly r s) u) (i : ℕ) :
    Equation (coeff (sq r) (sq s)) (part u i) := by
  intro n
  simp [part,Fin.sum_univ_succ,coeff,square]
  let k := 2*n+i
  simp only [show 2*(n+2)+i=k+4 by unfold k; omega,
    show 2*(n+1)+i=k+2 by unfold k; omega]
  rw [step e (k+2),step e (k+1),step e k]
  ring

theorem kick (e : Equation (poly r s) u) (i : ℕ) :
    delta (sq r) (part u i) = (r+s)*(u (i+1)-r*u i) := by
  simp [delta,part,square,add_comm 2 i,step e i]
  ring

theorem kicks (e : Equation (poly r s) u) :
    delta (sq r) (part u 0) = (r+s)*delta r u ∧
    delta (sq r) (part u 1) = s*((r+s)*delta r u) := by
  rw [kick e,kick e]
  simp [delta,step e 0]
  ring

theorem split (u : Seq) (x : ℕ) : seen u x ↔ seen (part u 0) x ∨ seen (part u 1) x := by
  constructor
  · rintro ⟨i,h⟩
    rcases show i = 2*(i/2)+0 ∨ i = 2*(i/2)+1 by omega with l|l
    · exact .inl ⟨i/2,by rw [l] at h; exact h⟩
    · exact .inr ⟨i/2,by rw [l] at h; exact h⟩
  · rintro (⟨j,h⟩|⟨j,h⟩) <;> exact ⟨_,h⟩

private theorem combine (S : Signature)
    (a : Masked.Top S (seen (part u 0))) (b : Masked.Top S (seen (part u 1))) :
    Translates (observed u) S := by
  apply single_tr
  apply close
  exact (a.not.and b.not).not.change (fun _ x => by
    change ¬ (¬ seen (part u 0) _ ∧ ¬ seen (part u 1) _) ↔ seen u _
    rw [split u]; tauto)

private theorem pure (e : Equation (poly r s) u) (p : 2 ≤ sq r)
    (h : (r+s)*delta r u = 0) : Easy (observed u) := by
  have g (i) (eq : delta (sq r) (part u i) = 0) :
      Masked.Top (single (power (sq r))) (seen (part u i)) := by
    apply geometric p
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have t := mode (stride e i) n
      unfold delta at eq
      rw [eq,mul_zero,sub_eq_zero] at t
      rw [t,ih,pow_succ]
      ring
  exact easy_of p (combine _ (g 0 ((kicks e).1.trans h))
    (g 1 (by rw [(kicks e).2,h,mul_zero])))

private theorem negative {p q : ℕ} (a : 2 ≤ p) (b : p ≤ q)
    (e : Equation (coeff p q) u) (h : delta p u < 0) : ∃ k, ∀ n ≥ k, u n < 0 := by
  have g : Equation (coeff p q) (fun i => -u i) := by
    intro i
    simp only [e i,mul_neg,Finset.sum_neg_distrib]
  obtain ⟨k,d⟩ := eventually_pos a b g (by rw [mul_neg]; unfold delta at h; omega)
  exact ⟨k,fun n l => neg_pos.mp (d n l).1⟩

theorem inactive (e : Equation (poly r s) u) (p : 2 ≤ sq r) (q : sq r ≤ sq s)
    (h : ¬Active r s u) : Easy (observed u) := by
  by_cases a : (r+s)*delta r u = 0
  · exact pure e p a
  by_cases b : (s+r)*delta s u = 0
  · exact pure (r := s) (s := r) (by rwa [swap]) (p.trans q) b
  simp only [Active] at h
  have Q : r^2 ≤ s^2 := by rw [← square,← square]; exact_mod_cast q
  have P : 2 ≤ r^2 := by rw [← square]; exact_mod_cast p
  have n := left_ne_zero_of_mul a
  have f := right_ne_zero_of_mul a
  have l := right_ne_zero_of_mul b
  have g : 0 < s := by
    by_contra! t
    have sn : s < 0 := by nlinarith
    exact h ⟨n,f,l,Or.inl sn⟩
  have u₁ : 0 < r+s := by
    by_contra! h
    have f := mul_pos_of_neg_of_neg (lt_of_le_of_ne h n) (show r-s < 0 by omega)
    nlinarith
  have v : delta r u < 0 := lt_of_le_of_ne (le_of_not_gt (fun z => h ⟨n,f,l,Or.inr z⟩)) f
  have m := mul_neg_of_pos_of_neg u₁ v
  apply easy_of (by decide : 2 ≤ 2)
  apply combine
  · exact finite_tail _ (negative p q (stride e 0) (by rw [(kicks e).1]; exact m))
  · exact finite_tail _ (negative p q (stride e 1) (by rw [(kicks e).2]; exact mul_neg_of_pos_of_neg g m))

private theorem extract {v w : Seq} (h : ∀ x, seen u x ↔ seen v x ∨ seen w x)
    (n : ∃ k, ∀ i ≥ k, w i < 0) : Translates (observed v) (observed u) := by
  obtain ⟨k,g⟩ := n
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i : Fin k => (w i.val).toNat)).bddAbove
  let M := fun x => seen w x ∧ ¬seen v x
  have none (x : ℕ) (f : b+1 ≤ x) (q : M x) : False := by
    obtain ⟨⟨j,l⟩,_⟩ := q
    rcases lt_or_ge j k with p|p
    · have l : (w j).toNat ≤ b := hb (Set.mem_range_self (⟨j,p⟩ : Fin k)); omega
    · have := g j p; omega
  have m : Masked.Periodic M := ⟨b+1,1,by decide,fun x f y k _ =>
    ⟨fun a => (none x f a).elim,fun a => (none y k a).elim⟩⟩
  have a : Masked.Top (observed u) (seen u) := (arg _ atTop).member 3 (.inl rfl)
  apply single_tr
  apply close
  apply (a.and (Masked.periodic_form m _).not).change
  intro _ x
  change seen u _ ∧ ¬M _ ↔ seen v _
  rw [h]
  unfold M
  tauto

private theorem target {p q : ℕ} (a : 2 ≤ p) (b : p ≤ q)
    (e : Equation (coeff p q) u) (h : Mixed p q u) :
    Masked.Equivalent (observed u) (canonical p q) := by
  rcases b.eq_or_lt with rfl|k
  · simp only [canonical,↓reduceIte]
    exact repeated a e h.1
  · simp only [canonical,k.ne,↓reduceIte]
    exact mixed a k e h

private theorem includePart {u : Seq} {S : Signature} (a : Translates (observed u) S) :
    Masked.Top S (seen u) := liftForm a ((arg _ atTop).member 3 (.inl rfl))

private theorem mix (e : Equation (poly r s) u) (h : Active r s u) (n : r ≠ 0) (i : ℕ) (t : i ≤ 1)
    (f : 0 < delta (sq r) (part u i)) : Mixed (sq r) (sq s) (part u i) := by
  refine ⟨sub_pos.mp f,?_⟩
  have d := kicks (r := s) (s := r) (u := u) (by rwa [swap])
  have g : (s+r)*delta s u ≠ 0 := mul_ne_zero (by rw [add_comm]; exact h.1) h.2.2.1
  apply sub_ne_zero.mp
  change delta (sq s) (part u i) ≠ 0
  interval_cases i
  · rwa [d.1]
  · rw [d.2]
    exact mul_ne_zero n g

theorem negative_dominant (e : Equation (poly r s) u) (p : 2 ≤ sq r) (q : sq r ≤ sq s)
    (h : Active r s u) (d : s < 0) :
    Masked.Equivalent (observed u) (canonical (sq r) (sq s)) := by
  have n : r ≠ 0 := by intro f; simp [f,sq] at p
  have l := mul_ne_zero h.1 h.2.1
  rcases l.lt_or_gt with a|a
  · have z := negative p q (stride e 0) (by rwa [(kicks e).1])
    have m := mix e h n 1 le_rfl (by rw [(kicks e).2]; exact mul_pos_of_neg_of_neg d a)
    obtain ⟨toC,toU⟩ := target p q (stride e 1) m
    exact ⟨combine _ (finite_tail _ z) (includePart toC),
      Masked.chain toU (extract (fun x => (split u x).trans or_comm) z)⟩
  · have z := negative p q (stride e 1)
      (by rw [(kicks e).2]; exact mul_neg_of_neg_of_pos d a)
    have m := mix e h n 0 (by decide) (by rwa [(kicks e).1])
    obtain ⟨toC,toU⟩ := target p q (stride e 0) m
    exact ⟨combine _ (includePart toC) (finite_tail _ z),
      Masked.chain toU (extract (split u) z)⟩

private theorem grows (e : Equation (poly r s) u) (p : 2 ≤ sq r) (q : sq r ≤ sq s)
    (d : 1 < s) (b : 0 < (r+s)*delta r u) : Growing u := by
  let v := fun i => u (i+1)-u i
  have ev : Equation (poly r s) v := by
    intro n
    simp [v,Fin.sum_univ_succ,poly]
    rw [step e (n+1),step e n]; ring
  have k : (r+s)*delta r v = (s-1)*((r+s)*delta r u) := by
    simp [delta,v,step e 0]; ring
  have k₀ : 0 < delta (sq r) (part v 0) := by
    rw [(kicks ev).1,k]
    exact mul_pos (by omega) b
  have k₁ : 0 < delta (sq r) (part v 1) := by
    rw [(kicks ev).2,← (kicks ev).1]
    exact mul_pos (by omega) k₀
  obtain ⟨m,a⟩ := eventually_pos p q (stride ev 0) (sub_pos.mp k₀)
  obtain ⟨n,f⟩ := eventually_pos p q (stride ev 1) (sub_pos.mp k₁)
  refine ⟨2*(m+n),fun i l => sub_pos.mp (show 0 < v i from ?_)⟩
  rcases show i = 2*(i/2)+0 ∨ i = 2*(i/2)+1 by omega with w|w
  · rw [w]; exact (a (i/2) (by omega)).1
  · rw [w]; exact (f (i/2) (by omega)).1

private theorem detect (e : Equation (poly r s) u) (a : r < 0) (h : Active r s u)
    (g : Growing u) : Translates (observed (part u 0)) (observed u) := by
  have m : Content.Minimal 2 u := by
    apply minimal_det
    rw [show u 0*u 2-u 1*u 1 = -delta r u*delta s u by rw [step e 0]; unfold delta; ring]
    exact mul_ne_zero (neg_ne_zero.mpr h.2.1) h.2.2.1
  have pow : Equation (poly r s) (fun n => r^n) := by
    intro n; simp [Fin.sum_univ_succ,poly,pow_add]; ring
  apply single_tr
  apply close
  suffices q : Masked.Top (observed u) (fun x => ∃ y : ℕ, ∃ i, (x:ℤ) = u i ∧ (y:ℤ) = r^i) by
    apply q.change
    intro _ x
    constructor
    · rintro ⟨y,i,b,w⟩
      rcases show i = 2*(i/2)+0 ∨ i = 2*(i/2)+1 by omega with l|l
      · exact ⟨i/2,by rw [l] at b; exact b⟩
      · have neg : r^i < 0 := by
          rw [l,pow_succ,pow_mul]
          exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero a.ne) _) a
        omega
    · rintro ⟨i,b⟩
      refine ⟨(r^(2*i)).toNat,2*i,b,Int.toNat_of_nonneg ?_⟩
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg r) _
  apply Form.ex
  exact Recovery.aligned e m g e pow atTop.up top

theorem negative_smaller (e : Equation (poly r s) u) (p : 2 ≤ sq r) (q : sq r ≤ sq s)
    (h : Active r s u) (a : r < 0) (d : 0 ≤ s) :
    Masked.Equivalent (observed u) (canonical (sq r) (sq s)) := by
  have Q : r^2 ≤ s^2 := by rw [← square,← square]; exact_mod_cast q
  have P : 2 ≤ r^2 := by rw [← square]; exact_mod_cast p
  have f : 1 < s := by nlinarith
  have b : 0 < r+s := by
    by_contra! l
    have := mul_pos_of_neg_of_neg (lt_of_le_of_ne l h.1) (show r-s < 0 by omega)
    nlinarith
  have m := mul_pos b (h.2.2.2.resolve_left d.not_gt)
  have k := mix e h a.ne 0 (by decide) (by rwa [(kicks e).1])
  have l := mix e h a.ne 1 le_rfl (by rw [(kicks e).2]; exact mul_pos (by omega) m)
  obtain ⟨v,w⟩ := target p q (stride e 0) k
  exact ⟨combine _ (includePart v) (includePart (target p q (stride e 1) l).1),
    Masked.chain w (detect e a h (grows e p q f m))⟩

def base (r s t : ℤ) := if 0 ≤ r ∧ 0 ≤ s then t.natAbs else sq t
def reference (r s : ℤ) := canonical (base r s r) (base r s s)

theorem sizes (p : 2 ≤ r.natAbs) (q : r.natAbs ≤ s.natAbs) :
    2 ≤ base r s r ∧ base r s r ≤ base r s s := by
  unfold base sq
  split
  · exact ⟨p,q⟩
  · exact ⟨by nlinarith,Nat.pow_le_pow_left q 2⟩

theorem active (e : Equation (poly r s) u) (p : 2 ≤ r.natAbs) (q : r.natAbs ≤ s.natAbs)
    (h : Active r s u) : Masked.Equivalent (observed u) (reference r s) := by
  unfold reference base
  split
  · rename_i g
    obtain ⟨a,b⟩ := g
    have ep : coeff r.natAbs s.natAbs = poly r s := by
      funext i
      simp [coeff,poly,abs_of_nonneg a,abs_of_nonneg b]
    have m : Mixed r.natAbs s.natAbs u := by
      have l := sub_pos.mp (h.2.2.2.resolve_left b.not_gt)
      have t := sub_ne_zero.mp h.2.2.1
      simpa [Mixed,abs_of_nonneg a,abs_of_nonneg b] using And.intro l t
    exact target p q (by rwa [ep]) m
  · rename_i g
    have a : 2 ≤ sq r := by unfold sq; nlinarith
    have b : sq r ≤ sq s := Nat.pow_le_pow_left q _
    rcases lt_or_ge s 0 with l|l
    · exact negative_dominant e a b h l
    exact negative_smaller e a b h (by omega) l

theorem easy (e : Equation (poly r s) u) (p : 2 ≤ r.natAbs) (q : r.natAbs ≤ s.natAbs)
    (h : ¬Active r s u) : Easy (observed u) :=
  inactive e (by unfold sq; nlinarith) (Nat.pow_le_pow_left q _) h

/-- Either computable or equivalent to exactly one positive reference
language. All signs, multiplicities and initial vectors are allowed. -/
theorem classify (e : Equation (poly r s) u) (p : 2 ≤ r.natAbs) (q : r.natAbs ≤ s.natAbs)
    (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔
      (Active r s u → Nat.RecursiveIn O (truth (reference r s)))) ∧
    (Compiles O (holds (observed u)) ↔ (Active r s u → Compiles O (holds (reference r s)))) := by
  by_cases h : Active r s u
  · obtain ⟨a,b⟩ := active e p q h
    exact ⟨⟨fun g _ => b.decide g,fun g => a.decide (g h)⟩,
      ⟨fun g _ => b.compiler g,fun g => a.compiler (g h)⟩⟩
  · obtain ⟨a,b⟩ := easy e p q h O
    exact ⟨⟨fun _ a => (h a).elim,fun _ => b⟩,⟨fun _ a => (h a).elim,fun _ => a⟩⟩

theorem bases (h : BinaryTernary r.natAbs s.natAbs) :
    BinaryTernary (base r s r) (base r s s) := by
  unfold base
  split
  · exact h
  · obtain ⟨i,j,a,b,g⟩ := h
    refine ⟨i*2,j*2,by omega,by omega,?_⟩
    rw [pow_mul,pow_mul]
    exact g.imp (fun ⟨x,y⟩ => ⟨congrArg (·^2) x,congrArg (·^2) y⟩)
      (fun ⟨x,y⟩ => ⟨congrArg (·^2) x,congrArg (·^2) y⟩)

theorem strict (q : r.natAbs < s.natAbs) : base r s r < base r s s := by
  unfold base sq
  split
  · exact q
  exact Nat.pow_lt_pow_left q (by decide)

theorem lower (e : Equation (poly r s) u) (p : 2 ≤ r.natAbs) (q : r.natAbs < s.natAbs)
    (a : BinaryTernary r.natAbs s.natAbs) (h : Active r s u) : Translates two (observed u) := by
  have b := (sizes p q.le).1
  have t := strict q
  have m : Mixed (base r s r) (base r s s) (fun i => (sum (base r s r) (base r s s) i:ℤ)) := by
    simp [Mixed,sum]; omega
  have tr := reduction b t (sum_solution _ _) (bases a) m
  rw [sum_range] at tr
  apply Masked.chain _ (active e p q.le h).2
  simpa only [reference,canonical,t.ne,↓reduceIte] using tr

theorem decidability (e : Equation (poly r s) u) (p : 2 ≤ r.natAbs) (q : r.natAbs < s.natAbs)
    (a : BinaryTernary r.natAbs s.natAbs) :
    (Nat.RecursiveIn ∅ (truth (observed u)) ↔ ¬Active r s u) ∧
    (Compiles ∅ (holds (observed u)) ↔ ¬Active r s u) := by
  have n : Nat.RecursiveIn ∅ (truth (observed u)) → ¬Active r s u := fun f h =>
    hard (OneJump.lower ((lower e p q a h).decide f))
  exact ⟨⟨n,fun h => (easy e p q.le h ∅).2⟩,
    ⟨fun f => n (OneJump.compiler_truth _ f),fun h => (easy e p q.le h ∅).1⟩⟩

/-! Magnitudes zero and one. A parity branch is finite, affine, or a
rational affine image of a single geometric sequence. -/

private theorem signedLine {X : Type} {E x y : X → ℕ} (S : Signature)
    (u : Var E x) (v : Var E y) (k : ℕ) (a c : ℤ) :
    Form S E (fun _ z => (k:ℤ)*x z = a*(y z:ℤ) + c) := by
  let t (a : ℤ) := (arg S v).scale a.toNat
  let l := (((arg S u).scale k).add (t (-a))).add (num S E (-c).toNat)
  let r := (t a).add (num S E c.toNat)
  apply (l.eq r).change
  intro _ z
  rw [← Int.natCast_inj,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have h : (a.toNat:ℤ) - (-a).toNat = a := by omega
  rw [mul_comm (x z:ℤ),mul_comm (y z:ℤ),mul_comm (y z:ℤ)]
  have g := congrArg (fun w : ℤ => w * y z) h
  rw [sub_mul] at g
  omega

private theorem fixed (S : Signature) (c : ℤ) : Masked.Top S (fun x => (x:ℤ) = c) := by
  apply (signedLine S atTop atTop 1 0 c).change
  simp

private theorem zeroFirst {q : ℕ} (e : Equation (coeff 0 q) u) :
    Masked.Top (single (power (max 2 q))) (seen u) := by
  let S := single (power (max 2 q))
  have g (i : ℕ) : u (i+1) = (q:ℤ)^i*u 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [at_two e i,ih,pow_succ]
      simp
      ring
  by_cases b : 2 ≤ q
  · have t : Masked.Top S (seen (fun i => u (i+1))) := by
      unfold S
      rw [max_eq_right b]
      exact geometric b g
    apply ((fixed S (u 0)).not.and t.not).not.change
    intro z x
    change ¬(¬(Tarski.lookup x 0:ℤ) = u 0 ∧ ¬seen (fun i => u (i+1)) _) ↔ seen u _
    constructor
    · intro h
      by_contra no
      exact h ⟨fun f => no ⟨0,f⟩,fun ⟨i,f⟩ => no ⟨i+1,f⟩⟩
    · rintro ⟨_|i,f⟩ ⟨l,m⟩
      · exact l f
      · exact m ⟨i,f⟩
  have t : Masked.Top S (fun x => ∃ j : Fin 3, (x:ℤ) = u j.val) :=
    Rays.finite_or (fun i => fixed S (u i.val))
  apply t.change
  intro _ x
  constructor
  · rintro ⟨i,h⟩; exact ⟨i.val,h⟩
  · rintro ⟨_|i,h⟩
    · exact ⟨0,h⟩
    cases i with
    | zero => exact ⟨1,h⟩
    | succ j =>
      refine ⟨2,h.trans ?_⟩
      change u (j+1+1) = u (1+1)
      rw [g,g 1]
      rcases show q = 0 ∨ q = 1 by omega with rfl|rfl <;> simp

private theorem oneFirst {q : ℕ} (e : Equation (coeff 1 q) u) (b : 1 ≤ q) :
    Masked.Top (single (power (max 2 q))) (seen u) := by
  let S := single (power (max 2 q))
  let a := u 1 - u 0
  have step' (i : ℕ) : u (i+1) = u i + (q:ℤ)^i*a := by
    have := mode e i
    simp only [Nat.cast_one,one_mul] at this
    unfold a; omega
  rcases b.eq_or_lt with rfl|b
  · have h (i : ℕ) : u i = a*i+u 0 := by
      induction i with
      | zero => simp
      | succ i ih => rw [step',ih]; simp; ring
    have f : Masked.Top S (fun x => ∃ j : ℕ, (x:ℤ) = a*j + u 0) := by
      apply Form.ex
      apply (signedLine S atTop.up top 1 a (u 0)).change
      simp
    apply f.change
    intro _ x
    exact exists_congr fun j => by simp [h j]
  let c := (q:ℤ)*u 0 - u 1
  let k := q-1
  have d : (k:ℤ) = (q:ℤ)-1 := by unfold k; omega
  have h (i : ℕ) : (k:ℤ)*u i = a*q^i + c := by
    induction i with
    | zero => rw [d]; unfold a c; ring
    | succ i ih => rw [step',mul_add,ih,d,pow_succ]; ring
  have f : Masked.Top S (fun x => ∃ y, power q y ∧ (k:ℤ)*x = a*(y:ℤ)+c) := by
    apply Form.ex
    apply Form.and _ (signedLine S atTop.up top k a c)
    have m : max 2 q = q := max_eq_right b
    simpa only [S,m,single] using (arg S (top (E := id))).member 3 (.inl rfl)
  apply f.change
  intro _ x
  constructor
  · rintro ⟨y,⟨j,rfl⟩,e⟩
    refine ⟨j,mul_left_cancel₀ (show (k:ℤ) ≠ 0 by omega) ?_⟩
    rw [h,e,Nat.cast_pow]
  · rintro ⟨j,e⟩
    exact ⟨_,⟨j,rfl⟩,by rw [e,h,Nat.cast_pow]⟩

theorem small (e : Equation (poly r s) u) (p : r.natAbs < 2) (q : r.natAbs ≤ s.natAbs) :
    Easy (observed u) := by
  have branch (i) : Masked.Top (single (power (max 2 (sq s)))) (seen (part u i)) := by
    have a := stride e i
    have b : sq r ≤ sq s := Nat.pow_le_pow_left q _
    have c : sq r ≤ 1 := Nat.pow_le_pow_left (show r.natAbs ≤ 1 by omega) 2
    rcases show sq r = 0 ∨ sq r = 1 by omega with h|h
    · rw [h] at a
      exact zeroFirst a
    · rw [h] at a b
      exact oneFirst a b
  exact easy_of (le_max_left 2 (sq s)) (combine _ (branch 0) (branch 1))

/-- The reduction test on the supplied data. Equal magnitudes of
opposite sign and every zero root are included in the easy side. -/
def Test (r s : ℤ) (u : Seq) := 2 ≤ r.natAbs ∧ Active r s u

theorem all_split (e : Equation (poly r s) u) (q : r.natAbs ≤ s.natAbs)
    (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔
      (Test r s u → Nat.RecursiveIn O (truth (reference r s)))) ∧
    (Compiles O (holds (observed u)) ↔ (Test r s u → Compiles O (holds (reference r s)))) := by
  rcases lt_or_ge r.natAbs 2 with p|p
  · obtain ⟨a,b⟩ := small e p q O
    have h : ¬ Test r s u := fun t => p.not_ge t.1
    exact ⟨⟨fun _ a => (h a).elim,fun _ => b⟩,⟨fun _ a => (h a).elim,fun _ => a⟩⟩
  · simpa only [Test,p,true_and] using classify e p q O

end Extensions.SignedRoots
