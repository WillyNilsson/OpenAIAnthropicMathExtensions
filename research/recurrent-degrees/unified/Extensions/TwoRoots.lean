import Mathlib.Tactic.LinearCombination
import Extensions.Unary
import Extensions.OneJump

/-! A complete reduction for every initial vector in a two-root equation.
The roots are integers 2 ≤ p ≤ q. Observations discard negative
values. All nontrivial growing solutions have the strength of the
synchronized sum for distinct roots, or the weighted power for a
repeated root, even when the initial terms are negative. -/
namespace Extensions.TwoRoots
open FixedQuery Jump Substitution Clipping Recurrences Content Solutions Formula Terms Clock Pooling

def coeff (p q : ℕ) (i : Fin 2) : ℤ :=
  if i.val = 0 then -(p:ℤ)*q else (p:ℤ)+q

def sum (p q n : ℕ) := p^n + q^n
def sync (p q : ℕ) := single (fun x => ∃ n, x = sum p q n)

def Mixed (p q : ℕ) (u : ℕ → ℤ) := (p:ℤ)*u 0 < u 1 ∧ u 1 ≠ (q:ℤ)*u 0

def Easy (S : Signature) := ∀ O : Set (ℕ →. ℕ),
  Compiles O (holds S) ∧ Nat.RecursiveIn O (truth S)

variable {u : ℕ → ℤ} {p q : ℕ}

theorem roots (p q : ℕ) : Factors.Root (coeff p q) p ∧ Factors.Root (coeff p q) q := by
  constructor <;> simp [Factors.Root,coeff,Fin.sum_univ_succ] <;> ring

theorem sum_solution (p q : ℕ) : Equation (coeff p q) (fun n => (sum p q n:ℤ)) := by
  intro n
  simp [Fin.sum_univ_succ,sum,coeff,pow_add]
  ring

theorem sum_range (p q : ℕ) : observed (fun n => (sum p q n:ℤ)) = sync p q := by
  funext t x
  simp [observed,single,sync]

theorem at_two (eq : Equation (coeff p q) u) (n : ℕ) :
    u (n+2) = -(p:ℤ)*q*u n + ((p:ℤ)+q)*u (n+1) := by
  simpa [Fin.sum_univ_succ,coeff] using eq n

theorem mode (eq : Equation (coeff p q) u) (n : ℕ) :
    u (n+1) - (p:ℤ)*u n = (q:ℤ)^n * (u 1 - (p:ℤ)*u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [at_two eq n,pow_succ,mul_comm ((q:ℤ)^n) (q:ℤ),mul_assoc (q:ℤ) ((q:ℤ)^n),← ih]
    ring

theorem eventually_pos (hp : 2 ≤ p) (pq : p ≤ q) (eq : Equation (coeff p q) u)
    (h : (p:ℤ)*u 0 < u 1) :
    ∃ k, ∀ n ≥ k, 0 < u n ∧ u n < u (n+1) := by
  have P : (2:ℤ) ≤ p := by omega
  have Q : (p:ℤ) ≤ q := by omega
  have gain (n) : (p:ℤ)^n ≤ u (n+1) - (p:ℤ)*u n := by
    rw [mode eq n]
    exact (pow_le_pow_left₀ (by omega) Q n).trans (le_mul_of_one_le_right
      (pow_nonneg (by omega) n) (by omega))
  have pump (n : ℕ) : (p:ℤ)^n*(u 0*p+(n:ℤ)) ≤ (p:ℤ)*u n := by
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      have t := mul_le_mul_of_nonneg_left ih (show (0:ℤ) ≤ p by omega)
      have g := mul_le_mul_of_nonneg_left (gain n) (show (0:ℤ) ≤ p by omega)
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [t,g]
  refine ⟨(-(u 0*p)).toNat+1,fun n hn => ?_⟩
  have pos : 0 < (p:ℤ)^n := pow_pos (by omega) _
  have f := (mul_pos pos (show 0 < u 0*p+(n:ℤ) by omega)).trans_le (pump n)
  have g : 0 < u n := pos_of_mul_pos_right f (by omega)
  have b := gain n
  exact ⟨g,by nlinarith⟩

theorem minimal_det (det : u 0 * u 2 - u 1 * u 1 ≠ 0) : Content.Minimal 2 u := by
  intro j hj a ha s
  have small {w} (k : Span u (· < 1) w) : ∃ b : ℤ, ∀ n, w n = b*u n := by
    induction k with
    | nil => exact ⟨0,by simp⟩
    | @shift i hi => exact ⟨1,by simp [show i = 0 by omega]⟩
    | scale b _ ih =>
      obtain ⟨d,e⟩ := ih
      exact ⟨b*d,fun n => by simp [e,mul_assoc]⟩
    | sub _ _ ih jh =>
      obtain ⟨d,e⟩ := ih
      obtain ⟨f,g⟩ := jh
      exact ⟨d-f,fun n => by simp [e,g,sub_mul]⟩
  interval_cases j
  · have zero {w} (k : Span u (· < 0) w) : ∀ n, w n = 0 := by
      induction k with
      | nil => simp
      | shift h => omega
      | scale _ _ ih => simp [ih]
      | sub _ _ ih jh => simp [ih,jh]
    have z (n) := (mul_eq_zero.mp (zero s n)).resolve_left ha
    exact det (by simp [z 0,z 1])
  · obtain ⟨b,g⟩ := small s
    apply mul_ne_zero ha det
    have z := g 0
    have t := g 1
    dsimp at z t
    linear_combination u 0 * t - u 1 * z

private theorem minimal_of (eq : Equation (coeff p q) u) (h : Mixed p q u) :
    Content.Minimal 2 u := by
  have det : u 0 * u 2 - u 1 * u 1 ≠ 0 := by
    have e : u 0 * u 2 - u 1 * u 1 =
        -(u 1 - (p:ℤ)*u 0)*(u 1 - (q:ℤ)*u 0) := by rw [at_two eq 0]; ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h.1.ne')) (sub_ne_zero.mpr h.2)
  exact minimal_det det

theorem mixed (hp : 2 ≤ p) (pq : p < q) (eq : Equation (coeff p q) u)
    (h : Mixed p q u) : Masked.Equivalent (observed u) (sync p q) := by
  have g := eventually_pos hp pq.le eq h.1
  let s := fun n => (sum p q n:ℤ)
  have hs : Mixed p q s := by
    simp [Mixed,s,sum]; omega
  have se := sum_solution p q
  obtain ⟨l,a⟩ := g
  obtain ⟨k,b⟩ := eventually_pos hp pq.le se hs.1
  rw [← sum_range]
  exact ⟨Recovery.transfer se (minimal_of se hs) ⟨k,fun i e => (b i e).2⟩ eq,
    Recovery.transfer eq (minimal_of eq h) ⟨l,fun i e => (a i e).2⟩ se⟩

theorem lower (O : Set (ℕ →. ℕ)) (h : Nat.RecursiveIn O (truth (sync 2 3)) ∨
    Compiles O (holds (sync 2 3))) : Nat.RecursiveIn O haltOracle := by
  let s := fun n => (sum 2 3 n:ℤ)
  have hs : Mixed 2 3 s := by simp [Mixed,s,sum]
  have se := sum_solution 2 3
  obtain ⟨k,b⟩ := eventually_pos (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) se hs.1
  rw [← sum_range] at h
  exact OneJump.growing_lower se (minimal_of se hs) ⟨k,fun i e => (b i e).2⟩
    (roots 2 3).1 (roots 2 3).2 h

theorem easy_of {b : ℕ} (h : 2 ≤ b) (tr : Translates (observed u) (single (power b))) :
    Easy (observed u) := by
  intro O
  have hc := tr.compiler (Unary.compiler b h O)
  exact ⟨hc,OneJump.compiler_truth _ hc⟩

theorem finite_tail (S : Signature) (h : ∃ k, ∀ n ≥ k, u n < 0) :
    Masked.Top S (fun x => ∃ n, (x:ℤ) = u n) := by
  obtain ⟨k,neg⟩ := h
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i : Fin k => (u i.val).toNat)).bddAbove
  have none (x : ℕ) (g : b+1 ≤ x) (e : ∃ n, (x:ℤ) = u n) : False := by
    obtain ⟨n,r⟩ := e
    by_cases z : n < k
    · have l : (u n).toNat ≤ b := hb (Set.mem_range_self (⟨n,z⟩ : Fin k))
      omega
    · have := neg n (by omega)
      omega
  exact Masked.periodic_form ⟨b+1,1,by decide,fun x f y g _ =>
    ⟨fun a => (none x f a).elim,fun a => (none y g a).elim⟩⟩ _

theorem vanishes (h : ∃ k, ∀ n ≥ k, u n < 0) : Easy (observed u) :=
  easy_of (by decide : 2 ≤ 2) (single_tr (close (finite_tail _ h)))

theorem geometric (hp : 2 ≤ p) (e : ∀ i, u i = (p:ℤ)^i * u 0) :
    Masked.Top (single (power p)) (fun x => ∃ n, (x:ℤ) = u n) := by
  by_cases a : u 0 < 0
  · apply finite_tail
    refine ⟨0,fun n _ => ?_⟩
    rw [e n]
    exact mul_neg_of_pos_of_neg (pow_pos (by omega) _) a
  let S := single (power p)
  suffices q : Masked.Top S (fun x => ∃ y, power p y ∧ x = y*(u 0).toNat) by
    apply q.change
    intro _ x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,f⟩
      exact ⟨i,by rw [e i,f,Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by omega)]⟩
    · rintro ⟨i,f⟩
      rw [e i] at f
      refine ⟨_,⟨i,rfl⟩,?_⟩
      apply Int.ofNat_inj.mp
      rw [Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by omega),f]
  apply Form.ex
  exact ((arg S top).member 3 (.inl rfl)).and (((arg S top).scale (u 0).toNat).eqVar atTop.up)

private theorem pure_root (hp : 2 ≤ p) (eq : Equation (coeff p q) u)
    (h : u 1 = (p:ℤ)*u 0) : Easy (observed u) := by
  apply easy_of hp
  apply single_tr
  apply close
  apply geometric hp
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have e := mode eq i
    rw [h,sub_self,mul_zero,sub_eq_zero] at e
    rw [e,ih,pow_succ]
    ring

theorem unmixed (hp : 2 ≤ p) (pq : p ≤ q) (eq : Equation (coeff p q) u)
    (h : ¬Mixed p q u) : Easy (observed u) := by
  rcases lt_trichotomy (u 1) ((p:ℤ)*u 0) with a|a|a
  · have g : Equation (coeff p q) (fun i => -u i) := by
      intro i
      simp only [eq i, mul_neg,Finset.sum_neg_distrib]
    obtain ⟨k,b⟩ := eventually_pos hp pq g (by rw [mul_neg]; omega)
    exact vanishes ⟨k,fun n l => neg_pos.mp (b n l).1⟩
  · exact pure_root hp eq a
  · have e : coeff p q = coeff q p := by
      funext i
      simp [coeff,mul_comm,add_comm]
    rw [e] at eq
    exact pure_root (by omega) eq (by by_contra f; exact h ⟨a,f⟩)

theorem repeated (hp : 2 ≤ p) (eq : Equation (coeff p p) u)
    (h : (p:ℤ)*u 0 < u 1) :
    Masked.Equivalent (observed u) (single (Numerical.rangeB p)) := by
  let v : ℕ → ℤ := fun i => (i:ℤ)*p^i
  have dbl : Factors.Double (coeff p p) p := by
    refine ⟨(roots p p).1,?_⟩
    simp [Fin.sum_univ_succ,coeff]
    ring
  have ev : Equation (coeff p p) v := Factors.weighted_solution dbl
  have mv : Mixed p p v := by
    simp [v,Mixed]; omega
  have mu : Mixed p p u := ⟨h,h.ne'⟩
  have e : single (Numerical.rangeB p) = observed v := by
    funext t x
    simp [single,Numerical.rangeB,observed,v]
    exact exists_congr fun _ => by norm_cast
  obtain ⟨j,g⟩ := eventually_pos hp le_rfl eq h
  obtain ⟨k,b⟩ := eventually_pos hp le_rfl ev mv.1
  rw [e]
  exact ⟨Recovery.transfer ev (minimal_of ev mv) ⟨k,fun i t => (b i t).2⟩ eq,
    Recovery.transfer eq (minimal_of eq mu) ⟨j,fun i t => (g i t).2⟩ ev⟩

/-- All signed solutions, including nonminimal presentations. For equal
roots the canonical language is the weighted range. -/
def canonical (p q : ℕ) := if p = q then single (Numerical.rangeB p) else sync p q

theorem positive_roots (hp : 2 ≤ p) (pq : p ≤ q) (eq : Equation (coeff p q) u)
    (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔
      (Mixed p q u → Nat.RecursiveIn O (truth (canonical p q)))) ∧
    (Compiles O (holds (observed u)) ↔ (Mixed p q u → Compiles O (holds (canonical p q)))) := by
  by_cases h : Mixed p q u
  · have tr : Masked.Equivalent (observed u) (canonical p q) := by
      rcases pq.eq_or_lt with rfl|e
      · simp only [canonical,↓reduceIte]
        exact repeated hp eq h.1
      · simp only [canonical,e.ne,↓reduceIte]
        exact mixed hp e eq h
    obtain ⟨a,b⟩ := tr
    exact ⟨⟨fun e _ => b.decide e,fun e => a.decide (e h)⟩,
      ⟨fun e _ => b.compiler e,fun e => a.compiler (e h)⟩⟩
  · obtain ⟨a,b⟩ := unmixed hp pq eq h O
    exact ⟨⟨fun _ a => (h a).elim,fun _ => b⟩,⟨fun _ a => (h a).elim,fun _ => a⟩⟩

theorem classify (hp : 2 ≤ p) (pq : p < q) (eq : Equation (coeff p q) u) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔ (Mixed p q u → Nat.RecursiveIn O (truth (sync p q)))) ∧
    (Compiles O (holds (observed u)) ↔ (Mixed p q u → Compiles O (holds (sync p q)))) := by
  simpa only [canonical,pq.ne,↓reduceIte] using positive_roots hp pq.le eq O

open scoped Classical in
theorem repeated_codes (hp : 2 ≤ p) (eq : Equation (coeff p p) u) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔ ((p:ℤ)*u 0 < u 1 →
      Nat.RecursiveIn O (fun z => Part.some (if Tarski.sat p z 0 then 0 else 1)))) ∧
    (Compiles O (holds (observed u)) ↔ ((p:ℤ)*u 0 < u 1 → Compiles O (Tarski.sat p))) := by
  have m : Mixed p p u ↔ (p:ℤ)*u 0 < u 1 := ⟨And.left,fun h => ⟨h,h.ne'⟩⟩
  have g := positive_roots hp le_rfl eq O
  simp only [m,canonical,↓reduceIte] at g
  unfold truth at g ⊢
  rwa [Masks.standard] at g

theorem hard : ¬Nat.RecursiveIn ∅ haltOracle := by
  intro h
  have a : Partrec haltOracle := Partrec.nat_iff.mpr
    (Nat.RecursiveIn.partrec_of_oracle (Set.forall_mem_empty.mpr ⟨⟩) h)
  let f (z : ℕ) := (haltOracle z).get (by unfold haltOracle; trivial)
  have hc : Computable f := a.of_eq_tot fun z => Part.get_mem _
  apply ComputablePred.halting_problem 0
  apply (Primrec.eq.decide.to_comp.comp (Computable.const 0) (hc.comp
    (Primrec₂.natPair.to_comp.comp Computable.encode (Computable.const 0)))).computablePred.of_eq
  intro c
  rw [← haltOracle_spec]
  have m : f (Nat.pair (Encodable.encode c) 0) ∈ haltOracle (Nat.pair (Encodable.encode c) 0) := Part.get_mem _
  exact ⟨fun e => by rw [← e] at m; exact m,fun v => Part.mem_unique v m⟩

private theorem root_read {b r : ℕ} (a : 0 < r)
    (h : Defines (observed u) (power (b^r))) : Defines (observed u) (power b) := by
  let S := observed u
  let R := single (power (b^r))
  apply close
  apply liftForm (single_tr h)
  have q : Masked.Top R (fun x => ∃ j : Fin r, ∃ y, power (b^r) y ∧ x = y*b^j.val) := by
    apply Rays.finite_or
    intro i
    apply Form.ex
    exact ((arg R top).member 3 (.inl rfl)).and (((arg R top).scale (b^i.val)).eqVar atTop.up)
  apply q.change
  intro _ x
  constructor
  · rintro ⟨j,_,⟨k,rfl⟩,e⟩
    exact ⟨r*k+j,by rw [pow_add,pow_mul]; exact e⟩
  · rintro ⟨k,e⟩
    exact ⟨⟨k%r,Nat.mod_lt _ a⟩,_,⟨k/r,rfl⟩,
      by rw [e,← pow_mul,← pow_add]; simp [Nat.div_add_mod]⟩

def BinaryTernary (p q : ℕ) :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ((p = 2^r ∧ q = 3^s) ∨ (p = 3^s ∧ q = 2^r))

theorem reduction (hp : 2 ≤ p) (pq : p < q) (eq : Equation (coeff p q) u)
    (a : BinaryTernary p q) (h : Mixed p q u) :
    Translates two (observed u) := by
  obtain ⟨k,b⟩ := eventually_pos hp pq.le eq h.1
  have g : Growing u := ⟨k,fun i e => (b i e).2⟩
  have m := minimal_of eq h
  have l := Factors.powers eq m g (roots p q).1
  have t := Factors.powers eq m g (roots p q).2
  obtain ⟨r,s,fr,fs,⟨e,f⟩|⟨e,f⟩⟩ := a
  · rw [e] at l
    rw [f] at t
    exact pair_tr (root_read fr l) (root_read fs t)
  · rw [e] at l
    rw [f] at t
    exact pair_tr (root_read fr t) (root_read fs l)

/-- Decidability is completely classified for the signed two-root
equations in the binary and ternary families, independently of any
upper bound in the hard case. -/
theorem decidability (hp : 2 ≤ p) (pq : p < q) (eq : Equation (coeff p q) u)
    (a : BinaryTernary p q) :
    (Nat.RecursiveIn ∅ (truth (observed u)) ↔ ¬Mixed p q u) ∧
    (Compiles ∅ (holds (observed u)) ↔ ¬Mixed p q u) := by
  have n : Nat.RecursiveIn ∅ (truth (observed u)) → ¬Mixed p q u := fun f h =>
    hard (OneJump.lower ((reduction hp pq eq a h).decide f))
  exact ⟨⟨n,fun h => (unmixed hp pq.le eq h ∅).2⟩,
    ⟨fun f => n (OneJump.compiler_truth _ f),fun h => (unmixed hp pq.le eq h ∅).1⟩⟩

end Extensions.TwoRoots
