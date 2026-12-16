import Extensions.SignedRoots
import Extensions.SparseRows
import Extensions.Obstruction
import Extensions.Rotation
import Extensions.ResidueMask
import Extensions.Ultimate

/-! Synchronized powers. The upper direction depends on an arithmetic
hypothesis about shifts and sparse sums. See Synchronization.md. -/
namespace Extensions.Synchronized
open FixedQuery Jump Substitution Pooling Clipping Recurrences Content Solutions TwoRoots Windows
open WindowBound Bands Eliminate Filter
open scoped Classical

def Periods (F : System) := ∀ m : ℕ, 0 < m → ∀ j, ∀ᶠ h in F.moves, m ∣ h j

def Geometry (u : ℕ → ℕ) :=
  ∃ (L : Filter Move) (a : Paths.Returns L), Periods (Paths.system a) ∧ SparseRows.Sparse u a

/-- Rotation supplies the shift system and all periods. What remains
is to bound the lost returns for the chosen cut tests and construct
the sparse-row covers on that particular filter. -/
theorem geometry_of_rotation {ι : Type} {v : ℤ → ℝ} {C : ι → ℕ → Prop} {u : ℕ → ℕ}
    (hv : ∀ j, 0 < v j) (e : v 0 = 1) (r : Rotation.Rare v C)
    (b : SparseRows.Sparse u (Rotation.returns hv e r)) : Geometry u :=
  ⟨_,Rotation.returns hv e r,Rotation.periods hv C,b⟩

variable {F : System} {X I A : Type} {S : Scene X} {p q m : ℕ}

theorem residue (a : Periods F) (e : 0 < m) {v : X → ℕ} (f : Mobile F S v) :
    Straight F.moves X (Fin m) S (fun x => ⟨sum p q (v x) % m,Nat.mod_lt _ e⟩) := by
  obtain ⟨s,n,g⟩ := f.speed
  obtain ⟨r,l⟩ := f.close
  obtain ⟨b,h⟩ := F.flip r
  obtain ⟨k,d⟩ := F.linear b
  obtain ⟨t,P,hp,h₁⟩ := TailGame.cycle p m e
  obtain ⟨u,Q,hq,h₂⟩ := TailGame.cycle q m e
  refine ⟨n+k*(t+u)+1,fun x c z j => ?_⟩
  have sm := d _ _ (h _ _ (l x c))
  have big : t+u ≤ v x := by
    by_contra! h
    have := sm.trans (Nat.mul_le_mul_left k (Nat.succ_le_of_lt h))
    omega
  filter_upwards [g x c (by omega) j,a P hp (j+s),a Q hq (j+s)] with w b i r
  apply Fin.ext
  change sum p q (v (S.move x j w)) % m = sum p q (v x) % m
  rw [b,sum,sum,Nat.add_mod,h₁ _ (by omega) _ i,h₂ _ (by omega) _ r,← Nat.add_mod]

theorem residues (p q : ℕ) (a : Periods F) (e : 0 < m) (l : Row (X → ℕ))
    (h : ∀ i ∈ l, Mobile F S i.2) :
    ∃ c : Paint F S, ∀ x y, c.color x = c.color y →
      (m:ℤ) ∣ total (sum p q) (fun f => f x) l - total (sum p q) (fun f => f y) l := by
  induction l with
  | nil =>
    exact ⟨⟨Unit,inferInstance,fun _ => (),0,fun _ _ _ _ => Eventually.of_forall fun _ => rfl⟩,
      by simp [total]⟩
  | cons i l ih =>
    obtain ⟨c,b⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    let d : Paint F S := ⟨Fin m,inferInstance,_,residue (p := p) (q := q) a e (h i (by simp))⟩
    refine ⟨d.pair c,fun x y eq => ?_⟩
    have t : sum p q (i.2 x) % m = sum p q (i.2 y) % m :=
      congrArg Fin.val (Prod.mk.inj eq).1
    have u := b x y (Prod.mk.inj eq).2
    simp only [total,List.map_cons,List.sum_cons] at u ⊢
    rw [add_sub_add_comm,← mul_sub]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) u
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,← Int.natCast_emod,← Int.natCast_emod,t,sub_self,Int.zero_emod]

theorem div (p q : ℕ) (a : Periods F) (t : Term Unit A I) (e : 0 < m) :
    Respect F (Params.size (A := A)) (fun d v => (m:ℤ) ∣ t.eval (WindowBound.seq (sum p q)) d.value v) := by
  intro X C S _ s hs ctx
  obtain ⟨l,r,z,k,v,_,_,g⟩ := split_sum t s ctx hs (sum p q)
  obtain ⟨c,b⟩ := residues p q a e l v
  refine ⟨F.unit,0,c,fun x y i _ _ _ h => ?_⟩
  dsimp only
  rw [g,g]
  have u := Int.dvd_add_right (c := z i + total (sum p q) (fun f => f i) r +
    total (sum p q) (fun f => f y) l) (b x y h)
  convert u using 2
  ring

theorem exp_dom (p : ℕ) : Towers.Dom (fun x => p^x) := by
  obtain ⟨k,h⟩ := ((Towers.const p).mul Towers.input).exp (by decide : 0 < 3) le_rfl
  refine ⟨k,fun i => ?_⟩
  have t : p ≤ 3^p := (Nat.lt_pow_self (by decide : 1 < 3)).le
  exact (Nat.pow_le_pow_left t i).trans ((pow_mul 3 p i).symm.le.trans (h i))

theorem upper (hp : 2 ≤ p) (a : Geometry (sum p q)) (O : Set (ℕ →. ℕ))
    (h : Nat.RecursiveIn O haltOracle) : Compiles O (holds (sync p q)) := by
  obtain ⟨L,d,c,b⟩ := a
  apply WindowBound.compiler (u := sum p q) _ O h
  exact ⟨(Primrec.nat_add.comp (FixedQuery.Separation.primrec_power p)
    (FixedQuery.Separation.primrec_power q)).to_comp,
    fun i => (Nat.lt_pow_self (show 1 < p by omega)).le.trans (Nat.le_add_right _ _),
    (exp_dom p).add (exp_dom q),Paths.system d,
    fun t => signs (SparseRows.bands b) t,fun t _ g => div p q c t g⟩

theorem sum_degree (a : Geometry (sum 2 3)) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (sync 2 3)) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds (sync 2 3)) ↔ Nat.RecursiveIn O haltOracle) := by
  have h := upper (by decide : 2 ≤ 2) a O
  exact ⟨⟨fun g => lower O (.inl g),fun g => OneJump.compiler_truth _ (h g)⟩,
    ⟨fun g => lower O (.inr g),h⟩⟩

theorem degree {u : ℕ → ℤ} (hp : 2 ≤ p) (pq : p < q) (eq : Equation (coeff p q) u)
    (b : BinaryTernary p q) (a : Geometry (sum p q)) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔ (Mixed p q u → Nat.RecursiveIn O haltOracle)) ∧
    (Compiles O (holds (observed u)) ↔ (Mixed p q u → Nat.RecursiveIn O haltOracle)) := by
  have up : (Mixed p q u → Nat.RecursiveIn O haltOracle) → Compiles O (holds (observed u)) :=
    fun h => (classify hp pq eq O).2.mpr fun g => upper hp a O (h g)
  have dn : Nat.RecursiveIn O (truth (observed u)) → Mixed p q u → Nat.RecursiveIn O haltOracle :=
    fun h g => OneJump.lower ((reduction hp pq eq b g).decide h)
  exact ⟨⟨dn,fun h => OneJump.compiler_truth _ (up h)⟩,
    ⟨fun h => dn (OneJump.compiler_truth _ h),up⟩⟩

theorem fixed {u : ℕ → ℤ} (hp : 2 ≤ p) (pq : p < q) (eq : Equation (coeff p q) u)
    (a : Geometry (sum p q)) (z : ℕ) : ∃ c, Compiler.Decides c (holds (observed u) z) := by
  have oracle : Nat.RecursiveIn {haltOracle} haltOracle :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  obtain ⟨_,_,h⟩ := (classify hp pq eq {haltOracle}).2.mpr (fun _ => upper hp a _ oracle)
  exact ⟨_,h z⟩

theorem signed {r s : ℤ} {u : ℕ → ℤ} (e : Equation (SignedRoots.poly r s) u)
    (p : 2 ≤ r.natAbs) (q : r.natAbs < s.natAbs) (b : BinaryTernary r.natAbs s.natAbs)
    (a : Geometry (sum (SignedRoots.base r s r) (SignedRoots.base r s s))) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔ (SignedRoots.Active r s u → Nat.RecursiveIn O haltOracle)) ∧
    (Compiles O (holds (observed u)) ↔ (SignedRoots.Active r s u → Nat.RecursiveIn O haltOracle)) := by
  have up : (SignedRoots.Active r s u → Nat.RecursiveIn O haltOracle) → Compiles O (holds (observed u)) := by
    intro h
    apply (SignedRoots.classify e p q.le O).2.mpr
    intro g
    simp only [SignedRoots.reference,canonical,(SignedRoots.strict q).ne,↓reduceIte]
    exact upper (SignedRoots.sizes p q.le).1 a O (h g)
  have dn : Nat.RecursiveIn O (truth (observed u)) → SignedRoots.Active r s u → Nat.RecursiveIn O haltOracle :=
    fun h g => OneJump.lower ((SignedRoots.lower e p q b g).decide h)
  exact ⟨⟨dn,fun h => OneJump.compiler_truth _ (up h)⟩,
    ⟨fun h => dn (OneJump.compiler_truth _ h),up⟩⟩

end Extensions.Synchronized
