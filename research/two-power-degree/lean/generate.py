"""Generalize the existing separated-block front end in a temporary build directory.
All arguments are checked by Lean after generation. No original file is modified.
"""
from pathlib import Path
import re
def generate(core,out):
    def source(n):
        return (core/'FixedQuery'/(n+'.lean')).read_text(encoding="utf-8").replace('\r','')
    pieces=[r'''import FixedQuery.SeparationCut
import FixedQuery.Residue
import FixedQuery.SuffixWord
import FixedQuery.Eliminate
import Mathlib.Algebra.BigOperators.Fin

/-! A sequence-parametric version of the fixed-query front end. -/
namespace FixedQuery
structure GapData where
  f : ℕ → ℕ
  comp : Computable f
  start : ℕ → ℕ

namespace GapData
def term (B : GapData) (n : ℕ) : ℤ := B.f n
def linear {k : ℕ} (B : GapData) (a : Fin k → ℤ) (x : Fin k → ℕ) : ℤ :=
  ∑ i, a i * B.term (x i)
def Cut (B : GapData) : Prop :=
  ∀ {ι : Type} {H i : ℕ}, 1 ≤ H → B.start H ≤ i →
    ∀ (L G : Finset ι) (a : ι → ℤ) (x : ι → ℕ),
      (∑ j ∈ L, (a j).natAbs) ≤ H → (∑ j ∈ G, (a j).natAbs) ≤ H →
      (∀ j ∈ L, x j < 2 ^ (i + 1)) →
      (∀ j ∈ G, 2 ^ (i + 2) ≤ x j) →
      (∑ j ∈ G, a j * B.term (x j)) ≠ 0 →
      2 ^ i + (∑ j ∈ L, (a j * B.term (x j)).natAbs) <
        (∑ j ∈ G, a j * B.term (x j)).natAbs
end GapData
end FixedQuery
''']
    for n in ('SeparationCut','SeparationAtom','SeparationPositive','ToPoints','Flatten',
              'Residue','IndexForm','FixedDecider'):
        s=source(n)
        if n=='SeparationCut':
            s='namespace FixedQuery.Separation\nopen Local\nvariable {X V J : Type} {k : ℕ}\n'+s[s.index('structure Row '):]
        elif n=='Residue':
            s='namespace FixedQuery.Separation\nopen Local Computable\nvariable {X V : Type} [Primcodable X] {k : ℕ}\n'+s[s.index('/-- The arithmetic congruence'):]
        else:
            s=s[s.index('namespace FixedQuery.'):]
        s=s.replace('namespace FixedQuery.Front','namespace FixedQuery.GapFront')
        s=s.replace('end FixedQuery.Front','end FixedQuery.GapFront')
        s=re.sub(r'\bRow\b','GapRow',s)
        s=s.replace('theorem positive (','theorem gap_positive (').replace(':= positive b ',':= gap_positive b ')
        s=s.replace('theorem congruence (','theorem gap_congruence (').replace(':= congruence b ',':= gap_congruence b ')
        s=s.replace('B : ℕ','B : GapData').replace('2 ≤ R.B','R.B.Cut').replace('2 ≤ B','B.Cut')
        if n=='SeparationCut':
            a=s.index('  have hw :')
            b=s.index('  rw [← hi]',a)
            s=s[:b]+s[a:b].replace('have hw :','have hwG :').replace('∈ L,','∈ G,').replace('subset_univ L','subset_univ G')+s[b:]
            s=s.replace('R.wt n hw ?_', 'R.wt n hw hwG ?_')
        s=s.replace('Table.dyadic_separation hB','hB')
        s=s.replace('Table.width R.height 1','R.B.start R.height')
        s=s.replace('Table.width (1 + ∑ j, (a j).natAbs) 1','B.start (1 + ∑ j, (a j).natAbs)')
        s=s.replace('Table.width (1 + ∑ i, (a i).natAbs) 1','B.start (1 + ∑ i, (a i).natAbs)')
        s=s.replace('Table.linear','GapData.linear').replace('Table.term','GapData.term')
        s=s.replace('n * B^n','B.f n').replace('i * B^i','B.f i').replace('n * B ^ n','B.f n')
        s=s.replace('Primrec.nat_mul.to_comp.comp n ((primrec_power R.B).to_comp.comp n)','R.B.comp.comp n')
        s=s.replace('Primrec.nat_mul.to_comp.comp Computable.id (primrec_power B).to_comp','B.comp')
        s=s.replace('Nat.cast_mul,Nat.cast_pow,← sub_mul','Nat.cast_mul,← sub_mul')
        s=s.replace('GapData.term,Nat.cast_mul,Nat.cast_pow','GapData.term')
        s=re.sub(r'\bflatten','gap_flatten',s)
        if n=='FixedDecider':
            s=s[:s.index('/-- The nonuniform')] + s[s.index('theorem every_fixed_query'):]
        assert 'Table.' not in s and 'B^' not in s,n
        pieces.append('-- From FixedQuery/'+n+'.lean\n'+s.strip()+'\n')
    out.write_text('\n'.join(pieces),encoding='utf-8',newline='\n')

def tarski(core,out):
    def source(n):return (core/'FixedQuery'/(n+'.lean')).read_text(encoding="utf-8").replace('\r','')
    pieces=[r'''import Extensions.Separated
import FixedQuery.SentenceAtom
import FixedQuery.Tarski
import FixedQuery.TarskiFinite

namespace FixedQuery.TraceCode
open Tarski Eliminate

def member (B : GapData) (t : ℕ) := ∃ i : ℕ, t = B.f i

theorem member_comp (B : GapData) (hB : B.Cut) : ComputablePred (member B) := by
  let query : Query Unit Empty Unit Empty := .range () (.var ())
  apply (GapFront.fixed_query (u := fun x : ℕ => fun _ : Unit => x) 0 hB
    (g := Empty.elim) (fun a => nomatch a) (fun _ => Computable.id) query).of_eq
  intro x
  simp only [query, Query.sat, Term.eval, GapFront.seq, member, Int.natCast_inj,
    Int.natCast_nonneg, true_and]

private theorem pull {X : Type} [Primcodable X] {p : ℕ → Prop} {f : X → ℕ}
    (hp : ComputablePred p) (hf : Computable f) : ComputablePred (fun x => p (f x)) := by
  obtain ⟨g,hg,e⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f,hg.comp hf, by rw [e]; rfl⟩

private theorem branch {X : Type} [Primcodable X]
    {p q r : X → Prop} [DecidablePred p]
    (hp : PrimrecPred p) (hq : PrimrecPred q) (hr : ComputablePred r) :
    ComputablePred (fun x => if p x then q x else r x) := by
  classical
  refine ⟨inferInstance,(hp.decide.to_comp.cond hq.decide.to_comp hr.decide).of_eq ?_⟩
  intro x
  by_cases h : p x <;> simp [h]

end FixedQuery.TraceCode
''']
    for n in ('SentenceAtom','Sentence','TarskiStep','TarskiUpper','SentenceDegree'):
        s=source(n)
        if n=='SentenceAtom':
            s=('namespace FixedQuery.Tarski\n'+s[s.index('def atom ('):s.index('private def dropEnv')]+
               s[s.index('theorem atom_primrec'):s.index('theorem atom_uniform')]+
               'end FixedQuery.Tarski\n')
            s=s.replace('atom_primrec','atom_uniform').replace('PrimrecPred (fun p','ComputablePred (fun p')
            s=s.replace('primrec_branch','branch').replace('Wiring.range_primrec hB','member_comp B hB').replace('((member_comp B hB).comp ha)))','(pull (member_comp B hB) ha.to_comp)))')
        elif n=='SentenceDegree':
            s=('namespace FixedQuery.Tarski\nopen scoped Classical\n'+
               s[s.index('noncomputable def truth'):s.index('theorem truth_degree')]+
               'theorem truth_upper (B : GapData) (hB : B.Cut) (O : Set (ℕ →. ℕ))\n    (h : Nat.RecursiveIn O Jump.infOracle) : Nat.RecursiveIn O (truth B) := by\n'+
               s[s.index('  · intro h\n    obtain ⟨d,hd,ok⟩ := upper'):].replace('  · intro h\n    obtain ⟨d,hd,ok⟩ := upper','    obtain ⟨d,hd,ok⟩ := upper'))
        else:s=s[s.index('namespace FixedQuery.Tarski'):]
        s=s.replace('namespace FixedQuery.Tarski','namespace FixedQuery.TraceCode\nopen Tarski').replace('end FixedQuery.Tarski','end FixedQuery.TraceCode')
        s=re.sub(r'([({])B((?: [a-z]+)*) : ℕ([)}])',
                 lambda m:m[1]+'B : GapData'+m[3]+((' '+m[1]+m[2].strip()+' : ℕ'+m[3]) if m[2] else ''),s)
        s=s.replace('Numerical.rangeB','member').replace('2 ≤ B','B.Cut').replace('Front.seq','GapFront.seq').replace('Front.fixed_query','GapFront.fixed_query')
        pieces.append('-- From FixedQuery/'+n+'.lean\n'+s.strip()+'\n')
    out.write_text('\n'.join(pieces),encoding='utf-8',newline='\n')
