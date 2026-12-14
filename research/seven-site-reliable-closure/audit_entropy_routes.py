#!/usr/bin/env python3
"""Independent seven-site cut and six-port entropy relaxations; not a capacity proof."""
from __future__ import annotations
import itertools,json
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

VERTICES=('A','B','C','r','s','p','q')
EDGES=[('A','r',2),('A','s',2),('B','s',2),('B','q',2),('C','p',2),('C','r',2),('p','q',2),('p','s',1),('q','r',1),('r','s',1)]

def partitions(seq):
 if not seq:
  yield ()
  return
 first,*rest=seq
 for p in partitions(rest):
  yield ((first,),)+p
  for i in range(len(p)):
   yield p[:i]+((first,)+p[i],)+p[i+1:]

def graph_checks():
 parts=list(partitions(VERTICES))
 rows=[]
 for p in parts:
  if len(p)<2:continue
  block={v:i for i,b in enumerate(p) for v in b}
  cross=sum(w for a,b,w in EDGES if block[a]!=block[b])
  valid=all(set(b)&{'A','B','C'} for b in p)
  rows.append({'partition':[list(b) for b in p],'crossing':cross,'blocks':len(p),'bound':str(Fraction(cross,len(p)-1)),'recipient_valid':valid})
 valid=[r for r in rows if r['recipient_valid']]
 min_all=min(Fraction(r['bound']) for r in rows)
 min_target=min(Fraction(r['bound']) for r in valid)
 degree={v:sum(w for a,b,w in EDGES if v in (a,b)) for v in VERTICES}
 assert len(valid)==129
 assert min_target==4
 assert min_all==Fraction(17,6)
 min_cut=min(r['crossing'] for r in rows if r['blocks']==2)
 assert min_cut==4
 return {'total_bell_pairs':sum(w for _,_,w in EDGES),'degrees':degree,'partitions_checked':len(rows),'recipient_valid_partitions':len(valid),'minimum_recipient_partition_bound':str(min_target),'minimum_global_bipartite_cut':min_cut,'minimum_all_party_partition_bound':str(min_all),'all_party_minimizers':[r for r in rows if Fraction(r['bound'])==min_all],'recipient_minimizers':[r for r in valid if Fraction(r['bound'])==min_target]}

def entropy_lp(separable_pair_constraints:bool, all_three_pair_bounds:bool=False):
 # Six ports: Ar, As, Bs, Bq, Cp, Cr. Entropies normalized by log2(D).
 n=6; full=(1<<n)-1
 masks=list(range(1,full+1)); idx={m:i for i,m in enumerate(masks)}
 def vec(terms):
  v=np.zeros(full)
  for mask,coef in terms:
   if mask:v[idx[mask]]+=coef
  return v
 eq=[];beq=[];ineq=[];labels=[]
 def add_eq(terms,rhs):eq.append(vec(terms));beq.append(rhs)
 def add_ge(terms,label):ineq.append(-vec(terms));labels.append(label)
 add_eq([(full,1)],0)
 for m in masks:
  if m<full^m:add_eq([(m,1),(full^m,-1)],0)
 for i in range(n):add_eq([(1<<i,1)],1)
 blocks=[(0,1),(2,3),(4,5)]
 for a,b in blocks:add_eq([((1<<a)|(1<<b),1)],2)
 for i,j in itertools.combinations(range(n),2):
  rest=[k for k in range(n) if k not in (i,j)]
  for bits in range(1<<len(rest)):
   c=sum(1<<v for t,v in enumerate(rest) if bits>>t&1)
   add_ge([(c|1<<i,1),(c|1<<j,1),(c,-1),(c|1<<i|1<<j,-1)],f'CMI({i};{j}|{c})')
 if separable_pair_constraints:
  for ba,bb in itertools.combinations(blocks,2):
   ma=sum(1<<v for v in ba);mb=sum(1<<v for v in bb)
   for a in range(1,full+1):
    if a&~ma:continue
    for b in range(1,full+1):
     if b&~mb:continue
     add_ge([(a|b,1),(a,-1)],f'sep H({b}|{a})')
     add_ge([(a|b,1),(b,-1)],f'sep H({a}|{b})')
 U=(1<<0)|(1<<5);V=(1<<1)|(1<<2);W=(1<<3)|(1<<4);L=(1<<0)|(1<<3)|(1<<5)
 if all_three_pair_bounds:
  # Pair entropy lower bounds = 1 already follow from separability and flat ports.
  for mask in (U,V,W):add_eq([(mask,1)],1)
 objective=vec([(L,1)]) if all_three_pair_bounds else vec([(L,1),(W,2)])
 result=linprog(objective,A_ub=np.asarray(ineq),b_ub=np.zeros(len(ineq)),A_eq=np.asarray(eq),b_eq=np.asarray(beq),bounds=(0,None),method='highs')
 assert result.success,result.message
 # Rationalize and check all constraints exactly on the primal entropy vector.
 x=[Fraction(float(v)).limit_denominator(10000) for v in result.x]
 assert all(v>=0 for v in x)
 def dot(row):return sum(Fraction(int(a))*b for a,b in zip(row,x))
 assert all(dot(row)==Fraction(rhs) for row,rhs in zip(eq,beq))
 assert all(dot(row)<=0 for row in ineq)
 # The HiGHS dual is also rationalized and verified exactly, so the LP optimum
 # (as opposed to its physical relevance) has a primal/dual certificate.
 y=[Fraction(float(v)).limit_denominator(10000) for v in result.ineqlin.marginals]
 z=[Fraction(float(v)).limit_denominator(10000) for v in result.eqlin.marginals]
 r=[Fraction(float(v)).limit_denominator(10000) for v in result.lower.marginals]
 assert all(v<=0 for v in y) and all(v>=0 for v in r)
 for j in range(full):
  assert Fraction(int(objective[j])) == sum(Fraction(int(a[j]))*b for a,b in zip(ineq,y))+sum(Fraction(int(a[j]))*b for a,b in zip(eq,z))+r[j]
 primal=sum(Fraction(int(c))*v for c,v in zip(objective,x))
 dual=sum(Fraction(b)*v for b,v in zip(beq,z))
 assert primal==dual
 return {'separable_pair_conditional_entropy_constraints':separable_pair_constraints,'all_three_disjoint_pair_entropy_bounds':all_three_pair_bounds,'objective':('S(Ar Bq Cr)' if all_three_pair_bounds else 'S(Ar Bq Cr)+2 S(Bq Cp)')+', normalized log2(D)=1','minimum':str(primal),'S_L':str(x[idx[L]]),'S_U':str(x[idx[U]]),'S_V':str(x[idx[V]]),'S_W':str(x[idx[W]]),'constraints':{'equalities':len(eq),'inequalities':len(ineq)},'rational_primal_feasible':True,'rational_dual_feasible':True,'primal_dual_values_match':True,'dual_nonzero_equalities':{str(i):str(v) for i,v in enumerate(z) if v},'dual_nonzero_inequalities':{labels[i]:str(v) for i,v in enumerate(y) if v},'dual_nonzero_nonnegativity':{str(m):str(v) for m,v in zip(masks,r) if v},'entropy_vector':{str(m):str(v) for m,v in zip(masks,x)},'warning':'Feasible entropy vectors are only an outer relaxation. No realizability by a locally encoded GHZ state follows.'}

def main():
 report={'graph':graph_checks(),'entropy_relaxations':[entropy_lp(False),entropy_lp(True),entropy_lp(True,True)]}
 path=Path(__file__).with_name('audit_entropy_routes.json')
 path.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({'graph':{k:v for k,v in report['graph'].items() if not k.endswith('minimizers')},'entropy_relaxations':[{k:v for k,v in row.items() if k not in ('entropy_vector','dual_nonzero_equalities','dual_nonzero_inequalities','dual_nonzero_nonnegativity')} for row in report['entropy_relaxations']]},indent=2))
if __name__=='__main__':main()
