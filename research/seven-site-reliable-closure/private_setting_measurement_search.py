#!/usr/bin/env python3
"""Operational helper measurements selected by private outer-link bits.

Each helper uses one outer pad bit as a two-valued private measurement
setting. Settings remain part of the jointly observed classical source;
none are silently made public. The exact trusted-helper classical key
capacity of that source is evaluated by the Csiszar-Narayan omniscience LP.
Only this single-copy measurement family is searched; block LOCC is not
exhausted. Continuous optimization is not an optimum certificate.
"""
import argparse,json,time
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog
import scipy
import helper_measurement_omniscience_search as base

DIMS=(2,2,2,2)+base.DIMS
ALL=(1<<8)-1
# Setting t_h is shared on an outer edge with the corresponding helper.
SETTINGS=((0,3),(0,4),(2,5),(1,6))  # Ar,As,Cp,Bq
UNSELECTED=base.INSIDE-np.array([sum(((b>>u)&1) and ((b>>v)&1) for u,v in SETTINGS) for b in base.BMASKS])
COMP=[]
for b in base.BMASKS:
 mask=sum(1<<j for j,(u,v) in enumerate(SETTINGS) if not (((b>>u)&1) and ((b>>v)&1)))
 mask|=sum(1<<(4+j) for j in range(4) if not (b>>(3+j))&1)
 COMP.append(mask)
COMP=np.array(COMP);MASKS=sorted(set(COMP)|{ALL});AXES={s:tuple(i for i in range(8) if not (s>>i)&1) for s in MASKS}
INITIAL=np.broadcast_to(base.PSI,DIMS).copy()/4


def state(Us):
 psi=INITIAL
 for h,pair in enumerate(Us):
  out=np.empty_like(psi)
  for t,U in enumerate(pair):
   idx=[slice(None)]*8;idx[h]=t
   out[tuple(idx)]=base.apply(U,psi[tuple(idx)],3+h)
  psi=out
 return psi


def evaluate(Us,gradient=False):
 psi=state(Us);prob=abs(psi)**2
 marg={s:prob.sum(axis=a) if a else prob for s,a in AXES.items()}
 ent={s:-np.sum(p[p>1e-300]*np.log2(p[p>1e-300])) for s,p in marg.items()}
 cond=UNSELECTED+ent[ALL]-np.array([ent[int(s)] for s in COMP])
 lp=linprog(np.ones(7),A_ub=-base.INC,b_ub=-cond,bounds=(0,None),method='highs')
 if not lp.success:raise RuntimeError(lp.message)
 rate=8+ent[ALL]-lp.fun
 ans={'rate':float(rate),'public_rates':lp.x.tolist(),'normalization':float(prob.sum()),'min_lp_slack':float(min(base.INC@lp.x-cond)),
 'entropies':{str(k):float(v) for k,v in ent.items()}}
 if not gradient:return ans
 w=-lp.ineqlin.marginals;coeff=np.bincount(COMP,weights=w,minlength=256);coeff[ALL]+=1-w.sum()
 g=np.zeros(DIMS)
 for s in MASKS:
  c=coeff[s]
  if abs(c)<1e-13:continue
  shape=tuple(DIMS[i] if (s>>i)&1 else 1 for i in range(8))
  g+=-c*(np.log2(np.maximum(marg[s],1e-30))+1/np.log(2)).reshape(shape)
 weighted=g*psi;Ks=[]
 for h,d in enumerate(base.DIMS):
  pair=[]
  for t in (0,1):
   idx=[slice(None)]*8;idx[h]=t
   v=np.moveaxis(psi[tuple(idx)],3+h,0).reshape(d,-1)
   z=np.moveaxis(weighted[tuple(idx)],3+h,0).reshape(d,-1)
   a=v@z.conj().T;pair.append(a.conj().T-a)
  Ks.append(pair)
 return ans,Ks


def perturb(Us,rng,amount):return [base.perturb(pair,rng,amount) for pair in Us]


def ascend(Us,maxsteps):
 cur,Ks=evaluate(Us,True);hist=[]
 for it in range(maxsteps):
  hist.append(cur['rate']);norms=sum(np.linalg.norm(k)**2 for pair in Ks for k in pair)
  if norms<1e-15:break
  step=min(1.,.4/np.sqrt(norms));ok=False
  for _ in range(18):
   trial=[[expm(step*k)@u for k,u in zip(kp,up)] for kp,up in zip(Ks,Us)]
   nxt=evaluate(trial)
   if nxt['rate']>cur['rate']+1e-10:
    Us=trial;cur,Ks=evaluate(Us,True);ok=True;break
   step*=.5
  if not ok:break
 return cur,Us,hist


def main():
 ap=argparse.ArgumentParser();ap.add_argument('--samples',type=int,default=200);ap.add_argument('--trials',type=int,default=16)
 ap.add_argument('--steps',type=int,default=100);ap.add_argument('--seed',type=int,default=20261215)
 ap.add_argument('--output',default='private_setting_measurement_results.json');args=ap.parse_args()
 rng=np.random.default_rng(args.seed);start=time.time();best=[];record=-1;hist={}
 identity=[[np.eye(d,dtype=complex)]*2 for d in base.DIMS]
 identity_ans=evaluate(identity);print('identity',identity_ans['rate'],flush=True)
 for j in range(args.samples):
  # Half the samples use nearby settings; half independent Clifford bases.
  Us=[]
  for n in (2,2,3,3):
   a=base.random_clifford(n,rng)
   b=(base.GATES[n][rng.integers(len(base.GATES[n]))]@a if j%2==0 else base.random_clifford(n,rng))
   Us.append([a,b])
  ans=evaluate(Us);r=ans['rate'];hist[str(round(r,9))]=hist.get(str(round(r,9)),0)+1
  if r>record+1e-9:record=r;print('clifford best',j,r,flush=True)
  best.append((r,Us));best.sort(key=lambda t:-t[0]);best=best[:6]
 global_ans=identity_ans;global_Us=identity;trials=[]
 for j in range(args.trials):
  # Also perturb the exact classical point, retaining nonclassical starts.
  original=(identity if j%7==6 else best[j%6][1]);amount=(.05,.5,2.)[(j//7)%3]
  first=perturb(original,rng,amount);initial=evaluate(first)['rate']
  ans,Us,history=ascend(first,args.steps)
  if ans['rate']>global_ans['rate']:global_ans=ans;global_Us=Us
  trials.append({'initial':initial,'final':ans['rate'],'steps':len(history),'amount':amount,'history':history})
  print('nonclifford',j,initial,ans['rate'],len(history),flush=True)
 out={'scope':'normalized private-setting local projective measurements; exact classical-source key capacity via omniscience; numerical search only',
 'seed':args.seed,'numpy':np.__version__,'scipy':scipy.__version__,'samples':args.samples,'trials':args.trials,'settings_edges':SETTINGS,
 'identity_rate':identity_ans['rate'],'clifford_best':record,'histogram':hist,'best':global_ans,'optimization':trials,
 'best_unitaries':[[{'real':u.real.tolist(),'imag':u.imag.tolist()} for u in pair] for pair in global_Us],
 'elapsed_seconds':time.time()-start}
 Path(args.output).write_text(json.dumps(out,indent=2)+'\n');print('FINAL',global_ans['rate'],'seconds',time.time()-start,flush=True)

if __name__=='__main__':main()
