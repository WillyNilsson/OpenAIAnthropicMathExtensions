#!/usr/bin/env python3
"""Normalized measurement-first achievability search; not a converse.

Internal helper state: Bell edges ps,qr,rs and two pq pairs. Each helper
measures in an arbitrary local orthonormal basis. Outer Bell pairs supply
12 independent private pad bits. A target-only Slepian-Wolf LP gives an
achievable secret-key rate, hence a reliable GHZ rate under the source's
pure-source key-to-GHZ theorem.
"""
import argparse
import json
from pathlib import Path
import time
import numpy as np
import scipy
from scipy.linalg import expm
from scipy.optimize import linprog

DIMS = (4, 4, 8, 8)  # r,s,p,q
NAMES = ('A','B','C','r','s','p','q')
OUTER = ((0,3,2),(0,4,2),(1,4,2),(1,6,2),(2,5,2),(2,3,2))
PSI = np.zeros(DIMS, complex)
for x in range(2):
 for y in range(2):
  for z in range(2):
   for u in range(2):
    for v in range(2):
     PSI[2*y+z,2*x+z,4*x+2*u+v,4*y+2*u+v] = 1/np.sqrt(32)

BMASKS = [b for b in range(1,128) if b&7 != 7]
INC = np.array([[(b>>i)&1 for i in range(7)] for b in BMASKS],float)
INSIDE = np.array([sum(c for u,v,c in OUTER if (b>>u)&1 and (b>>v)&1) for b in BMASKS],float)
COMP = np.array([15 ^ ((b>>3)&15) for b in BMASKS])
AXES = [tuple(i for i in range(4) if not (s>>i)&1) for s in range(16)]


def apply(U, psi, axis):
 z=np.tensordot(U,psi,axes=(1,axis))
 return np.moveaxis(z,0,axis)


def state(Us):
 psi=PSI
 for i,U in enumerate(Us): psi=apply(U,psi,i)
 return psi


def evaluate(Us, gradient=False):
 psi=state(Us)
 probs=np.abs(psi)**2
 marg=[probs.sum(axis=a) if a else probs for a in AXES]
 ent=np.array([-np.sum(p[p>1e-300]*np.log2(p[p>1e-300])) for p in marg])
 cond=INSIDE+ent[15]-ent[COMP]
 lp=linprog(np.ones(7),A_ub=-INC,b_ub=-cond,bounds=(0,None),method='highs')
 if not lp.success: raise RuntimeError(lp.message)
 rate=12+ent[15]-lp.fun
 answer={'rate':float(rate),'entropies':ent.tolist(),'public_rates':lp.x.tolist(),
         'min_lp_slack':float(np.min(INC@lp.x-cond)),
         'normalization':float(probs.sum())}
 if not gradient:return answer
 weights=-lp.ineqlin.marginals
 coeff=np.bincount(COMP,weights=weights,minlength=16)
 coeff[15]+=1-weights.sum()
 g=np.zeros(DIMS)
 for s,c in enumerate(coeff):
  if abs(c)<1e-13:continue
  shape=tuple(DIMS[i] if (s>>i)&1 else 1 for i in range(4))
  g+=-c*(np.log2(np.maximum(marg[s],1e-30))+1/np.log(2)).reshape(shape)
 weighted=g*psi
 Ks=[]
 for axis,d in enumerate(DIMS):
  v=np.moveaxis(psi,axis,0).reshape(d,-1)
  w=np.moveaxis(weighted,axis,0).reshape(d,-1)
  a=v@w.conj().T
  Ks.append(a.conj().T-a)
 return answer,Ks


def gate_matrix(n, gate, qubits):
 d=2**n
 U=np.zeros((d,d),complex)
 if gate=='cx':
  a,b=qubits
  for x in range(d):
   y=x ^ (((x>>(n-1-a))&1)<<(n-1-b)); U[y,x]=1
 else:
  a=qubits[0]
  G={'h':np.array([[1,1],[1,-1]])/np.sqrt(2),'s':np.diag([1,1j])}[gate]
  for x in range(d):
   j=(x>>(n-1-a))&1
   for i in range(2):
    y=(x&~(1<<(n-1-a))) | (i<<(n-1-a));U[y,x]=G[i,j]
 return U

GATES={n:[gate_matrix(n,g,(a,)) for g in ('h','s') for a in range(n)]+[gate_matrix(n,'cx',(a,b)) for a in range(n) for b in range(n) if a!=b] for n in (2,3)}


def random_clifford(n,rng):
 U=np.eye(2**n,dtype=complex)
 for _ in range(40):U=GATES[n][rng.integers(len(GATES[n]))]@U
 return U


def perturb(Us,rng,amount):
 out=[]
 for U in Us:
  X=rng.normal(size=U.shape)+1j*rng.normal(size=U.shape)
  K=X-X.conj().T;K*=amount/np.linalg.norm(K)
  out.append(expm(K)@U)
 return out


def ascend(Us,maxsteps):
 history=[]
 cur,Ks=evaluate(Us,True)
 for it in range(maxsteps):
  norms=sum(np.linalg.norm(K)**2 for K in Ks)
  history.append(cur['rate'])
  if norms<1e-15:break
  step=min(1.,.4/np.sqrt(norms)); accepted=False
  for _ in range(18):
   trial=[expm(step*K)@U for U,K in zip(Us,Ks)]
   nxt=evaluate(trial)
   if nxt['rate']>cur['rate']+1e-10:
    Us=trial;cur,Ks=evaluate(Us,True);accepted=True;break
   step*=.5
  if not accepted:break
 return cur,Us,history


def main():
 ap=argparse.ArgumentParser();ap.add_argument('--samples',type=int,default=2000)
 ap.add_argument('--trials',type=int,default=30);ap.add_argument('--steps',type=int,default=150)
 ap.add_argument('--seed',type=int,default=20261214)
 ap.add_argument('--output',default='helper_measurement_omniscience_results.json')
 args=ap.parse_args();rng=np.random.default_rng(args.seed);start=time.time()
 best=[];sample_max=-1.;histogram={}
 for j in range(args.samples):
  Us=[random_clifford(n,rng) for n in (2,2,3,3)]
  ans=evaluate(Us);r=ans['rate'];histogram[str(round(r,9))]=histogram.get(str(round(r,9)),0)+1
  if r>sample_max+1e-9:
   sample_max=r;print('clifford best',j,r,flush=True)
  best.append((r,Us));best.sort(key=lambda t:-t[0]);best=best[:12]
 trials=[];global_max=sample_max;global_Us=best[0][1];global_ans=evaluate(global_Us)
 for j in range(args.trials):
  base=best[j%len(best)][1]
  amount=(.03,.15,.5,1.5,4.)[(j//len(best))%5]
  start_Us=perturb(base,rng,amount)
  initial=evaluate(start_Us)['rate'];ans,Us,history=ascend(start_Us,args.steps)
  trials.append({'initial':initial,'final':ans['rate'],'steps':len(history),'perturbation':amount,'history':history})
  if ans['rate']>global_max:
   global_max=ans['rate'];global_Us=Us;global_ans=ans
  print('nonclifford trial',j,initial,ans['rate'],len(history),flush=True)
 output={'scope':'normalized projective helper measurements plus target-only classical omniscience; numerical search, no global optimum certificate',
 'seed':args.seed,'numpy':np.__version__,'scipy':scipy.__version__,'samples':args.samples,'trials':args.trials,
 'clifford_best':sample_max,'clifford_histogram':histogram,'best':global_ans,'optimization':trials,
 'best_unitaries':[{'real':U.real.tolist(),'imag':U.imag.tolist()} for U in global_Us],
 'elapsed_seconds':time.time()-start}
 Path(args.output).write_text(json.dumps(output,indent=2)+'\n')
 print('FINAL',global_max,'saved',args.output,'seconds',time.time()-start,flush=True)

if __name__=='__main__':main()
