#!/usr/bin/env python3
"""Adversarial local-unitary search; numerical candidates are not proofs."""
from __future__ import annotations
import argparse,json,time
from pathlib import Path
import numpy as np
from scipy.linalg import expm

# Ports: Ar, As, Bs, Bq, Cp, Cr.
W=(3,4); L=(0,3,5)

def haar(m,rng):
 q,r=np.linalg.qr(rng.normal(size=(m,m))+1j*rng.normal(size=(m,m)))
 return q * (np.diag(r)/np.maximum(abs(np.diag(r)),1e-300)).conj()

def state(us,D):
 m=D*D
 return np.einsum('ai,bi,ci->abc',*us,optimize=True).reshape((D,)*6)/np.sqrt(m)

def entropy_and_action(psi,keep):
 other=tuple(i for i in range(6) if i not in keep)
 perm=keep+other
 a=psi.transpose(perm).reshape(int(np.prod([psi.shape[i] for i in keep])),-1)
 rho=a@a.conj().T
 vals,u=np.linalg.eigh((rho+rho.conj().T)/2)
 vals=np.maximum(vals,0)
 entropy=-np.dot(vals[vals>1e-14],np.log2(vals[vals>1e-14]))
 logs=np.log2(np.maximum(vals,1e-14))
 action=-(u*logs)@u.conj().T@a
 shape=tuple(psi.shape[i] for i in perm)
 action=action.reshape(shape).transpose(np.argsort(perm))
 return float(entropy),action

def evaluate(us,D,weight=2,gradient=True):
 psi=state(us,D)
 sw,aw=entropy_and_action(psi,W)
 sl,al=entropy_and_action(psi,L)
 f=sl+weight*sw
 if not gradient:return f,sw,sl,None
 action=al+weight*aw
 x=psi.reshape((D*D,)*3);y=action.reshape((D*D,)*3)
 ks=[]
 for site in range(3):
  order=(site,)+(tuple(i for i in range(3) if i!=site))
  xx=x.transpose(order).reshape(D*D,-1); yy=y.transpose(order).reshape(D*D,-1)
  z=yy@xx.conj().T
  k=-1j*(z-z.conj().T)
  ks.append((k+k.conj().T)/2)
 return f,sw,sl,ks

def latin_seed(D):
 m=D*D
 a=np.eye(m,dtype=complex);b=np.zeros((m,m),complex);c=np.zeros((m,m),complex)
 # label(r,s), B=(s,w=r+s), C=(w,r), giving exact minimum S(W)=log D.
 for r in range(D):
  for s in range(D):
   j=r*D+s;w=(r+s)%D
   b[s*D+w,j]=1;c[w*D+r,j]=1
 return [a,b,c]

def factor_seed(D):
 # GHZ_D on L ports tensor GHZ_D on R ports; S(L)=0, S(W)=2 log D.
 m=D*D
 a=np.eye(m,dtype=complex);b=np.zeros((m,m),complex);c=np.zeros((m,m),complex)
 for x in range(D):
  for y in range(D):
   j=x*D+y;b[y*D+x,j]=1;c[y*D+x,j]=1
 return [a,b,c]

def perturb(us,scale,rng):
 out=[]
 for u in us:
  h=rng.normal(size=u.shape)+1j*rng.normal(size=u.shape)
  h=(h+h.conj().T)/(2*np.sqrt(u.shape[0]))
  out.append(expm(1j*scale*h)@u)
 return out

def optimize(us,D,weight,maxiter):
 f,sw,sl,ks=evaluate(us,D,weight)
 for it in range(maxiter):
  norm=sum(np.linalg.norm(k)**2 for k in ks)
  if norm<1e-16:break
  step=0.2
  accepted=False
  for _ in range(20):
   cand=[expm(-1j*step*k)@u for k,u in zip(ks,us)]
   nf,nsw,nsl,_=evaluate(cand,D,weight,False)
   if nf <= f - 1e-5*step*norm:
    accepted=True;break
   step*=0.5
  if not accepted:break
  improvement=f-nf
  us=cand
  f,sw,sl,ks=evaluate(us,D,weight)
  if improvement<1e-12:break
 return us,{'D':D,'weight':weight,'objective':f,'S_W':sw,'S_L':sl,'candidate_inequality_slack':sl+2*sw-4*np.log2(D),'iterations':it+1,'gradient_norm':float(sum(np.linalg.norm(k)**2 for k in ks))}

def main():
 p=argparse.ArgumentParser();p.add_argument('--D',type=int,default=2);p.add_argument('--starts',type=int,default=18);p.add_argument('--iterations',type=int,default=500);args=p.parse_args()
 rng=np.random.default_rng(2026121327)
 D=args.D;m=D*D
 # Check the derivative sign and normalization at an ordinary full-rank point.
 us=[haar(m,rng) for _ in range(3)]
 f,sw,sl,ks=evaluate(us,D)
 eps=1e-6
 nf,*_=evaluate([expm(-1j*eps*k)@u for k,u in zip(ks,us)],D,gradient=False)
 expected=-sum(np.linalg.norm(k)**2 for k in ks)
 assert abs((nf-f)/eps-expected)<1e-3*max(1,abs(expected)),((nf-f)/eps,expected)
 rows=[];best=None;started=time.monotonic()
 for start in range(args.starts):
  seedtype=start%3
  if seedtype==0:us=[haar(m,rng) for _ in range(3)]
  elif seedtype==1:us=perturb(latin_seed(D),[0.03,0.2,0.6,1.5][(start//3)%4],rng)
  else:us=perturb(factor_seed(D),[0.03,0.2,0.6,1.5][(start//3)%4],rng)
  us,row=optimize(us,D,2,args.iterations)
  row['start']=start;row['seed_kind']=['haar','perturbed_latin','perturbed_factor'][seedtype]
  rows.append(row)
  if best is None or row['objective']<best['objective']:
   best=row
   np.savez(Path(__file__).with_name(f'audit_coherent_entropy_best_D{D}.npz'),A=us[0],B=us[1],C=us[2])
  print(json.dumps(row),flush=True)
 report={'status':'numerical search completed','scope':'Searches a candidate entropy inequality for locally unitary encodings of full-size GHZ. A nonnegative numerical minimum is not a proof.','seed':2026121327,'elapsed_seconds':time.monotonic()-started,'best':best,'rows':rows}
 Path(__file__).with_name(f'audit_coherent_entropy_search_D{D}.json').write_text(json.dumps(report,indent=2)+'\n')
 print('BEST',json.dumps(best),flush=True)
if __name__=='__main__':main()
