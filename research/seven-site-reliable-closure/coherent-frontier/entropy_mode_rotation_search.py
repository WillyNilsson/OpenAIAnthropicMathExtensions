#!/usr/bin/env python3
"""Coherently rotate the nonflat mode-sharing equality family.

The fixed label involutions mix Latin/split modes and can entangle both
B/C codeword families. This tests a structured neighborhood not covered by
the one-controlled theorem. Finite nonviolations prove nothing globally.
"""
from __future__ import annotations

import argparse,json,sys,time
from pathlib import Path
import numpy as np

from entropy_symmetric_search import optimize_a
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import audit_coherent_entropy_search as old


def mode_seed():
    d=4;m=16;a=np.eye(m,dtype=complex);b=np.zeros((m,m),complex);c=b.copy()
    for r in range(d):
        ar,x=divmod(r,2)
        for s in range(d):
            bs,y=divmod(s,2);w=ar^bs
            f=w*2+((x+y)%2 if w==0 else x)
            g=w*2+((x+y)%2 if w==0 else y)
            i=r*d+s;b[s*d+f,i]=1;c[g*d+r,i]=1
    return [a,b,c]


def rotation(mask,theta,phase):
    u=np.eye(16,dtype=complex)
    for i in range(16):
        j=i^mask
        if j<i:continue
        z=np.exp(1j*phase);co,si=np.cos(theta),np.sin(theta)
        u[i,i]=u[j,j]=co;u[i,j]=si*z;u[j,i]=-si*z.conjugate()
    return u


def entanglement_basis(u,d):
    value=0.
    for i in range(d*d):
        m=u[:,i].reshape(d,d);eig=np.linalg.eigvalsh(m@m.conj().T)
        eig=eig[eig>1e-14];value-=float(eig@np.log2(eig))/(d*d)
    return value


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--iterations',type=int,default=300)
    parser.add_argument('--seed',type=int,default=2026121502)
    args=parser.parse_args();rng=np.random.default_rng(args.seed);seed=mode_seed()
    root=Path(__file__).parent;rows=[];best=None;bridge_best=None;started=time.monotonic()
    # Mask bits are (a,x,b,y); a xor b selects the mode.
    masks=[mask for mask in range(1,16) if ((mask>>3)^(mask>>1))&1]
    configs=[]
    for mask in masks:
        for theta in [.03,.15,.4,.7]:
            for phase in [0,np.pi/2]:
                configs.append((mask,mask,theta,theta,phase,phase))
    for mask in masks:
        partner=masks[(masks.index(mask)+3)%len(masks)]
        configs.append((mask,partner,.4,.4,0,np.pi/2))
        configs.append((mask,partner,.15,-.15,np.pi/2,0))
    for number,(mb,mc,tb,tc,pb,pc) in enumerate(configs):
        b=seed[1]@rotation(mb,tb,pb);c=seed[2]@rotation(mc,tc,pc)
        psi=old.state([seed[0],b,c],4)
        syl,_=old.entropy_and_action(psi,(3,5));syr,_=old.entropy_and_action(psi,(2,4))
        eb=entanglement_basis(b,4);ec=entanglement_basis(c,4);bridge_rhs=syl+syr-4-eb-ec
        for start in range(2):
            a=seed[0] if start==0 else old.haar(16,rng)
            a,row=optimize_a(a,b,c,4,args.iterations)
            row.update(number=number,B_mask=mb,C_mask=mc,theta_B=tb,theta_C=tc,phase_B=pb,phase_C=pc,start=start,
                       e_B=eb,e_C=ec,bridge_rhs=bridge_rhs,bridge_slack=row['S_L']-bridge_rhs)
            rows.append(row)
            if best is None or row['slack']<best['slack']:
                best=row;np.savez(root/'entropy_mode_rotation_best.npz',A=a,B=b,C=c)
            if bridge_best is None or row['bridge_slack']<bridge_best['bridge_slack']:
                bridge_best=row;np.savez(root/'entropy_mode_rotation_bridge_best.npz',A=a,B=b,C=c)
            if row['slack'] < -1e-7 or row['bridge_slack'] < -1e-7:
                print('NEGATIVE',json.dumps(row),flush=True)
        if number%8==0:print(json.dumps({'completed_configs':number+1,'best':best,'bridge_best':bridge_best}),flush=True)
        (root/'entropy_mode_rotation_results.json').write_text(json.dumps(dict(
            scope='Bounded correlated local-basis search about nonflat equality; no global-optimality claim.',
            seed=args.seed,cases=len(rows),elapsed_seconds=time.monotonic()-started,
            best=best,bridge_best=bridge_best,rows=rows),indent=2)+'\n')
    print(json.dumps({'cases':len(rows),'best':best,'bridge_best':bridge_best,'elapsed_seconds':time.monotonic()-started}),flush=True)


if __name__=='__main__':main()
