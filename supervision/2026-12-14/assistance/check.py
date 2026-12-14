"""Independent exact checks of Assistance pairlaw/samegraph at eb1facf.

Does not import or execute the research repository. The checks certify finite
classical optimizations; operational LOCC interpretation requires the manuscript
proof reviewed separately. Uses Fraction for flow/primal/dual certificates.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt
import json
from pathlib import Path
import mpmath as mp

GRAPHS = {
    0: [(0,2),(0,3),(0,4),(0,5),(1,6),(1,7),(1,8),(1,9)],
    2: [(0,1),(0,1),(2,3),(4,5),(0,6),(0,7),(1,8),(1,9)],
    4: [(0,1),(0,1),(0,1),(0,1),(2,3),(4,5),(6,7),(8,9)],
}

def one_copy_cut(k):
    g=GRAPHS[k]
    best=Q(1)
    witness=(0,0)
    for I in range(1<<8):
        a=I.bit_count()
        if a>=8: continue
        for J in range(1<<10):
            r=a+J.bit_count()
            if r>=8: continue
            edges=sum(1 for i in range(8) if not (I>>i&1)
                      for j in g[i] if not (J>>j&1))
            v=Q(edges,2*(8-r))
            if v<best: best,witness=v,(I,J)
    return best,witness

def tensor_table(k,n):
    edges=[(i,j) for i in range(8) for j in GRAPHS[k][i]]
    return {(tuple(x[0] for x in e),tuple(x[1] for x in e)):Q(1,16**n)
            for e in product(edges,repeat=n)}

def exact_flow(k,n):
    p=tensor_table(k,n)
    K=8**n
    marg={}
    for (x,y),v in p.items(): marg[y]=marg.get(y,Q(0))+v
    if k==0:
        h=sum(Q(comb(n,s),2**n)*Q(2)**(2*s-n) for s in range(n//2+1))
        above=sum(Q(comb(n,s),2**n) for s in range(n//2+1,n+1))
        z=above/(1-h)
        J={y for y in marg if 2*sum(j>=2 for j in y)<=n}
        cut=Q(K)*sum(v for (x,y),v in p.items() if y not in J)/(K-len(J))
        flow={(x,y):v*min(Q(1),z/(K*marg[y])) for (x,y),v in p.items()}
    elif k==2:
        z=Q(1,2**n)
        rows=set(product([0,1,4,5,6,7],repeat=n))
        columns=set(product([0,1,6,7,8,9],repeat=n))-{(6,)*n}
        cut=Q(K)*sum(v for (x,y),v in p.items() if x in rows and y not in columns)/(len(rows)-len(columns))
        match={0:0,1:1,2:2,3:4,4:6,5:7,6:8,7:9}
        flow={(x,y):v if y==tuple(match[i] for i in x) else Q(0) for (x,y),v in p.items()}
    else:
        rows=set(product(range(4),repeat=n))
        columns=set(product(range(2),repeat=n))
        assert len(rows)>len(columns)
        assert sum(v for (x,y),v in p.items() if x in rows and y not in columns)==0
        return {'k':k,'n':n,'success':'0','exact_zero_cut':True}
    assert cut==z
    assert sum(flow.values())==z
    rsum,csum={},{}
    for (x,y),v in flow.items():
        assert 0<=v<=p[x,y]
        rsum[x]=rsum.get(x,Q(0))+v
        csum[y]=csum.get(y,Q(0))+v
    assert all(v==z/K for v in rsum.values())
    assert max(csum.values())<=z/K
    return {'k':k,'n':n,'success':str(z),'exact_feasible_flow_and_equal_cut':True}

def sqrt_floor(x,scale=10**35):
    return Q(isqrt(x.numerator*scale*scale//x.denominator),scale)

def rat(x,scale=10**30):
    return Q(int(mp.floor(x*scale)),scale)

def one_copy_fidelity(k):
    mp.mp.dps=100
    if k==0:
        u=Q(1,4)
        rows=[rat(1/mp.sqrt(3))]*8
        cols=[rat(1-1/mp.sqrt(3))]*2+[Q(0)]*8
    elif k==4:
        u=Q(1,4)
        rows=[Q(0)]*4+[rat(1/mp.sqrt(2))]*4
        cols=[Q(1)]*2+[Q(0)]*8
    else:
        ustar=mp.findroot(lambda x:1/mp.sqrt(x)-1/mp.sqrt(mp.mpf('.5')-x)-1/mp.sqrt(1-x),(.13,.15))
        assert abs(20*ustar**4-48*ustar**3+40*ustar**2-12*ustar+1)<mp.mpf('1e-90')
        u=rat(ustar)
        rows=[Q(0)]*2+[rat(1/mp.sqrt(2))]*2+[rat(1/(2*mp.sqrt(1-ustar)))]*4
        cols=[rat(1/(2*mp.sqrt(mp.mpf('.5')-ustar)))]*2+[Q(0)]*8
    r={}
    for i,neighbors in enumerate(GRAPHS[k]):
        for j in neighbors:
            if k==0: value=u if j<2 else 1-u
            elif k==4: value=Q(1,4) if j<2 else Q(1,2)
            else: value=Q(1,2)-u if i<2 else Q(1,2) if i<4 else u if j<2 else 1-u
            r[i,j]=value
    assert all(sum(v for (a,b),v in r.items() if a==i)<=1 for i in range(8))
    assert all(sum(v for (a,b),v in r.items() if b==j)<=1 for j in range(10))
    lower=sum(sqrt_floor(v) for v in r.values())
    # Exact dual: sqrt(t) <= (a_i+b_j)t + 1/[4(a_i+b_j)].
    upper=sum(rows)+sum(cols)
    for i,j in r:
        price=rows[i]+cols[j]
        assert price>0
        upper+=1/(4*price)
    lo,hi=lower**2/128,upper**2/128
    assert 0<=lo<=hi<=1 and hi-lo<Q(1,10**24)
    scale=10**12
    lower_decimal=Q(lo.numerator*scale//lo.denominator,scale)
    upper_decimal=Q(hi.numerator*scale//hi.denominator+1,scale)
    return {'k':k,'squared_fidelity_lower':str(lower_decimal),'squared_fidelity_upper':str(upper_decimal),
            'display_interval':[float(lower_decimal),float(upper_decimal)],'exact_primal_dual_gap_lt':'1e-24',
            'u_proposal':str(u)}

def main():
    out={'source_commit':'eb1facf817a080494f8f3664497a9b78714f9cf0',
         'source_file':'notes/assistance.tex','labels':['pairlaw','samegraph','fullproduct'],
         'scope':'Independent exact finite classical checks, not a Lean proof or an execution of LOCC protocols.'}
    marginal=[]
    for k,g in GRAPHS.items():
        mA=[Q(len(row),16) for row in g]
        mB=[Q(sum(j in row for row in g),16) for j in range(10)]
        mC=[Q(1,16)]*16
        marginal.append((mA,mB,mC))
        assert len({(i,j) for i,row in enumerate(g) for j in row})==16
    assert marginal[0]==marginal[1]==marginal[2]
    out['identical_reduced_density_diagonals']=[[str(x) for x in v] for v in marginal[0]]
    out['one_copy_all_rectangle_cuts']=[{'k':k,'minimum':str(one_copy_cut(k)[0]),'witness_bitmasks':one_copy_cut(k)[1]} for k in GRAPHS]
    out['exact_tensor_flow_certificates']=[exact_flow(k,n) for k in GRAPHS for n in range(1,4)]
    out['one_copy_squared_fidelity_certificates']=[one_copy_fidelity(k) for k in GRAPHS]
    Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))

if __name__=='__main__': main()
