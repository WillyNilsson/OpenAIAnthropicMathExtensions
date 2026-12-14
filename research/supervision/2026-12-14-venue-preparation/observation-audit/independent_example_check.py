from pathlib import Path
import json, math, sys
from fractions import Fraction as F
import numpy as np

SOURCE = 'ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3'
# Direct tensor calculation from Eq. (codedomega), one raw bit H=(1).
# Local basis order: logical terminal bit, C flag, C data, D flag, D data.
# Retain the logical terminal subspace span{|00>,|11>} exactly.
core=[]
for swapped in (False,True):
    rho=np.zeros((32,32),dtype=np.float64)
    for a in range(2):
      for b in range(2):
        active=a^b
        for fc in range(2):
          for dc in range(2):
            for fd in range(2):
              for dd in range(2):
                dcc,ddc=(dd,dc) if (swapped and active) else (dc,dd)
                row=((((a*2+fc)*2+dc)*2+fd)*2+dd)
                col=((((b*2+fc)*2+dcc)*2+fd)*2+ddc)
                rho[row,col]=((-1)**((fc+fd)*active))/32
    # Reorder C=(flag,data) first; E=(logical terminal,D flag,D data).
    rho=rho.reshape((2,)*10).transpose(1,2,0,3,4,6,7,5,8,9).reshape(4,8,4,8)
    reduced=np.einsum('aiaj->ij',rho)
    assert np.array_equal(reduced,np.eye(8)/8)
    spectrum=np.linalg.eigvalsh(rho.reshape(32,32))
    assert np.allclose(spectrum[:16],0,rtol=0,atol=2e-17)
    assert np.allclose(spectrum[16:],1/16,rtol=0,atol=2e-17)
    core.append(rho)

squared={}
for order,subscripts in [(2,'aibj,bkal->ikjl'),(4,'aibj,bkcl,cmdn,doap->ikmojlnp')]:
    moment=np.einsum(subscripts,*([core[0]]*order),optimize=True)
    moment-=np.einsum(subscripts,*([core[1]]*order),optimize=True)
    # The entries and their squares are dyadic; exact result is checked below.
    value=float(np.vdot(moment,moment)*(8**order))
    squared[order]=F(value)
    del moment
assert squared=={2:F(3,64),4:F(45,32768)},squared

labels=[(F(1,60),1)]*32+[(F(4,60),1)]+[(F(2,60),-1)]*12
signed={j:sum(sign*p**j for p,sign in labels) for j in range(1,5)}
assert signed=={1:F(1,5),2:0,3:0,4:F(1,135000)}
assert sum(p for p,_ in labels)==1
negative_mass=sum(p for p,s in labels if s<0)
# Direct derivative of the same conditional report channel on each of two copies.
factors=[]
for b1 in (-1,1):
  for b2 in (-1,1):
    factors.append(sum(sign*p*p*(sign-signed[1])*(b1+b2) for p,sign in labels))
weak_score=sum(x*x for x in factors)/4*squared[2]
high_score=signed[4]**2*squared[4]
variance_high=F(3000**4,4)*high_score
variance_weak=F(200**2,2)*weak_score
Phi=lambda x:(1+math.erf(x/math.sqrt(2)))/2
prob0=Phi(math.sqrt(float(variance_high))/2)
prob1=Phi(math.sqrt(float(variance_high+variance_weak))/2)
assert variance_high==F(3125,2048)
assert variance_weak==F(4,3)
result={
 'source_commit':SOURCE,
 'method':'Independent direct dense tensor contraction of the one-bit core; not imported from check.py. Dyadic entries calculated in float64, exact rational squared results checked.',
 'numpy_version':np.__version__,
 'side_reduction':'I_8/8',
 'core_spectrum':'16 zero and 16 eigenvalues 1/16 (numeric eigensolver tolerance 2e-17)',
 'labels':len(labels),'negative_mass':str(negative_mass),
 'signed_powers':{str(k):str(v) for k,v in signed.items()},
 'open_moment_squared_differences':{str(k):str(v) for k,v in squared.items()},
 'weak_score_squared':str(weak_score),'high_score_squared':str(high_score),
 'limiting_signal_squared_without_bit':str(variance_high),
 'limiting_signal_squared_bit_increment':str(variance_weak),
 'limiting_success_without_bit':prob0,'limiting_success_with_bit':prob1,
 'probability_status':'Conditional on Theorem 84, asymptotic only; numeric example does not verify simulation theorem.'
}
path=Path(__file__).with_name('independent-example-check.json')
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
