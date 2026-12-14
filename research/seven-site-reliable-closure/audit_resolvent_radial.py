#!/usr/bin/env python3
"""Independent exact radial check of the parallel resolvent counterexample.

This checks recurrences and norms, not a seven-site capacity theorem.
"""
from fractions import Fraction as F
import json, math
from math import comb
from pathlib import Path

EPS=F(1,54)
A=F(3,8)
B=F(2,3)
CA=F(10,21)
CB=F(11,21)
def f(r):return CA*(-A)**r+CB*(-B)**r
def sphere(r):return 1 if r==0 else 6*4**(r-1)
def main():
 assert A*B==F(1,4)
 assert 4*(A+B)==4+9*EPS
 assert CA+CB==1
 assert (3*f(0)+6*f(1))/9==-EPS*f(0)
 for r in range(1,129):
  assert (f(r-1)+4*f(r)+4*f(r+1))/9==-EPS*f(r)
 inf_norm4=F(1)
 for k in range(5):
  ratio=4*A**k*B**(4-k)
  assert 0<ratio<1
  inf_norm4+=F(3,2)*comb(4,k)*CA**k*CB**(4-k)*ratio/(1-ratio)
 assert inf_norm4==F(866729,432837)
 rows=[]
 for R in (2,4,8,16,32,64,128):
  norm4=sum(F(sphere(r))*f(r)**4 for r in range(R+1))
  residual4=F(sphere(R))*(4*f(R+1)/9)**4+F(sphere(R+1))*(f(R)/9)**4
  assert norm4>=1 and residual4>0
  norm=float(norm4)**.25
  residual=float(residual4)**.25
  D=4**(R+2)
  rounding_bound=4/(3*D)
  rows.append({'radius':R,'D':D,'norm_4':norm,'residual_norm_4':residual,'inverse_lower_bound_unrounded':norm/residual,'inverse_lower_bound_rounded':1/(residual/norm+rounding_bound)})
 result={'scope':'Exact recurrence and norm cross-check only. Quantum realization and capacity relevance are in the written argument.','p':4,'epsilon':str(EPS),'small_root':str(A),'large_root':str(B),'small_root_coefficient':str(CA),'large_root_coefficient':str(CB),'root_and_128_interior_equations_exact':True,'exact_infinite_fourth_moment':str(inf_norm4),'large_root_p_summability_ratio':str(4*B**4),'asymptotic_D_exponent':math.log(1/float(B),4)-.25,'rounded_mixture_l_p_error_bound':'4/(3D)','rows':rows}
 Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))
if __name__=='__main__':main()
