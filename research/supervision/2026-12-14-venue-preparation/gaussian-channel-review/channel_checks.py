#!/usr/bin/env python3
"""Finite diagnostics for the channel derivation, not an asymptotic proof."""
import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.special import ndtr


def matmul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def transpose(a):
    return [list(x) for x in zip(*a)]


def interval_mass(bounds, shift):
    a, b = bounds[:-1]-shift, bounds[1:]-shift
    return np.where(a >= 0, ndtr(-a)-ndtr(-b), ndtr(b)-ndtr(a))


def main():
    # Exact stress case: state commutation alone does NOT make a sequential
    # projection product normal.  The manuscript's extra mixed-moment step
    # is necessary; this example is not an instance of its asymptotic limit.
    px = [[F(1,2),F(1,2)],[F(1,2),F(1,2)]]
    pz = [[F(1),F(0)],[F(0),F(0)]]
    p = matmul(px,pz)
    pp = matmul(p,transpose(p)); e=matmul(transpose(p),p)
    delta=[[pp[i][j]-e[i][j] for j in range(2)] for i in range(2)]
    square=matmul(delta,delta)
    weighted_squared=F(1,2)*(square[0][0]+square[1][1])
    assert weighted_squared == F(1,8)

    # These are grid diagnostics, not a certified supremum over all means.
    # The proof of uniformity uses compactness in L2, documented in audit.md.
    means=np.linspace(-1.25,1.25,81)
    rows=[]
    for radius, mesh in [(2,1.0),(3,0.5),(4,0.25),(5,0.125)]:
        bounds=np.r_[-np.inf,np.arange(-radius,radius+mesh/2,mesh),np.inf]
        base=interval_mass(bounds,0)
        assert np.all(base>0) and abs(base.sum()-1)<1e-14
        errors=[]
        for theta in means:
            mass=interval_mass(bounds,theta)
            averages=mass/base
            assert abs(np.sum(base*averages)-1)<1e-14
            # Orthogonal projection identity for conditional expectations:
            # ||l_theta-E(l_theta|partition)||_2^2 = e^(theta^2)-sum(mu_D^2/gamma_D).
            err=np.exp(theta*theta)-np.sum(mass*mass/base)
            assert err >= -1e-10
            errors.append(np.sqrt(max(0,float(err))))
        rows.append({'box_radius':radius,'mesh':mesh,'cells':len(base),
                     'largest_L2_error_on_81_point_mean_grid':max(errors)})
    assert all(rows[i+1]['largest_L2_error_on_81_point_mean_grid'] < rows[i]['largest_L2_error_on_81_point_mean_grid'] for i in range(len(rows)-1))
    result={'source_commit':'ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3',
            'evidence_category':'Exact finite algebra and floating-point Gaussian partition diagnostics; no manuscript code imported',
            'sequential_projection_stress_case':{
                'reference_state':'I_2/2, commuting exactly with both projections',
                'weighted_squared_difference_PPstar_minus_PstarP':str(weighted_squared),
                'interpretation':'Reference-state commutation alone is insufficient. The manuscript also uses mixed joint-function convergence to make this difference vanish in its actual asymptotic setting.'},
            'gaussian_partition_checks':rows,
            'mean_grid':{'minimum':-1.25,'maximum':1.25,'points':81},
            'checks_passed':True,
            'limitations':['The grid is not a certified continuum supremum.','These checks do not prove Theorem 78; audit.md gives the independent channel and limit derivation.']}
    out=Path(__file__).resolve().parent/'channel-checks.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
