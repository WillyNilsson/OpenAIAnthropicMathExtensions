"""Classify active characteristic roots by the obstruction in Sections 4-8.

Python 3.10+ and SymPy. No computation of an unspecified last exception,
positivity set or theory degree is attempted.
"""
from pathlib import Path
import json
import sympy as sp

X,Y = sp.symbols("X Y")


def minimal_polynomial(coefficients, initial):
    """u[n+d] = sum(coefficients[i] * u[n+d-1-i] for i in range(d))."""
    c = tuple(coefficients)
    d = len(c)
    data = list(initial)
    if not d or len(data)!=d:
        raise ValueError("Both inputs must have equal, positive length")
    if not all(type(v) is int for v in [*c,*data]):
        raise TypeError("Integer coefficients and initial values required")
    # Reduce the generating function, keeping any polynomial transient.
    den = sp.Poly(1-sum(a*X**(i+1) for i,a in enumerate(c)),X,domain=sp.QQ)
    num = sp.Poly(sum((data[j]-sum(c[i]*data[j-1-i] for i in range(j)))*X**j
                      for j in range(d)),X,domain=sp.QQ)
    if num.is_zero:
        return sp.Poly(1,X,domain=sp.ZZ)
    divisor = num.gcd(den)
    num,den = num.exquo(divisor),den.exquo(divisor)
    r = max(den.degree(),num.degree()+1)
    return sp.Poly(sum(den.nth(i)*X**(r-i)/den.nth(0)
                       for i in range(den.degree()+1)),X,domain=sp.ZZ)


def root_type(f):
    """f must be a monic irreducible polynomial over the rationals."""
    d = f.degree()
    if f.eval(0)==0:
        return dict(kind="transient")
    if f.is_cyclotomic:
        return dict(kind="torsion")
    poly = f.as_expr()
    # Do NOT take a square-free part of the resultant. Multiplicities
    # count ordered pairs of conjugates, including the diagonal.
    ratios = sp.Poly(sp.resultant(poly,poly.subs(X,X*Y),X),Y)
    c = sum(g.degree()*m for g,m in ratios.factor_list()[1] if g.is_cyclotomic)
    if c<d or (d*d)%c:
        raise ArithmeticError("Invalid conjugate count")
    classes = d*d//c
    if classes==1:
        kind="integer_power"
    elif classes==2 and abs(f.eval(0))==1:
        kind="quadratic_unit_power"
    else:
        kind="bounded_displacement"
    return dict(kind=kind,conjugate_count=d,torsion_pairs=c,
                power_degree=classes,absolute_norm=int(abs(f.eval(0))))


def classify(coefficients, initial):
    p=minimal_polynomial(coefficients,initial)
    rows=[]
    for f,m in p.factor_list()[1]:
        f=sp.Poly(f.as_expr(),X,domain=sp.ZZ)
        rows.append(dict(factor=[int(a) for a in f.all_coeffs()],
                         multiplicity=m,**root_type(f)))
    return dict(minimal=[int(a) for a in p.all_coeffs()],roots=rows)


def examples():
    # The impulse below activates the entire polynomial.
    examples = [
        ("integer",X-3,"integer_power"),
        ("integer_after_power",X**3-5,"integer_power"),
        ("twisted_integer",X**2+4,"integer_power"),
        ("unit",X**2-3*X+1,"quadratic_unit_power"),
        ("negative_norm",X**2-X-1,"quadratic_unit_power"),
        ("unit_after_power",X**4-4*X**2+1,"quadratic_unit_power"),
        ("independent_gaussian",X**2-6*X+25,"bounded_displacement"),
        ("two_real_nonunit",X**2-5*X+2,"bounded_displacement"),
        ("cubic_unit",X**3-X-1,"bounded_displacement"),
        ("cyclotomic",X**4+X**3+X**2+X+1,"torsion"),
        ("zero",X,"transient")]
    report = {}
    for tag,poly,expected in examples:
        f=sp.Poly(poly,X)
        coeff=[-int(z) for z in f.all_coeffs()[1:]]
        # Impulse at time d-1 ensures full order d.
        initial=[0]*(len(coeff)-1)+[1]
        ans=classify(coeff,initial)
        if len(ans["roots"])!=1 or ans["roots"][0]["kind"]!=expected:
            raise ArithmeticError((tag,ans))
        report[tag]=ans
    report["inactive_root"]=classify([5,-6],[1,2])
    if report["inactive_root"]["minimal"]!=[1,-2]:
        raise ArithmeticError("Inactive root retained")
    report["zero_sequence"]=classify([3,-2],[0,0])
    if report["zero_sequence"]["roots"]:
        raise ArithmeticError("Zero sequence failed")
    report["weighted_integer"]=classify([4,-4],[0,2])
    if report["weighted_integer"]["roots"][0]["multiplicity"]!=2:
        raise ArithmeticError("Lost multiplicity")
    data=Path("recurrences.json")
    if data.is_file():
        for row in json.loads(data.read_text()):
            coeff=[-c for c in row["ascending_annihilator"][-2::-1]]
            ans=classify(coeff,row["initial_values"])
            kinds={u["kind"] for u in ans["roots"]}
            if kinds!={"integer_power","bounded_displacement","torsion"}:
                raise ArithmeticError(("interleaving",row["r"],kinds))
            report["four_terms_r"+str(row["r"])]=ans
    return report


if __name__=="__main__":
    print(json.dumps(examples(),indent=2))
