import mpmath as mp
import json
from fpylll import IntegerMatrix, LLL
mp.mp.dps = 1200
angs = [mp.atan2(y,x)/(2*mp.pi) for x,y in [(3,4),(5,12)]]
def bases(theta, limit):
    pp, qq, p, q=1,0,0,1
    x=1/theta
    while True:
        a=int(x)
        if a*q+qq>limit:
            return (q,p),(qq,pp)
        pp,qq,p,q=p,q,a*p+pp,a*q+qq
        x=1/(x-a)
s=34
ab=[bases(angs[i%2],10**(150+6*i)) for i in range(s)]
v=[x[0] for pair in ab for x in pair]
m=len(v)
D=10**14
mat=IntegerMatrix.from_matrix([[int(i==j) for j in range(m)]+[D*v[i]] for i in range(m)])
LLL.reduction(mat)
a=list(mat[m-1])
print('max coefficient',max(map(abs,a[:-1])),'last column',a[-1])
if a[-1]==-D:a=[-x for x in a]
assert sum(x*y for x,y in zip(a,v))==1
json.dump({'bases':ab,'coeffs':a[:-1]},open('unit.json','w'))
