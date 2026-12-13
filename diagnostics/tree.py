"""Exact integer fidelity thresholds for correlated and independent leaf labels."""
from bisect import bisect_left
from fractions import Fraction as F
from math import log2, sqrt
from statistics import NormalDist


def masses(n):
    """Unnormalized masses of the 2**b most likely strings, b=0,...,n.

    A particular weight-j string has probability 3**(n-j)/4**n. Move through
    Hamming layers once, including partial layers at ties.
    """
    mass = []
    position = 0
    accumulated = 0
    j, count, weight = 0, 1, 3**n
    for b in range(n + 1):
        wanted = 1 << b
        while position + count < wanted:
            accumulated += count * weight
            position += count
            j += 1
            count = count * (n - j + 1) // j
            weight //= 3
        mass.append(accumulated + (wanted - position) * weight)
    if mass[-1] != 4**n or any(a >= b for a, b in zip(mass, mass[1:])):
        raise AssertionError("incorrect binomial layer enumeration")
    return mass


def price(n, num=9, den=10, weights=(1,1)):
    left, right = weights
    if min(weights) <= 0:
        raise ValueError('positive lengths required')
    if not (n > 0 and 0 < num < den):
        raise ValueError("use positive n and a fidelity strictly between zero and one")
    m = masses(n)
    bound = (num * m[-1] + den - 1) // den
    j = bisect_left(m, bound)
    correlated = j * (left+right)
    joint = (num * m[-1]**2 + den - 1) // den
    # Search all possibly optimal splits. No finite-n concavity assumption.
    best = ((left+right) * n, n, n)
    b = n
    for a in range(j, n + 1):
        if left*a + right*j > best[0]:
            break
        while b > j and m[a] * m[b - 1] >= joint:
            b -= 1
        if m[a] * m[b] < joint:
            raise AssertionError("invalid lower frontier")
        best = min(best, (left*a + right*b, a, b))
    return {"n": n, "equal": correlated, "independent": best[0], "split": list(best[1:])}


def nested_cuts():
    """Exact 4 by 4 rational operators on a two-qubit subtree.
    rho can be purified at the root. The first state is diagonal. The
    second has a coherent Schmidt label. Only it fails commutation.
    """
    ix = range(4)
    def mul(A,B):
        return [[sum(A[i][k]*B[k][j] for k in ix) for j in ix] for i in ix]
    def trace(A):
        return sum(A[i][i] for i in ix)
    def transpose(A):
        return [list(z) for z in zip(*A)]
    out = []
    for vec in [[1,0,0,0],[F(3,5),0,0,F(4,5)]]:
        P = [[x*y for y in vec] for x in vec]
        rho = [[F(2,3)*P[i][j] + F(i==j==1,3) for j in ix] for i in ix]
        R = [[int(i==j and i<2) for j in ix] for i in ix]
        if mul(P,P)!=P or mul(R,R)!=R or trace(rho)!=1:
            raise AssertionError("invalid projectors")
        if rho[0][0]+rho[1][1] <= F(1,2):
            raise AssertionError("wrong leaf projector")
        Q = mul(R,P)
        V = mul(P,R)
        comm = sum((Q[i][j]-V[i][j])**2 for i in ix for j in ix)
        a = trace(mul(rho,Q))
        s = trace(mul(rho,mul(transpose(Q),Q)))
        rev = trace(mul(rho,mul(transpose(V),V)))
        if a!=s or (comm==0)!=(rev==s) or s!=F(2,3)*vec[0]**2:
            raise AssertionError("ordered windows")
        out.append({"commutator_squared":str(comm),"amplitude":str(a),
                    "ordered_squared_norm":str(s),"reverse_squared_norm":str(rev)})
    return out


def flat_mixed(limit=65536):
    """Exact 90 percent target for a biased leaf and an independent fair leaf.
    Increment the binomial quantile by zero or one at each new copy.
    No list of strings or rank-size multiplication is needed.
    """
    eta = NormalDist().inv_cdf(.9)
    entropy = 2-.75*log2(3)
    sigma = sqrt(3)*log2(3)/4
    # F = binomial cumulative numerator through j, G = numerator
    # at j, A = number strictly below j times one layer-j weight.
    j,F,G,A,weight,den = 0,1,1,0,1,1
    lower,upper = 1e9,-1e9
    rows = []
    for n in range(1,limit+1):
        den *= 4
        F = 4*F-G
        if 10*F<9*den:
            j += 1
            A = 2*A+G
            G = G*n//j
            F += G
        else:
            prev = G
            G = G*(3*n)//(n-j)
            A = 6*A+3*prev-G
            weight *= 3
        if not 10*(F-G)<9*den<=10*F:
            raise AssertionError("binomial quantile")
        target = 10*(A+G-F)+9*den
        unit = 10*weight
        b = max(0,target.bit_length()-unit.bit_length())
        if (unit<<b)<target:
            b += 1
        if n<=50 and 2*b!=price(n)["equal"]:
            raise AssertionError("quantile vs sorted layers")
        if n>=256:
            value = b-n*entropy-eta*sigma*sqrt(n)+.5*log2(n)
            lower,upper = min(lower,value),max(upper,value)
            if n in (256,1024,4096,16384,65536):
                rows.append([n,b+n,format(value,'.5f')])
    return {"from":256,"through":limit,"extrema":[format(x,'.5f') for x in (lower,upper)],
            "selected":rows}


def run():
    ns = [1, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
    rows = [price(n) for n in ns]
    # Brute-force label enumeration for all powers of two up to 12 bits.
    checks = 0
    for n in range(1, 13):
        v = sorted([3**(n - v.bit_count()) for v in range(1 << n)], reverse=True)
        a = [sum(v[:1 << b]) for b in range(n + 1)]
        if a != masses(n):
            raise AssertionError("independent sort disagrees with Hamming layers")
        for numerator in range(1, 10):
            for left,right in ((1,1),(1,2),(3,1)):
                result = price(n, numerator, 10,(left,right))
                direct = [(left*i+right*j,i,j) for i in range(n + 1) for j in range(n + 1)]
                true = min((z,i,j) for z,i,j in direct if 10*a[i]*a[j]>=numerator*16**n)
                equal = min(z for z,i,j in direct if 10*a[min(i,j)]>=numerator*4**n)
                if (result["independent"], *result["split"]) != true or result["equal"]!=equal:
                    raise AssertionError("two direct searches")
                checks += 1
    sigma = sqrt(3) * log2(3) / 4
    entropy = 2 - 0.75*log2(3)
    residuals = []
    for numerator in (1,5,9):
        eta = numerator / 10
        offsets = [2*sigma*NormalDist().inv_cdf(p) for p in (eta,sqrt(eta))]
        for n in (256,1024,4096):
            row = price(n,numerator)
            rem = [round(row[key] - 2*entropy*n - z*sqrt(n) + log2(n),5)
                   for key,z in zip(("equal","independent"),offsets)]
            residuals.append([numerator,n,row["equal"],row["independent"],*rem])
    return {"flat_mixed":flat_mixed(),"target": "9/10", "rows": rows, "brute_force_comparisons": checks,
            "gaussian_offsets_rounded": [round(2 * sigma * NormalDist().inv_cdf(p), 6)
                                          for p in (0.9, sqrt(0.9))],
            "log_corrected":[list(q) for q in residuals], "nested_cuts":nested_cuts(),
            "unequal": [price(4096,j,10,(1,2)) for j in (1,5,9)]}


if __name__ == "__main__":
    print(run())
