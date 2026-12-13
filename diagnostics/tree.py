"""Exact integer fidelity thresholds for correlated and independent leaf labels."""
from bisect import bisect_left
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


def price(n, num=9, den=10):
    if not (n > 0 and 0 < num < den):
        raise ValueError("use positive n and a fidelity strictly between zero and one")
    m = masses(n)
    bound = (num * m[-1] + den - 1) // den
    j = bisect_left(m, bound)
    correlated = j * 2
    joint = (num * m[-1]**2 + den - 1) // den
    # Search all possibly optimal splits. No finite-n concavity assumption.
    best = (2 * n, n, n)
    b = n
    for a in range(j, n + 1):
        if a + j > best[0]:
            break
        while b > j and m[a] * m[b - 1] >= joint:
            b -= 1
        if m[a] * m[b] < joint:
            raise AssertionError("invalid lower frontier")
        best = min(best, (a + b, a, b))
    return {"n": n, "equal": correlated, "independent": best[0], "split": list(best[1:])}


def run():
    ns = [1, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
    rows = [price(n) for n in ns]
    # Brute-force label enumeration for all powers of two up to 12 bits.
    for n in range(1, 13):
        v = sorted([3**(n - v.bit_count()) for v in range(1 << n)], reverse=True)
        a = [sum(v[:1 << b]) for b in range(n + 1)]
        if a != masses(n):
            raise AssertionError("independent sort disagrees with Hamming layers")
        for numerator in range(1, 10):
            result = price(n, numerator, 10)
            true = min((i + j, i, j) for i in range(n + 1) for j in range(n + 1)
                       if 10 * a[i] * a[j] >= numerator * 16**n)
            if (result["independent"], *result["split"]) != true:
                raise AssertionError("independent direct search")
    sigma = sqrt(3) * log2(3) / 4
    return {"target": "9/10", "rows": rows, "brute_force_comparisons": 108,
            "gaussian_offsets_rounded": [round(2 * sigma * NormalDist().inv_cdf(p), 6)
                                          for p in (0.9, sqrt(0.9))]}


if __name__ == "__main__":
    print(run())
