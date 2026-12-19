"""Exact check of the further-polished 177 directions in 32 real dimensions (Claude's continuation).
Same method as geometry.py: integer rows, exact integer arithmetic, standard library only."""
from pathlib import Path
from itertools import combinations
from math import isqrt, comb

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))

def verify():
    p = [list(map(int, s.split())) for s in Path(__file__).with_name('code177_continued.txt').read_text().splitlines()]
    if len(p) != 177 or any(len(v) != 32 or dot(v, v) == 0 for v in p):
        raise ValueError("invalid input")
    den = 10**13
    bound = 1195240785706
    norms = [dot(v, v) for v in p]
    worst = 0
    checked = 0
    for i, j in combinations(range(len(p)), 2):
        u = dot(p[i], p[j])
        checked += 1
        if u > 0:
            s = norms[i] * norms[j]
            if (u * den) ** 2 >= bound ** 2 * s:
                raise ArithmeticError("bound failed")
            worst = max(worst, isqrt((u * den) ** 2 // s))
    if checked != comb(177, 2) or worst != bound - 1:
        raise ArithmeticError("unexpected maximum")
    print("PASS.", checked, "pairs. Maximum normalized inner product in [0.1195240785705, 0.1195240785706).")

if __name__ == "__main__":
    verify()
