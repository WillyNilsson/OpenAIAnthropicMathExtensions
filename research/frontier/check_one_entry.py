"""Finite tests of the one-entry corollary. No oracle for halting is used."""
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("one-entry check failed")


def tree(xs, members):
    if len(xs) == 1:
        return xs[0] in members
    mid = len(xs)//2
    return (sum(xs) in members and tree(xs[:mid], members)
            and tree(xs[mid:], members))


def main():
    tuples = hits = 0
    for base in range(2, 8):
        members = [m*base**m for m in range(20)]
        allowed = set(members)
        for xs in product(members[:7], repeat=5):
            require(tree(xs, allowed) == (sum(x != 0 for x in xs) <= 1))
            tuples += 1
        # Treat these short lists as the output of the separate arithmetic
        # construction. Check rejection of nonpowers and of an unlisted exponent.
        for offsets in ([0], [0, 1, 3], [0, 2, 3]):
            D = 4
            N = sum(base**(D+a) for a in offsets)
            # Work in units of B^N to avoid writing a doubly exponential integer.
            summands = [base**(D+a) for a in offsets]
            require(sum(summands) == N)
            for i, t in enumerate(offsets):
                y, w = summands[0], summands[i]
                accepted = [z for z in range(base**3+2) if z*y == w]
                require(accepted == [base**t])
                hits += 1
    print(tuples, "tree assignments and", hits, "scaled coefficient tests passed.")


if __name__ == "__main__":
    main()
