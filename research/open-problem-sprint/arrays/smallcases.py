"""Cross-check every output layout up to reflection for 55 small problems."""
from itertools import combinations
from subprocess import check_output


def direct(n, span):
    def good(layout):
        distances = [y-x for x,y in combinations(layout, 2)]
        if any(distances.count(d) < 2 for d in range(1, span)):
            return False
        for fail in layout[1:-1]:
            surviving = {y-x for x,y in combinations(layout, 2) if fail not in (x,y)}
            if len(surviving) != span:
                return False
        return True

    solutions = set()
    for interior in combinations(range(1, span), n-2):
        layout = (0,) + interior + (span,)
        reflected = tuple(span-x for x in reversed(layout))
        if layout <= reflected and good(layout):
            solutions.add(layout)
    return solutions


count = 0
for n in range(5, 12):
    last = min(19, n*(n-1)//4 + 1)
    lines = check_output(['./arrays', str(n), str(n-1), str(last)], text=True).splitlines()
    for span in range(n-1, last+1):
        computed = [tuple(map(int, t.split('witness')[1].split()))
                    for t in lines if f'L={span} witness' in t]
        real = direct(n, span)
        if real != set(computed) or len(real) != len(computed):
            raise ValueError((n, span, len(real), len(computed)))
        count += 1
print(count, 'small problems pass full set comparison.')
