# Critical lines in proper 2-colourings of AG(3,5) (Lemma 4.1 of ../paper.tex).
# A line through p is critical for p if its other four points all have the colour opposite to p.
# Checks that every point except one (the centre) has exactly three critical lines, and that the centre has none:
#   - on the twelve norm colourings x -> g(N(x)), built here from scratch;
#   - on every colouring in solutions.txt (written by run_all.sh), if that file exists; this part uses no norms.
# usage: python3 check_ag35_win.py
import itertools, os
add = lambda a, d, t: sum(((a // 5**i % 5 + t * (d // 5**i % 5)) % 5) * 5**i for i in range(3))
dirs = [d for d in range(1, 125) if next(d // 5**i % 5 for i in range(3) if d // 5**i % 5) == 1]
assert len(dirs) == 31
through = [[[add(p, d, t) for t in range(1, 5)] for d in dirs] for p in range(125)]
lines = {frozenset(add(a, d, t) for t in range(5)) for a in range(125) for d in dirs}
assert len(lines) == 775

def proper(c):
    return all(0 < sum(c[p] for p in l) < 5 for l in lines)

def critical(c):
    return [sum(all(c[q] != c[p] for q in l) for l in through[p]) for p in range(125)]

def check(c, centre=None):
    assert proper(c)
    k = critical(c)
    bad = [p for p in range(125) if k[p] != 3]
    assert len(bad) == 1 and k[bad[0]] == 0, (bad, [k[p] for p in bad])
    if centre is not None:
        assert bad == [centre]
    return sum(c)

# F_125 = F_5[x]/(f) for the first monic irreducible cubic f, and the norm N(x) = x^31
f = next(f for f in itertools.product(range(5), repeat=3) if all((t**3 + f[2]*t*t + f[1]*t + f[0]) % 5 for t in range(5)))
def mul(a, b):
    r = [0] * 5
    for i in range(3):
        for j in range(3):
            r[i + j] += a[i] * b[j]
    for k in (4, 3):
        c = r[k]; r[k] = 0
        for j in range(3):
            r[k - 3 + j] -= c * f[j]
    return tuple(x % 5 for x in r[:3])
def pw(a, n):
    r = (1, 0, 0)
    while n:
        if n & 1: r = mul(r, a)
        a = mul(a, a); n >>= 1
    return r
N = [0] + [pw((p % 5, p // 5 % 5, p // 25), 31)[0] for p in range(1, 125)]

n = 0
for red in itertools.combinations(range(1, 5), 2):
    for z in (0, 1):
        c = [int(N[p] in red) if p else z for p in range(125)]
        size = check(c, centre=0)
        print('norm colouring, red norms', red, 'centre', 'red' if z else 'blue', '| red points', size, '| OK')
        n += 1
print(n, 'norm colourings: every point but the centre has exactly 3 critical lines, the centre has 0')

if os.path.exists('solutions.txt'):
    sols = [s.strip() for s in open('solutions.txt') if s.strip()]
    for s in sols:
        check([int(ch) for ch in s])
    print(len(sols), 'colourings in solutions.txt: every point but one has exactly 3 critical lines, that one has 0')
else:
    print('solutions.txt not found (run run_all.sh first); skipped')
