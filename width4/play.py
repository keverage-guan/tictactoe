#!/usr/bin/env python3
"""play.py -- plays the certified strategy for X on full boards {0,1,2,3}^d and referees every game directly from the rules.
Usage: python3 play.py certificate.txt games_per_dimension [dmin dmax seed]
It tests the reductions of the paper (lifting, blow-ups), which the certificate checker takes for granted."""
import sys, random, itertools

# ---------- rules, written out from the definition of a line ----------
def is_line(cells):
    """cells: 4 distinct words. True iff some ordering L(0..3) has every coordinate constant, t, or 3-t."""
    for order in itertools.permutations(cells):
        if all(len({w[i] for w in order}) == 1 or all(order[t][i] == t for t in range(4)) or all(order[t][i] == 3 - t for t in range(4)) for i in range(len(order[0]))):
            return True
    return False
def completions(own, occ):
    """empty cells with which the owner of `own` completes a line; found from triples of own stones"""
    res = set(); own = list(own)
    for i, a in enumerate(own):
        for b in own[:i]:
            # complete the pair to a line by brute force over the two parameters
            for s, t in itertools.permutations(range(4), 2):
                kind = []
                for x, y in zip(a, b):
                    if x == y: kind.append((0, x))
                    elif x == s and y == t: kind.append((1, 0))
                    elif x == 3 - s and y == 3 - t: kind.append((2, 0))
                    else: kind = None; break
                if kind is None: continue
                L = [tuple(c if k == 0 else (u if k == 1 else 3 - u) for k, c in kind) for u in range(4)]
                n = [w for w in L if w in occ and occ[w] == occ[a]]
                e = [w for w in L if w not in occ]
                if len(n) == 3 and len(e) == 1: res.add(e[0])
    return res

def collinear(a, b):
    """True iff a = b or some winning line contains both"""
    return any(all(x == y or (x, y) in ((s, t), (3 - s, 3 - t)) for x, y in zip(a, b)) for s, t in itertools.permutations(range(4), 2))

# ---------- certificate ----------
class Cert:
    def __init__(self, path):
        self.f = open(path, 'rb'); self.index = {}; self.items = {}; key = None
        while True:
            pos = self.f.tell(); l = self.f.readline()
            if not l or l.startswith(b'END'): break
            if l.startswith(b'ITEM '):
                xo, _, ex = l[5:].decode().partition('|'); x, o = xo.split('/'); key = (tuple(x.split()), tuple(o.split())); self.items[key] = set(ex.split())
            else: self.index[key, l[2:l.index(b' : ')].decode()] = pos
        self.open = {k[1][0]: k[0][1] for k in self.items if len(k[0]) == 2}
        self.third = {k[1]: k[0][2] for k in self.items if len(k[0]) == 3}
    def tree(self, key, head):
        self.f.seek(self.index[key, head]); l = self.f.readline().decode(); return l[l.index(' : ') + 3:].split()

class Lost(Exception): pass
class Game:
    def __init__(self, d, cert, opp, rng):
        self.d, self.cert, self.opp, self.rng = d, cert, opp, rng; self.occ = {}; self.X = []; self.O = []; self.hint = []; self.hard = []
    def x(self, w):
        assert w not in self.occ, 'X plays an occupied cell'
        wins = completions(self.X, self.occ); self.occ[w] = 'X'; self.X.append(w)
        if w in wins:
            assert any(is_line((w,) + t) for t in itertools.combinations(self.X[:-1], 3)); raise StopIteration
    def o(self):
        """O moves. If X threatens, O blocks (or completes his own line if he can)."""
        mine = completions(self.O, self.occ)
        if mine: raise Lost('O completes a line')
        thr = completions(self.X, self.occ)
        if thr: w = self.rng.choice(sorted(thr))
        else: w = self.opp(self)
        assert w not in self.occ; self.occ[w] = 'O'; self.O.append(w); return w
    def finish(self):
        t = completions(self.X, self.occ); assert t; self.x(sorted(t)[0])
    def forced(self, seq, emb):
        for x in seq[0:-2:2]:
            self.x(emb(x)); self.o()
            if completions(self.X, self.occ): self.finish()
        raise AssertionError('forced win did not finish')
    def play(self):
        d, c = self.d, self.cert
        try:
            self.x((0,) * d); p = self.o()
            # fibres on which p is constant, sorted so that the word is a representative (allow exchanging 1 and 2)
            for swap in (False, True):
                g = (lambda a: {1: 2, 2: 1}.get(a, a)) if swap else (lambda a: a)
                syms = sorted({g(a) for a in p}); sizes = {s: sum(g(a) == s for a in p) for s in syms}
                opts = [n for n in itertools.product(range(1, 5), repeat=len(syms)) if sum(n) == 4 and all(n[i] <= sizes[s] for i, s in enumerate(syms))]
                opts = [n for n in opts if ''.join(str(s) * k for s, k in zip(syms, n)) in c.open]
                if opts: break
            n = self.rng.choice(opts); mu = [None] * d; k0 = 0
            for s, k in zip(syms, n):
                idx = [i for i in range(d) if g(p[i]) == s]; self.rng.shuffle(idx)
                fib = list(range(k0, k0 + k)); w2 = c.open[''.join(str(s) * k for s, k in zip(syms, n))]; b = next((f for f in fib if w2[f] == '0'), fib[0]); fib = [b] + [f for f in fib if f != b]
                for j, i in enumerate(idx): mu[i] = fib[j] if j < k else b
                k0 += k
            p1 = ''.join(str(s) * k for s, k in zip(syms, n)); pull = lambda w, mu: tuple(g(int(w[mu[i]])) for i in range(d))
            x2 = c.open[p1]; self.x(pull(x2, mu)); key = (('0000', x2), (p1,)); q = self.o()
            sets = lambda q, mu: [sorted({g(q[i]) for i in range(d) if mu[i] == k}) for k in range(4)]
            def answer(q, mu, key):
                """re-choose mu among twin fibres until the pattern of q has a tree, is exceptional, or is isolated"""
                words = key[0] + key[1]; cls = [min(l for l in range(4) if all(w[l] == w[k] for w in words)) for k in range(4)]
                for _ in range(5000):
                    V = sets(q, mu); head = ' '.join(''.join(map(str, v)) for v in V); w = head.replace(' ', '') if len(head) == 7 else None
                    if w in c.items[key]: return 'exception', mu, w
                    if (key, head) in c.index: return 'tree', mu, head
                    if not any(collinear(q, tuple(g(z[mu[i]]) for i in range(d))) for z in itertools.product(range(4), repeat=4)): return 'isolated', mu, 'pass'
                    mu = list(mu)
                    for C in set(cls):
                        F = [k for k in range(4) if cls[k] == C]; I = {}
                        for i in range(d):
                            if cls[mu[i]] == C: I.setdefault(q[i], []).append(i)
                        while True:
                            new = {}
                            for v, idx in I.items():
                                n = min(len(idx), 1 if self.rng.random() < .7 else self.rng.randint(1, len(F))); fs = self.rng.sample(F, min(n, len(F)))
                                self.rng.shuffle(idx)
                                for j, i in enumerate(idx): new[i] = fs[j % len(fs)]
                            if set(new.values()) == set(F): break
                        for i, k in new.items(): mu[i] = k
                raise AssertionError('no answer found')
            kind, mu, head = answer(q, mu, key)
            if kind == 'exception':
                x3 = c.third[p1, head]; self.x(pull(x3, mu)); key = (('0000', x2, x3), (p1, head)); q = self.o(); kind, mu, head = answer(q, mu, key)
            if kind == 'tree':
                V = sets(q, mu); col = {}
                for k in range(4):
                    for v in V[k]: col[k, v] = len(col)
                mq = [col[mu[i], g(q[i])] for i in range(d)]
            else: mq = mu
            emb = lambda s: tuple(g(int(s[mq[i]])) for i in range(d))
            back = lambda w: ''.join(str(g(w[mq.index(k)])) for k in range(max(mq) + 1))
            tok = c.tree(key, head); i = 0
            def skip(i):  # skip one X-node
                if tok[i] == 'W': return tok.index(';', i) + 1
                i += 2
                if tok[i] == 'D': return i + 1
                if tok[i] == 'F': return skip(i + 1)
                i = tok.index(';', i) + 1
                while tok[i] == 'E': i = skip(i + 2)
                return i + 1
            while True:
                if tok[i] == 'W': self.forced(tok[i + 1:tok.index(';', i)], emb)
                self.x(emb(tok[i + 1])); i += 2; kind = tok[i]
                if kind == 'P': j = tok.index(';', i); seq = tok[i + 1:j]; self.hint = [emb(s) for s in seq]; self.hard = []; e = j + 1
                while kind == 'P' and tok[e] == 'E': self.hard.append(emb(tok[e + 1])); e = skip(e + 2)
                z = self.o()
                if completions(self.X, self.occ): self.finish()
                if kind == 'F': i += 1; continue
                assert kind == 'P'; i = j + 1; go = None
                zw = back(z) if emb(back(z)) == z else None
                while tok[i] == 'E':
                    if tok[i + 1] == zw: go = i + 2; break
                    i = skip(i + 2)
                if go is None: self.forced(seq, emb)
                i = go
        except StopIteration: return len(self.X)

def rand_cell(G):
    while True:
        w = tuple(G.rng.randrange(4) for _ in range(G.d))
        if w not in G.occ: return w
def random_opp(G): return rand_cell(G)
def nasty_opp(G):
    """prefers: own three-in-line threats, cells of X's pending win, cells on lines with own stones and X stones, low-complexity cells"""
    r = G.rng.random(); c = []
    if r < .35:
        for a in G.O:
            for b in G.O:
                if a < b:
                    for s, t in itertools.permutations(range(4), 2):
                        if all(x == y or (x, y) in ((s, t), (3 - s, 3 - t)) for x, y in zip(a, b)):
                            L = [tuple(x if x == y else (u if x == s else 3 - u) for x, y in zip(a, b)) for u in range(4)]
                            f = [w for w in L if w not in G.occ]
                            if len(f) == 2: c += f
    if not c and r < .75: c = [w for w in G.hint if w not in G.occ]
    if not c and r < .9:
        blocks = [G.rng.randrange(4) for _ in range(G.d)]; v = [G.rng.randrange(4) for _ in range(4)]; w = tuple(v[b] for b in blocks)
        if G.rng.random() < .5: w = tuple(G.rng.choice([a, a, a, G.rng.randrange(4)]) for a in G.rng.choice(G.X + G.O))
        if w not in G.occ: c = [w]
    return G.rng.choice(c) if c else rand_cell(G)

def book_opp(G):
    """follows the replies that needed separate treatment in the certificate"""
    c = [w for w in G.hard if w not in G.occ]
    return G.rng.choice(c) if c and G.rng.random() < .95 else nasty_opp(G)

if __name__ == '__main__':
    cert = Cert(sys.argv[1]); N = int(sys.argv[2]); a = [int(v) for v in sys.argv[3:]] + [None] * 3
    lo, hi, seed = a[0] or 4, a[1] or 9, a[2] or 1; total = 0; worst = 0
    for d in range(lo, hi + 1):
        for name, opp in (('random', random_opp), ('threat-seeking', nasty_opp), ('book', book_opp)):
            rng = random.Random(f'{seed}-{d}-{name}'); m = [Game(d, cert, opp, rng).play() for _ in range(N)]; total += N; worst = max(worst, max(m))
            print(f'd={d} {name:15s} games {N}  X won all; X moves: average {sum(m)/N:.2f}, longest {max(m)}', flush=True)
    print(f'TOTAL {total} games, X won all, longest win {worst} X moves')
