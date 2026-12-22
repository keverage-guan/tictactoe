"""Re-encode certificate.txt (see ../README.md) for the Lean checker. Nothing here is trusted.

usage: python encode.py certificate.txt OUTDIR [worker nworkers]

One output file per ITEM. A certificate is a stream of 16-bit units:
  item  := ntrees passnode (V node)*          V = bit mask, bit 4k+v set iff v in V_k
  node  := 0 len seq                          forced win x1 o1 ... xt a b
         | 1 y 0 e node                       X plays y, O must answer e
         | 1 y 1 len seq ngroups (nz z* node)*   X plays y; replies z answered by the same node
Cells: letter j of the word is stored in bits 2j, 2j+1.
The stream is LZ-compressed and written in base64 (see TicTacToe/Decode.lean).
"""
import sys, os

def cell(w):
    r = 0
    for j, ch in enumerate(w): r |= (ord(ch) - 48) << (2 * j)
    return r

def pts(a, b):
    d = a ^ b; m = (d | d >> 1) & 0x5555
    h = (a ^ a >> 1) & m
    if m and d in (m, 2 * m, 3 * m) and h in (0, m): return a ^ m, a ^ 2 * m, a ^ 3 * m

def wins(S, T):
    r = set()
    for i, a in enumerate(S):
        for b in S[:i]:
            p = pts(a, b)
            if p:
                e = [c for c in p if c not in S]
                if len(e) == 1 and e[0] not in T: r.add(e[0])
    return sorted(r)

def seq(t, i, memo):
    j = t.index(';', i)
    k = ' '.join(t[i:j])
    s = memo.get(k)
    if s is None: s = memo[k] = tuple([j - i] + [cell(w) for w in t[i:j]])
    return s, j + 1

def node(t, i, X, O, memo):
    if t[i] == 'W':
        s, i = seq(t, i + 1, memo); return (0,) + s, i
    assert t[i] == 'M'
    y = cell(t[i + 1]); X = X + [y]; k = t[i + 2]; i += 3
    if k == 'D':
        w = wins(X, O); return (0, 3, y, w[0], w[1]), i
    if k == 'F':
        w = wins(X, O); assert len(w) == 1
        n, i = node(t, i, X, O + w, memo); return (1, y, 0, w[0]) + n, i
    s, i = seq(t, i, memo); groups = {}
    while t[i] == 'E':
        z = cell(t[i + 1]); n, i = node(t, i + 2, X, O + [z], memo)
        groups.setdefault(n, []).append(z)
    assert t[i] == '.'
    out = [1, y, 1]; out.extend(s); out.append(len(groups))
    for n, zs in sorted(groups.items(), key=lambda g: g[1]):
        out.append(len(zs)); out.extend(sorted(zs)); out.extend(n)
    return tuple(out), i + 1

def item(lines):
    head = lines[0][5:].split('|')[0].split('/')
    X, O = head[0].split(), head[1].split()
    trees = []; pas = None
    for l in lines[1:]:
        h, body = l[2:].split(' : ')
        sets = ['0'] * 4 if h == 'pass' else h.split()
        lift = lambda w: cell(''.join(w[k] * len(sets[k]) for k in range(4)))
        o = [lift(w) for w in O] + ([] if h == 'pass' else [cell(''.join(sets))])
        n, _ = node(body.split(), 0, [lift(w) for w in X], o, {})
        if h == 'pass': pas = n
        else:
            V = sum(1 << (4 * k + int(c)) for k in range(4) for c in sets[k])
            trees.append((V,) + n)
    out = [len(trees)] + list(pas)
    for t in trees: out.extend(t)
    return '_'.join(X[1:] + ['v'] + O), out

def lz(u):
    """ops: varint 2n   + n literal units ; varint 2n+1, varint distance : copy n units"""
    out = bytearray()
    def var(n):
        while n >= 128: out.append(n & 127 | 128); n >>= 7
        out.append(n)
    tab = {}; i = lit = 0; N = len(u)
    def flush(i):
        if i > lit:
            var(2 * (i - lit))
            for x in u[lit:i]: var(x)
    while i < N:
        k = tuple(u[i:i + 4]); c = tab.get(k)
        best = 0
        if c:
            for p in c:
                n = 4
                while i + n < N and n < 60000 and u[p + n] == u[i + n]: n += 1
                if n > best: best, bp = n, p
        if best >= 4:
            flush(i); var(2 * best + 1); var(i - bp)
            for j in range(i, min(i + best, i + 40)):
                q = tab.setdefault(tuple(u[j:j + 4]), []); q.append(j)
                if len(q) > 6: del q[0]
            i += best; lit = i
        else:
            q = tab.setdefault(k, []); q.append(i)
            if len(q) > 6: del q[0]
            i += 1
    flush(N)
    return bytes(out)

def main():
    import base64
    src, dst = sys.argv[1:3]; w, nw = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 3 else (0, 1)
    offs = []; pos = 0
    with open(src, 'rb') as f:
        for l in f:
            if l.startswith((b'ITEM', b'END')): offs.append(pos)
            pos += len(l)
        order = sorted(range(len(offs) - 1), key=lambda i: offs[i] - offs[i + 1])
        for i in order[w::nw]:
            f.seek(offs[i]); lines = f.read(offs[i + 1] - offs[i]).decode().splitlines()
            name, u = item(lines); del lines
            b = lz(u)
            open(os.path.join(dst, name + '.txt'), 'wb').write(base64.b64encode(b))
            print(name, 'units', len(u), 'bytes', len(b), flush=True)
main()
