"""Writes stats.tex and table.tex for the paper from the saved outputs of check.rs and play.py. Nothing is typed in by hand."""
import re
a = open('check_output.txt').read(); f = open('check_full_output.txt').read(); p = open('play_output.txt').read()
assert 'VERIFIED' in a and 'VERIFIED' in f
g = lambda pat, s: re.search(pat, s).group(1)
sp = lambda n: re.sub(r'(?<=\d)(?=(\d{3})+$)', r'\\,', str(n))
trees = int(g(r'trees checked: (\d+)', a)); nodes = int(g(r'nodes: (\d+)', a)); mx = int(g(r'line of play: (\d+)', a))
d = dict(MAXMOVES=mx, NTREES=sp(trees), NNODES=sp(nodes), NSEQ=sp(g(r'replayed: (\d+)', a)), NSEQFULL=sp(g(r'replayed: (\d+)', f)), NCLASSES=g(r'classes of p1: (\d+)', a), NITEMS=g(r'items: (\d+)', a),
         NGAMES=sp(g(r'TOTAL (\d+) games, X won all', p)), GAMEMAX=g(r'longest win (\d+)', p))
open('stats.tex', 'w').write(''.join(r'\newcommand{\%s}{%s}' % (k, v) + '\n' for k, v in d.items()))
rows = re.findall(r'^p1=(\d+)  x2=(\d+)  exceptional p2 -> x3: (.*)$', a, re.M); assert len(rows) == int(d['NCLASSES'])
c = lambda s: r'\cell{%s}' % s
body = [' & '.join((c(x), c(y), r',\ \ '.join('$%s\\to%s$' % tuple(c(w) for w in e.split('->')) for e in z.split()))) + r'\\' for x, y, z in rows]
open('table.tex', 'w').write('\n'.join([r'\begin{tabular}{@{}ccl@{}}\toprule', r'$\hat p_1$ & $\hat x_2$ & exceptional replies and third moves $e\to\hat x_3$\\\midrule'] + body + [r'\bottomrule\end{tabular}']) + '\n')
print(open('stats.tex').read())
