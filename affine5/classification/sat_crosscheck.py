# Second, independent run of the classification: kissat on each plane case, with lex-leader symmetry breaking under the
# stabiliser of the coloured plane. usage: python3 sat_crosscheck.py /path/to/kissat   (about 20 minutes)
import sys,subprocess,itertools,time
kissat=sys.argv[1]
add=lambda a,d,t:sum(((a//5**i%5+t*(d//5**i%5))%5)*5**i for i in range(3))
L=sorted({tuple(sorted(add(a,d,t) for t in range(5))) for a in range(125) for d in range(1,125)});assert len(L)==775
masks=[int(x) for x in open('plane_masks.txt')]
def group(m):
    G=[]
    for a,b,c,d,e,f in itertools.product(range(5),repeat=6):
        if (a*d-b*c)%5==0:continue
        if all((m>>((a*x+b*y+e)%5+5*((c*x+d*y+f)%5))&1)==(m>>(x+5*y)&1) for x in range(5) for y in range(5)):
            for u,v,w in itertools.product(range(5),range(5),range(1,5)):
                G.append([(a*(p%5)+b*(p//5%5)+e+u*(p//25))%5+5*((c*(p%5)+d*(p//5%5)+f+v*(p//25))%5)+25*(w*(p//25)%5) for p in range(125)])
    return G
order=[x+5*y+25*z for y in range(5) for x in range(5) for z in range(1,5)]
for i,m in enumerate(masks):
    G=group(m);nv=100;cl=[];t0=time.time()
    for l in L:
        free=[p-24 for p in l if p>=25];fx={m>>p&1 for p in l if p<25}
        if free:
            if 0 not in fx:cl.append([-x for x in free])
            if 1 not in fx:cl.append(free)
    for g in G:
        pr=[(p-24,g[p]-24) for p in order if g[p]!=p][:12];e=None
        for a,b in pr:
            pre=[] if e is None else [-e];cl.append(pre+[-a,b]);nv+=1;cl.append(pre+[a,b,nv]);cl.append(pre+[-a,-b,nv]);e=nv
    n=0;sizes=[]
    while True:
        open('tmp.cnf','w').write(f'p cnf {nv} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
        r=subprocess.run([kissat,'-q','--unsat','tmp.cnf'],capture_output=True,text=True)
        if r.returncode==20:break
        assert r.returncode==10
        v=[int(x) for l in r.stdout.split('\n') if l[:1]=='v' for x in l[1:].split()]
        c=[m>>p&1 for p in range(25)]+[int(v[p]>0) for p in range(100)]
        assert all(0<sum(c[p] for p in l)<5 for l in L)
        im={tuple(c[g[p]] for p in range(125)) for g in G};n+=len(im);sizes.append(sum(c))
        cl+=[[-(p-24) if d[p] else p-24 for p in range(25,125)] for d in im]
    print(f'case {i} mask {m}: {n} proper extensions, red sizes of representatives {sizes}, {time.time()-t0:.0f}s',flush=True)
