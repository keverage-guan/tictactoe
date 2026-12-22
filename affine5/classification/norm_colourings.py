# The 12 colourings x -> g(N(x)) of AG(3,5)=F_125 (N = norm to F_5, g balanced on F_5^*, 0 either colour): all proper.
# Writes the six with 0 blue to targets.txt (for match_norm).
import itertools,collections
q=5
f=next(f for f in itertools.product(range(5),repeat=3) if all((t**3+f[2]*t*t+f[1]*t+f[0])%5 for t in range(5)))
def mul(a,b):
    r=[0]*5
    for i in range(3):
        for j in range(3): r[i+j]+=a[i]*b[j]
    for k in (4,3):
        c=r[k];r[k]=0
        for j in range(3): r[k-3+j]-=c*f[j]
    return tuple(x%5 for x in r[:3])
def pw(a,n):
    r=(1,0,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n>>=1
    return r
v=lambda p:(p%5,p//5%5,p//25)
Nm=[0]+[pw(v(p),31)[0] for p in range(1,125)]
add=lambda a,d,t:sum(((a//5**i%5+t*(d//5**i%5))%5)*5**i for i in range(3))
lines={frozenset(add(a,d,t) for t in range(5)) for a in range(125) for d in range(1,125)}
assert len(lines)==775
planes=[[p for p in range(125) if (n[0]*(p%5)+n[1]*(p//5%5)+n[2]*(p//25)-e)%5==0] for n in itertools.product(range(5),repeat=3) if any(n) and next(c for c in n if c)==1 for e in range(5)]
with open('targets.txt','w') as out:
    for red in itertools.combinations(range(1,5),2):
        for z in (0,1):
            c=[int(Nm[p] in red) if p else z for p in range(125)]
            ok=all(0<sum(c[p] for p in l)<5 for l in lines)
            flip=[p for p in range(125) if all(0<sum(c[x]^(x==p) for x in l)<5 for l in lines if p in l)]
            print('red norms',red,'zero',z,'proper',ok,'red points',sum(c),'flippable points',flip,'plane counts',sorted(collections.Counter(sum(c[p] for p in P) for P in planes).items()))
            assert ok
            if not z: out.write(''.join(map(str,c))+'\n')
