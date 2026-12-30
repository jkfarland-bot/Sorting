# Find covering of Z/72: 37 -> 0 mod 36, 109 -> r2 mod 36, other primes (distinct orders) avoid both classes.
P={3:2,7:3,5:4,17:8,73:9,13:12,19:18,241:24,433:72}
L=72
others=sorted(P,key=lambda q:-P[q])  # big moduli last? try small first
others=sorted(P,key=lambda q:P[q])
def search(r2):
    bad=set(range(0,L,36))|set(range(r2,L,36))
    target=[k for k in range(L) if k not in bad]
    opts={}
    for q in others:
        o=P[q]; opts[q]=[r for r in range(o) if not any(k in bad for k in range(r,L,o))]
    best=None
    def rec(i,cov,ch):
        if all(cov[k] for k in target): return ch
        if i==len(others): return None
        # prune: remaining capacity
        rem=sum(L//P[q] for q in others[i:])
        if rem < sum(1 for k in target if not cov[k]): return None
        q=others[i]
        for r in opts[q]+[None]:
            if r is None: res=rec(i+1,cov,ch)
            else:
                cv=cov[:]
                for k in range(r,L,P[q]): cv[k]=True
                res=rec(i+1,cv,ch+[(q,r)])
            if res: return res
        return None
    return rec(0,[False]*L,[])
for r2 in range(1,36):
    res=search(r2)
    if res: print(r2,res); break
else: print("none")
