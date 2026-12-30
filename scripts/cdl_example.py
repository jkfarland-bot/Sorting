from math import prod
cls={3:(1,2),7:(1,3),5:(2,4),17:(1,8),73:(1,9),13:(8,12),19:(6,18),37:(0,36),109:(12,36)}
for q,(r,o) in cls.items(): assert pow(2,o,q)==1 and all(pow(2,e,q)!=1 for e in range(1,o))
assert all(any(k%o==r for (r,o) in cls.values()) for k in range(72))
# others avoid classes of 37 and 109
for q,(r,o) in cls.items():
    if q in (37,109): continue
    assert not any(k%o==r for k in range(72) if k%36 in (0,12)), q
Mo=prod(cls); M=2*Mo
# CRT for a: a odd, a = 2^r mod q
a=0; m=1
for q,(r,o) in list(cls.items())+[(2,(None,None))]:
    t = 1 if q==2 else pow(2,r,q)
    while a%q!=t%q: a+=m
    m*=q
print("M =",M,"a =",a, a%2)
# 2^k mod M periodic with period 72 for k>=1
assert pow(2,73,M)==2
bad=[(j,q) for j in range(0,74) for q in cls if (q+2**j)%M==a]
print("q+2^j hits:",bad)
def isprime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for b in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(b,d,n)
        if x in(1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
import random
for t in range(200):
    n=a+M*random.randrange(0,10**6) if t else a
    k=0
    while (1<<k)<n:
        assert not isprime(n-(1<<k)), (n,k)
        k+=1
print("brute check ok on 200 members")
# also: alternative a choices if hits nonempty
