import sys
from math import gcd
M=11184810
P=[3,5,7,13,17,241]
print("M factors check", 2*3*5*7*13*17*241==M)
# order of 2 mod each prime
def ordm(p):
    k,x=1,2%p
    while x!=1: x=x*2%p; k+=1
    return k
print({p:ordm(p) for p in P})
L=24
for a in (992077,3292241):
    ok=all(any((a-pow(2,k,p))%p==0 for p in P) for k in range(L))
    print(a, "covered for k mod 24:", ok, "odd:", a%2)
# sieve
N=10**7
import array
s=bytearray([1])*(N+1); s[0]=s[1]=0
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(range(i*i,N+1,i)))
def rep(n):
    k=1
    while (1<<k)<n:
        if s[n-(1<<k)]: return True
        k+=1
    return False
bad=[n for n in range(3,N+1,2) if not rep(n)]
print("odd n<=1e7 not p+2^k (k>=1):",len(bad),"first:",bad[:12])
cov=lambda n: all(any((n-pow(2,k,p))%p==0 for p in P) for k in range(L))
c=[n for n in bad if cov(n)]
print("of those, in an Erdos-type class mod M (fixed primes 3,5,7,13,17,241):",len(c), c[:5])
# J.S. shift: odd composite m with no split m=p+r, r+3=2^k -> m+3 not p+2^k
