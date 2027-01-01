#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
typedef long long ll;
static ll gcdll(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a;}
/* extended gcd: returns g, x with a*x = g mod m */
static ll egcd(ll a, ll b, ll *x, ll *y){ if(b==0){*x=1;*y=0;return a;} ll x1,y1; ll g=egcd(b,a%b,&x1,&y1); *x=y1; *y=x1-(a/b)*y1; return g;}
static ll modn(i128 a, ll m){ i128 r=a%m; if(r<0) r+=m; return (ll)r;}
static int issq(i128 n, i128 *r){ if(n<0) return 0; long double s=sqrtl((long double)n); i128 x=(i128)s; while(x*x>n) x--; while((x+1)*(x+1)<=n) x++; *r=x; return x*x==n;}
int main(int argc, char**argv){
  ll T=atoll(argv[1]), WM=atoll(argv[2]), LM=atoll(argv[3]);
  ll cnt=0;
  for(ll t=-T;t<=T;t++){
    for(ll W=-WM; W<=WM; W+=2){ /* W even */
      if(W==0) continue;
      ll W2=W*W;
      /* L*(2t^2+4Wt) == -8 - W t^2  (mod W^2) */
      ll A = modn((i128)2*t*t + (i128)4*W*t, W2);
      ll Bv = modn(-(i128)8 - (i128)W*t*t, W2);
      ll x,y; ll g = egcd(A, W2, &x, &y); if(g<0){g=-g;x=-x;}
      if(Bv % g) continue;
      ll M = W2/g;
      ll L0 = modn((i128)modn(x,M) * (Bv/g), M);
      /* L in [-LM, LM], L == L0 mod M */
      ll start = -LM + modn((i128)L0 - (-LM), M);
      for(ll L=start; L<=LM; L+=M){
        ll k2 = W + 2*L; /* =2k */
        if(k2<0 || (k2&1)) continue;
        i128 num = (i128)W*t*t + (i128)4*L*W*t + (i128)2*L*t*t + 8;
        if(num % W2) continue;
        i128 V = num / W2;
        if(((i128)W+V) % 2 != 0) continue;
        i128 A1 = ((i128)W+V)/2;
        i128 D2 = A1*A1 - (i128)t*((i128)t+2*L);
        i128 Dr; if(!issq(D2,&Dr)) continue;
        i128 bound = -(V + W + 4*(i128)L); /* need bound >= 2|D| */
        if(bound < 2*Dr) continue;
        i128 P = ((i128)W - V)/2;
        if((P + Dr) % 2 != 0) continue;
        ll k = k2/2;
        ll b = (ll)((P+Dr)/2), e=(ll)((P-Dr)/2);
        printf("%lld %lld %lld %lld %lld %lld %lld\n", t, W, L, k, e-k, b-k, (ll)V);
        cnt++;
      }
    }
  }
  fprintf(stderr,"done %lld\n",cnt);
  return 0;
}
