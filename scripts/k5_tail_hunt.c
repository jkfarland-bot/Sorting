// Hunt chance exceptions n = p + k(k^2+1)^2 (k>=0, p prime) in a residue class n = r mod M.
// For each n in [start, start + L*M) in the class: S(n) = prod_{q<QMAX, q !| M} (1-nu_q(n)/q)/(1-1/q) (times the fixed
// factor of the class), predicted P0 = exp(-S*T), T = sum_k 1/log(n - f(k)). Test exactly R(n)=0 when P0 > thresh.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=powmod(sp[i],d,n); if(x==1||x==n-1) continue; int ok=0;
    for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1; }
static u64 fk(u64 k){ return k*(k*k+1)*(k*k+1); }
int main(int argc,char**argv){
  u64 M=strtoull(argv[1],0,10), r=strtoull(argv[2],0,10), start=strtoull(argv[3],0,10);
  long L=atol(argv[4]); double thresh=atof(argv[5]); double Sfix=atof(argv[6]); int QMAX=atoi(argv[7]);
  u64 n0 = start + ((r + M - start%M)%M); // first n>=start in class
  // primes
  int *isc=calloc(QMAX+1,sizeof(int)); int np=0; int *pr=malloc(sizeof(int)*QMAX);
  for(int i=2;i<=QMAX;i++){ if(!isc[i]){ if(i>2 && M%i) pr[np++]=i; for(long j=(long)i*i;j<=QMAX;j+=i) isc[j]=1; } }
  float *logS=calloc(L,sizeof(float));
  for(int pi=0;pi<np;pi++){ int q=pr[pi]; int *cnt=calloc(q,sizeof(int));
    for(int k=0;k<q;k++){ u64 v=fk(k)%q; cnt[v]++; }
    float *lf=malloc(sizeof(float)*q); for(int a=0;a<q;a++) lf[a]=logf((1.0f-(float)cnt[a]/q)/(1.0f-1.0f/q));
    // n_i = n0 + i*M mod q
    int a0=n0%q, st=M%q; int a=a0;
    for(long i=0;i<L;i++){ logS[i]+=lf[a]; a+=st; if(a>=q) a-=q; }
    free(cnt); free(lf); }
  double expsum=0, exptested=0; long tested=0, found=0; double T=0; long blockT=-1;
  for(long i=0;i<L;i++){
    u64 n=n0+(u64)i*M;
    if(i/100000!=blockT){ blockT=i/100000; T=0; for(u64 k=0; fk(k)<n; k++){ T+=1.0/log((double)(n-fk(k))); } }
    double S=Sfix*exp((double)logS[i]); double P=exp(-S*T); expsum+=P;
    if(P<thresh) continue;
    tested++; exptested+=P;
    int rep=0; for(u64 k=0; fk(k)<n; k++){ if(isprime64(n-fk(k))){rep=1;break;} }
    if(!rep){ found++; printf("EXC %llu S=%.5f T=%.2f P=%.3e\n",(unsigned long long)n,S,T,P); }
  }
  printf("SUMMARY n0=%llu last=%llu L=%ld tested=%ld found=%ld expected_all=%.3f expected_tested=%.3f\n",
    (unsigned long long)n0,(unsigned long long)(n0+(u64)(L-1)*M),L,tested,found,expsum,exptested);
  return 0; }
