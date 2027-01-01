#include <immintrin.h>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include "targets.h"
using V=__m256i;
alignas(64) V masks[66][134];
inline void fa(V a,V b,V c,V &l,V &h){
 V x=a^b; h=(a&b)|(x&c); l=x^c;
}
inline V check(const int* idx,int b){
 V lo={},md={},hi={},over={};
 #pragma GCC unroll 10
 for(int j=0;j<30;j+=3){
  V a=masks[j][idx[j]+3*b*(j+1)%67];
  V d=masks[j+1][idx[j+1]+3*b*(j+2)%67];
  V e=masks[j+2][idx[j+2]+3*b*(j+3)%67];
  V l,h,t,w;
  fa(a,d,e,l,h);
  t=l&lo;lo^=l;
  fa(md,h,t,md,w);
  over|=hi&w;hi^=w;
 }
 return ~(over|(hi&md&lo));
}
int main(int argc,char**argv){
 int begin=atoi(argv[1]),end=atoi(argv[2]);
 bool miss[66][67];
 for(int j=0;j<66;j++){
  unsigned __int128 x=0;for(const char*p=targets[j];*p;p++)x=x*16+(*p<='9'?*p-'0':*p-'a'+10);
  for(int i=0;i<67;i++)miss[j][i]=!(x>>i&1);
  for(int i=0;i<134;i++){
   unsigned long long v[4]={};
   for(int k=0;k<201;k++)if(miss[j][(i+k%67+(k/67)*(j+1))%67])v[k/64]|=1ULL<<(k%64);
   masks[j][i]=_mm256_loadu_si256((V*)v);
  }
 }
 auto start=std::chrono::steady_clock::now();
 long long seen=0;int best=0;
 for(int x=begin;x<end;x++){
  int c[7],idx[66];int u=x;
  for(int k=2;k<=6;k++){c[k]=u%67;u/=67;}
  for(int j=0;j<66;j++){
   int v=c[6];for(int k=5;k>=2;k--)v=(v*(j+1)+c[k])%67;
   idx[j]=v*(j+1)*(j+1)%67;
  }
  for(int b=0;b<23;b++){
   V ok=check(idx,b)&_mm256_set_epi64x(511,-1,-1,-1);
   if(_mm256_testz_si256(ok,ok))continue;
   unsigned long long bits[4];_mm256_storeu_si256((V*)bits,ok);
   for(int w=0;w<4;w++)while(bits[w]){
    int k=64*w+__builtin_ctzll(bits[w]);bits[w]&=bits[w]-1;
    c[0]=k%67;c[1]=3*b+k/67;if(c[1]>=67)continue;
    seen++;
    int bad=0;
    for(int j=0;j<66 && bad<=6;j++)bad+=miss[j][(idx[j]+c[0]+c[1]*(j+1))%67];
    if(bad<=6){printf("HIT %d",66-bad);for(int a:c)printf(" %d",a);puts("");fflush(stdout);}
   }
  }
  if((x-begin+1)%1000000==0 || x==end-1){
   double s=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
   printf("%d %d %lld %.3f %.3f M/s\n",begin,x+1,seen,s,0.004489*(x+1-begin)/s);fflush(stdout);
  }
 }
}
