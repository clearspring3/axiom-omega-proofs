#include <cstdint>
#include <bit>
#include <cstdio>
#include <algorithm>
using namespace std;
using U=uint64_t;
struct space {U B[64];int rank;U V[29];int mask;};
inline U red(U x,U*b){
 while(x){int k=countr_zero(x);if(!b[k])break;x^=b[k];}return x;
}
int main(){
 static U H[6][8192],y; static space A[6][1716];
 if(fread(&y,8,1,stdin)!=1||fread(H,8,6*8192,stdin)!=6*8192)return 1;
 for(int j=0;j<6;j++){
 int p=0;
 for(int m=0;m<8192;m++)if(popcount((unsigned)m)==7){
 auto &a=A[j][p++];a.mask=m;
 for(int t=m;t;t=(t-1)&m)if(popcount((unsigned)t)>=5){
 U x=red(H[j][t],a.B);if(x){a.B[countr_zero(x)]=x;a.V[a.rank++]=x;}
 }
 }}
 for(auto [i,j]:{pair{0,1},pair{0,2},pair{0,3},pair{0,4},pair{0,5},pair{1,4}}){
 int count=0;
 for(auto&a:A[i])for(auto&b:A[j]){
 U B[64];copy(a.B,a.B+64,B);
 for(int k=0;k<b.rank;k++){U x=red(b.V[k],B);if(x)B[countr_zero(x)]=x;}
 if(!red(y,B)){printf("%d %d %d %d\n",i,j,a.mask,b.mask);count++;}
 }
 fprintf(stderr,"%d %d %d\n",i,j,count);fflush(stdout);
 }
}
