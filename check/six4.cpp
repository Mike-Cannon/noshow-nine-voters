// Six candidates: some Condorcet extension satisfies participation for up to four voters.
// Up to three voters: the strict Condorcet winner, or else a Borda winner. The first check runs this with the lowest number
// as tie-break. Four voters: an alternative is acceptable if each voter likes it at least as much as every possible outcome
// (all tied Borda winners) without that voter. The second check shows that some alternative is always acceptable, and that a
// strict Condorcet winner always is. The condition is symmetric, so one ballot is fixed and the other three are unordered.
// "control" as argument takes the worst Borda score instead of the best; the check must then fail.
#include <algorithm>
#include <cstdio>
#include <string>
#include <vector>
int first_bit(int s){int i=0;while(i<6 && !(s&(1<<i)))++i;return i;}
using namespace std; typedef unsigned char u8; typedef long long ll;
int pos_[720][6]; bool control=false; vector<u8> T;
int cw(const int*v,int n){for(int x=0;x<6;x++){bool ok=true;for(int y=0;y<6&&ok;y++)if(y!=x){int s=0;for(int i=0;i<n;i++)s+=pos_[v[i]][x]<pos_[v[i]][y];ok=2*s>n;}if(ok)return x;}return -1;}
int tied(const int*v,int n){int c=cw(v,n);if(c>=0)return 1<<c;int b[6],m=99;for(int x=0;x<6;x++){b[x]=0;for(int i=0;i<n;i++)b[x]+=pos_[v[i]][x];if(control)b[x]=-b[x];m=min(m,b[x]);}int s=0;for(int x=0;x<6;x++)if(b[x]==m)s|=1<<x;return s;}
int main(int argc,char**argv){control=argc>1&&string(argv[1])=="control";int p[6]={0,1,2,3,4,5},k=0;do{for(int i=0;i<6;i++)pos_[k][p[i]]=i;k++;}while(next_permutation(p,p+6));
 T.resize(720LL*720*720);
 #pragma omp parallel for collapse(2) schedule(static)
 for(int a=0;a<720;a++)for(int b=0;b<720;b++)for(int c=0;c<720;c++){int v[3]={a,b,c};T[(a*720LL+b)*720+c]=tied(v,3);}
 static u8 acc[720][64];for(int r=0;r<720;r++)for(int S=1;S<64;S++){int m=0;for(int x=0;x<6;x++){bool ok=true;for(int y=0;y<6;y++)if(S>>y&1&&pos_[r][x]>pos_[r][y])ok=false;if(ok)m|=1<<x;}acc[r][S]=m;}
 // steps 1->2 and 2->3 with the fixed tie-break (lowest index)
 ll bad=0,st=0;
 #pragma omp parallel for reduction(+:bad,st)
 for(int a=0;a<720;a++)for(int b=0;b<720;b++){int v[2]={a,b};int w2=first_bit(tied(v,2));int w1=first_bit(tied(&a,1));st++;if(pos_[b][w2]>pos_[b][w1])bad++;
  for(int c=0;c<720;c++){int w3=first_bit(T[(a*720LL+b)*720+c]);st++;if(pos_[c][w3]>pos_[c][w2])bad++;}}
 printf("steps up to three voters %lld violations %lld\n",st,bad);
 ll n=0,empty=0,con=0,cwbad=0;
 #pragma omp parallel for reduction(+:n,empty,con,cwbad) schedule(dynamic)
 for(int a=0;a<720;a++)for(int b=a;b<720;b++)for(int c=b;c<720;c++){auto t=[&](ll x,ll y,ll z){return T[(x*720+y)*720+z];};
  int W=acc[0][t(a,b,c)]&acc[a][t(0,b,c)]&acc[b][t(0,a,c)]&acc[c][t(0,a,b)];n++;if(!W)empty++;int v[4]={0,a,b,c};int w=cw(v,4);if(w>=0){con++;if(!(W>>w&1))cwbad++;}}
 printf("four-voter profiles %lld empty %lld with Condorcet winner %lld of which not acceptable %lld\n",n,empty,con,cwbad);
 if(bad||empty||cwbad||n!=62467440){puts("SIX-CANDIDATE CHECK FAILED");return 1;}
 puts("six candidates: a rule exists for up to four voters");}
