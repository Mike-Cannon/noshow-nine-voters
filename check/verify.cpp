// Full check with NO symmetry reduction. usage: verify N rule.txt   build: g++ -O3 -fopenmp -o verify verify.cpp   memory at N=8: about 4.5 GB
// Every margin table reachable with 1..N ballots is generated ballot by ballot; every (table, extra ballot) is tested.
// Input is validated: ten same-parity margins and a winner 0-4 per line, lines sorted, each line the least member of its orbit.
#include <cstdio>
#include <sstream>
#include <fstream>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <string>
using namespace std; typedef long long ll; typedef unsigned char u8;
int N; int bal[120][5],rk[120][5],pr[5][5],pi_[10],pj[10],vote[120][10]; vector<u8> T[2]; // T[parity]: low nibble min ballots (15 none), high nibble winner (15 none)
int B[2],top[2]; ll W[2][10],SZ[2];
ll pos(int par,const int*m){ll s=0;for(int t=0;t<10;t++)s+=W[par][t]*((m[t]+top[par])/2);return s;}
void un(int par,ll c,int*m){for(int t=0;t<10;t++){m[t]=int(c%B[par])*2-top[par];c/=B[par];}}
int main(int c,char**v){if(c!=3 || strlen(v[1])!=1 || v[1][0]<'1' || v[1][0]>'8'){
  puts("usage: verify N rule.txt (1 <= N <= 8)");return 2;
 }
 N=v[1][0]-'0';int a[5]={0,1,2,3,4},k=0;do{for(int i=0;i<5;i++){bal[k][i]=a[i];rk[k][a[i]]=i;}k++;}while(next_permutation(a,a+5));
 k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){pr[i][j]=k;pi_[k]=i;pj[k++]=j;}
 for(int r=0;r<120;r++)for(int t=0;t<10;t++)vote[r][t]=rk[r][pi_[t]]<rk[r][pj[t]]?1:-1;
 for(int p=0;p<2;p++){top[p]=N%2==p?N:N-1;B[p]=top[p]+1;ll w=1;for(int t=0;t<10;t++){W[p][t]=w;w*=B[p];}SZ[p]=w;T[p].assign(w,0xff);}
 // expand the rule file: M_xy = C_{p(x)p(y)}, winner p^-1(w), least p in lexicographic order wins
 ifstream f(v[2]);if(!f){puts("cannot open rule");return 2;}int m[10],w;ll rows=0,last=-1;string line;
 auto bad=[&](const char*s){printf("INVALID INPUT line %lld: %s\n",rows,s);exit(2);};
 auto cwin=[&](const int*m){for(int x=0;x<5;x++){bool ok=true;for(int y=0;y<5;y++)if(y!=x&&(x<y?m[pr[x][y]]:-m[pr[y][x]])<=0)ok=false;if(ok)return x;}return -1;};
 auto code=[&](const int*m){ll s=0;for(int t=9;t>=0;t--)s=s*32+m[t]+16;return s;};
 while(getline(f,line)){
  ++rows;
  istringstream in(line);
  for(int &value:m){
   if(!(in>>value))bad("not eleven integers");
   if(value < -N || value > N)bad("margin out of range");
  }
  string extra;
  if(!(in>>w) || (in>>extra))bad("not eleven integers");
  if(w<0||w>4)bad("winner out of range");int par=abs(m[0])%2;for(int t=0;t<10;t++){if(abs(m[t])%2!=par)bad("mixed parity");if(abs(m[t])>top[par])bad("margin out of range");}
  ll C=code(m);if(C<=last)bad("lines not strictly increasing");last=C;
  for(int p=119;p>=0;p--){int q[10];for(int t=0;t<10;t++){int x=bal[p][pi_[t]],y=bal[p][pj[t]];q[t]=x<y?m[pr[x][y]]:-m[pr[y][x]];}if(code(q)<C)bad("not the least member of its orbit");
   u8&z=T[par][pos(par,q)];z=(z&15)|(rk[p][w]<<4);}}
 if(f.bad())bad("read error");
 // reachability
 {int z[10]={0};T[0][pos(0,z)]&=0xf0;}
 for(int n=0;n<N;n++){int par=n&1;ll add=0;
  #pragma omp parallel for schedule(dynamic,1<<16) reduction(+:add)
  for(ll i=0;i<SZ[par];i++)if((T[par][i]&15)==n){int m[10];un(par,i,m);for(int r=0;r<120;r++){int q[10];for(int t=0;t<10;t++)q[t]=m[t]+vote[r][t];u8*z=&T[!par][pos(!par,q)];u8 o=__atomic_load_n(z,__ATOMIC_RELAXED);while((o&15)>n+1){if(__atomic_compare_exchange_n(z,&o,(u8)((o&0xf0)|(n+1)),true,__ATOMIC_RELAXED,__ATOMIC_RELAXED)){add++;break;}}}}
  printf("first reached with %d ballots: %lld\n",n+1,add);fflush(stdout);}
 ll tab=0,cw=0,cbad=0,miss=0,ed=0,pbad=0;
 for(int par=0;par<2;par++){
  #pragma omp parallel for schedule(dynamic,1<<16) reduction(+:tab,cw,cbad,miss,ed,pbad)
  for(ll i=0;i<SZ[par];i++){u8 z=T[par][i];int n=z&15;if(n==15 || (N==1 && n==0))continue;tab++;int m[10];un(par,i,m);int w=z>>4;if(w>4){miss++;continue;}
   int C=cwin(m);if(C>=0){cw++;if(C!=w)cbad++;}
   if(n<N){ // the zero table (n=0) also occurs with two opposite ballots
    if(n==0&&N<3)continue; /* a table is tested once, at its least size n; any larger size k has the same parity and k<=N-1 */ for(int r=0;r<120;r++){int q[10];for(int t=0;t<10;t++)q[t]=m[t]+vote[r][t];int y=T[!par][pos(!par,q)]>>4;ed++;if(y>4||rk[r][y]>rk[r][w])pbad++;}}}}
 printf("rows %lld | margin tables %lld | with Condorcet winner %lld | joins checked %lld\nmissing %lld | Condorcet violations %lld | participation violations %lld\n%s\n",rows,tab,cw,ed,miss,cbad,pbad,(miss||cbad||pbad)?"FAIL":"PASS");return miss||cbad||pbad;}
