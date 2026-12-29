// Margin-based no-show search, 5 candidates. usage: ns N out.cnf|-   (own implementation)
// 1. enumerate canonical margin classes; 2. arc consistency, valid for EVERY margin rule; 3. optional CNF for canonical-form rules
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef long long ll; typedef uint8_t u8;
int P[120][5],POS[120][5]; int PT[5][5],PA[10],PB[10]; ll W[10],OFFC; ll Cc[120][10]; ll DV[120][120]; int V[120][10]; int CMP[120][120],INVP[120]; u8 PM[120][32];
double T0; double el(){return omp_get_wtime()-T0;}
void dec(ll c,int*M){for(int t=0;t<10;t++){M[t]=c%32-16;c/=32;}}
void base(const int*M,ll*b){for(int p=0;p<120;p++){ll s=OFFC;for(int t=0;t<10;t++)s+=Cc[p][t]*M[t];b[p]=s;}}
inline ll mn(const ll*b,const ll*d){ll m=LLONG_MAX;for(int p=0;p<120;p++){ll x=b[p]+d[p];m=x<m?x:m;}return m;}
inline int am(const ll*b,const ll*d,ll m){for(int p=0;p<120;p++)if(b[p]+d[p]==m)return p;return -1;}
int main(int c,char**v){T0=omp_get_wtime();int n=atoi(v[1]);
 int a[5]={0,1,2,3,4},k=0;do{for(int i=0;i<5;i++){P[k][i]=a[i];POS[k][a[i]]=i;}k++;}while(next_permutation(a,a+5));
 auto idx=[&](int*q){for(int i=0;i<120;i++)if(!memcmp(P[i],q,20))return i;return -1;};
 k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){PT[i][j]=k;PA[k]=i;PB[k]=j;k++;}
 OFFC=0;for(int t=0;t<10;t++){W[t]=1LL<<(5*t);OFFC+=16*W[t];}
 for(int p=0;p<120;p++){for(int t=0;t<10;t++){int x=P[p][PA[t]],y=P[p][PB[t]];Cc[p][t]=x<y?W[PT[x][y]]:-W[PT[y][x]];}
  for(int m=0;m<32;m++){PM[p][m]=0;for(int x=0;x<5;x++)if(m>>x&1)PM[p][m]|=1<<P[p][x];}
  for(int q=0;q<120;q++){int z[5];for(int i=0;i<5;i++)z[i]=P[p][P[q][i]];CMP[p][q]=idx(z);if(CMP[p][q]==0)INVP[p]=q;}}
 for(int r=0;r<120;r++){for(int t=0;t<10;t++)V[r][t]=POS[r][PA[t]]<POS[r][PB[t]]?1:-1;for(int p=0;p<120;p++){DV[r][p]=0;for(int t=0;t<10;t++)DV[r][p]+=Cc[p][t]*V[r][t];}}
 vector<vector<ll>> L(n+1);L[0]={OFFC};
 for(int q=1;q<=n;q++){auto&A=L[q-1];vector<ll> R(A.size()*120);
  #pragma omp parallel for schedule(dynamic,256)
  for(size_t i=0;i<A.size();i++){int M[10];ll b[120];dec(A[i],M);base(M,b);for(int r=0;r<120;r++)R[i*120+r]=mn(b,DV[r]);}
  sort(R.begin(),R.end());R.erase(unique(R.begin(),R.end()),R.end());L[q]=R;}
 vector<ll> S,Q;for(int q=1;q<=n;q++){S.insert(S.end(),L[q].begin(),L[q].end());if(q<n)Q.insert(Q.end(),L[q].begin(),L[q].end());}
 for(auto*z:{&S,&Q}){sort(z->begin(),z->end());z->erase(unique(z->begin(),z->end()),z->end());}
 size_t N=S.size(),E=Q.size();auto id=[&](ll x){return (int)(lower_bound(S.begin(),S.end(),x)-S.begin());};
 vector<vector<u8>> st(N);vector<u8> D(N,31);vector<int> src(E);size_t cwn=0,symn=0;ll members=0;
 for(size_t i=0;i<N;i++){int M[10];ll b[120];dec(S[i],M);base(M,b);for(int p=0;p<120;p++)if(b[p]==S[i])st[i].push_back(p);symn+=st[i].size()>1;members+=120/st[i].size();
  for(int x=0;x<5;x++){bool ok=true;for(int y=0;y<5;y++)if(y!=x)ok&=x<y?M[PT[x][y]]>0:M[PT[y][x]]<0;if(ok){D[i]=1<<x;cwn++;}}}
 for(size_t i=0;i<E;i++)src[i]=id(Q[i]);
 printf("n=%d classes %zu symmetric %zu condorcet %zu sources %zu distinct margin tables %lld [%.1fs]\n",n,N,symn,cwn,E,members,el());fflush(stdout);
 vector<int> to(E*120);vector<u8> by(E*120);
 #pragma omp parallel for schedule(dynamic,256)
 for(size_t i=0;i<E;i++){int M[10];ll b[120];dec(Q[i],M);base(M,b);for(int r=0;r<120;r++){ll m=mn(b,DV[r]);to[i*120+r]=id(m);by[i*120+r]=am(b,DV[r],m);}}
 static u8 GE[120][32],LE[120][32];for(int r=0;r<120;r++)for(int m=0;m<32;m++){int lo=9,hi=-1;for(int x=0;x<5;x++)if(m>>x&1){lo=min(lo,POS[r][x]);hi=max(hi,POS[r][x]);}GE[r][m]=LE[r][m]=0;for(int x=0;x<5;x++){if(POS[r][x]>=lo)GE[r][m]|=1<<x;if(POS[r][x]<=hi)LE[r][m]|=1<<x;}}
 int rounds=0;size_t empty=0;while(true){rounds++;bool ch=false;
  for(size_t i=0;i<E;i++){int s=src[i];for(int r=0;r<120;r++){int d=to[i*120+r],p=by[i*120+r];u8 dd=PM[INVP[p]][D[d]];u8 ns=D[s]&GE[r][dd];u8 nd=D[d]&PM[p][LE[r][ns]];if(ns!=D[s]||nd!=D[d]){D[s]=ns;D[d]=nd;ch=true;}}}
  for(size_t i=0;i<N;i++)if(st[i].size()>1){u8 m=D[i];for(int p:st[i])m&=PM[p][D[i]];if(m!=D[i]){D[i]=m;ch=true;}}
  empty=0;for(u8 x:D)empty+=!x;if(empty||!ch)break;}
 size_t h[6]={0};for(u8 x:D)h[__builtin_popcount(x)]++;
 printf("arc consistency (all margin rules): rounds %d empty %zu; domain sizes 1..5: %zu %zu %zu %zu %zu [%.1fs]\n",rounds,empty,h[1],h[2],h[3],h[4],h[5],el());fflush(stdout);
 if(empty){puts("RESULT: NO margin-based rule exists (propagation alone).");return 0;}
 if(v[2][0]=='-')return 0;
 // canonical-form rule: phi(M)=sigma_p^-1 g(canon M), p least index attaining the minimum
 vector<vector<ll>> TC(omp_get_max_threads());
 #pragma omp parallel for schedule(dynamic,64)
 for(size_t i=0;i<E;i++){auto&K=TC[omp_get_thread_num()];int s=src[i];bool ss=st[s].size()>1;int M[10];dec(Q[i],M);ll b0[120];base(M,b0);
  auto em=[&](int pa,int d,int pb,int r){for(int x=0;x<5;x++)if(D[s]>>P[pa][x]&1)for(int y=0;y<5;y++)if((D[d]>>P[pb][y]&1)&&POS[r][y]>POS[r][x]){
    ll A=s*5LL+P[pa][x]+1,B=d*5LL+P[pb][y]+1;if(A>B)swap(A,B);K.push_back(A<<32|B);}};
  bool any=ss;for(int r=0;r<120;r++){int d=to[i*120+r];if(!ss&&st[d].size()==1)em(0,d,by[i*120+r],r);else any=true;}
  if(any)for(int q=0;q<120;q++){ // member sigma_q C : code_p(sigma_q C)=code_{p*q}(C)
    ll b[120];for(int p=0;p<120;p++)b[p]=b0[CMP[p][q]];int pa=0;while(b[pa]!=S[s])pa++;
    for(int r=0;r<120;r++){int d=to[i*120+r];if(!ss&&st[d].size()==1)continue;int rq=CMP[q][r];int pb=am(b,DV[rq],S[d]);em(pa,d,pb,rq);}}
  if(K.size()>30000000){sort(K.begin(),K.end());K.erase(unique(K.begin(),K.end()),K.end());}}
 vector<ll> K;for(auto&t:TC){K.insert(K.end(),t.begin(),t.end());vector<ll>().swap(t);}sort(K.begin(),K.end());K.erase(unique(K.begin(),K.end()),K.end());
 FILE*f=fopen(v[2],"w");size_t units=0;for(auto k:K)if((k>>32)==(k&0xffffffffLL))units++;
 size_t neg=0;for(u8 x:D)neg+=5-__builtin_popcount(x);
 fprintf(f,"p cnf %zu %zu\n",N*5,N+neg+K.size());for(size_t i=0;i<N;i++){for(int x=0;x<5;x++)if(D[i]>>x&1)fprintf(f,"%zu ",i*5+x+1);fputs("0\n",f);for(int x=0;x<5;x++)if(!(D[i]>>x&1))fprintf(f,"-%zu 0\n",i*5+x+1);}
 for(auto k:K)fprintf(f,"-%lld -%lld 0\n",k>>32,k&0xffffffffLL);fclose(f);
 string sf=string(v[2])+".states";FILE*g=fopen(sf.c_str(),"wb");fwrite(S.data(),8,N,g);fclose(g);
 printf("clauses: pairs %zu (self %zu) [%.1fs]\n",K.size(),units,el());}
