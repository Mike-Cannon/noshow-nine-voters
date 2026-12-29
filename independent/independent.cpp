// C++17. Read the uncompressed rule on stdin. Assertions must stay enabled.
#include <algorithm>
#include <array>
#include <cassert>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <iostream>
#include <vector>
#include <set>
using namespace std;
using I=long long;
using Perm=array<int,5>;
constexpr I L=3486784401LL, U=(L-1)/8; // 9^10 and 1111111111 in base nine
int main(){
 ios::sync_with_stdio(false); cin.tie(nullptr);
 vector<unsigned char> winner(2*L,9);
 Perm p{0,1,2,3,4};
 vector<Perm> perms;
 vector<pair<I,Perm>> ballots;
 do{
  perms.push_back(p);
  I d=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++) d=d*9+(p[i]<p[j]);
  ballots.push_back({d,p}); // candidate -> rank
 }while(next_permutation(p.begin(),p.end()));
 sort(ballots.begin(),ballots.end());
 I expanded=0,rows=0,cws=0;
 int x;
 while(cin>>x){
  int M[5][5]={}, parity=abs(x)%2, w;
  I paper=0,place=1;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
   if(i||j>1) assert(cin>>x);
   assert(abs(x)<=8 && abs(x)%2==parity);
   M[i][j]=x;M[j][i]=-x;paper+=place*(10+x);place*=21;
  }
  assert(cin>>w);assert(0<=w&&w<5);rows++;
  bool cw=false;
  for(int a=0;a<5;a++){
   int wins=count_if(M[a],M[a]+5,[](int m){return m>0;});
   if(wins==4){assert(a==w);cw=true;}
  }
  set<I> orbit;
  for(auto q:perms){
   I idx=0,key=0,b=1;
   for(int a=0;a<5;a++)for(int c=a+1;c<5;c++){
    int m=M[q[a]][q[c]];
    idx=idx*9+(m+8-parity)/2; key+=b*(m+10);b*=21;
   }
   assert(key>=paper);
   if(!orbit.insert(idx).second)continue; // first permutation in lex order
   auto &v=winner.at(idx+parity*L);assert(v==9);
   v=find(q.begin(),q.end(),w)-q.begin();expanded++;cws+=cw;
  }
 }
 assert(cin.eof());
 cout<<"rows "<<rows<<" expanded "<<expanded<<" CW "<<cws<<endl;
 // At EXACT size n each base-nine digit counts voters preferring i over j.
 // Adding a voter is ordinary integer addition without digit carries.
 vector<unsigned> current{0},next;
 vector<bool> seen(L);
 I joins=0;
 for(int n=0;n<8;n++){
  I a=(n%2)*L+(4-(n+1)/2)*U, b=((n+1)%2)*L+(4-(n+2)/2)*U;
  fill(seen.begin(),seen.end(),false);next.clear();
  for(I i:current){
   auto old=winner.at(a+i);assert(old<5);
   for(auto &[d,rank]:ballots){
    I j=i+d; auto y=winner.at(b+j);assert(y<5);
    if(n){assert(rank[y]<=rank[old]);joins++;}
    if(!seen[j]){seen[j]=true;next.push_back(j);}
   }
  }
  cout<<"voters "<<n+1<<" states "<<next.size()<<" cumulative nonempty joins "<<joins<<endl;
  current.swap(next);
 }
 assert(I(current.size()+next.size())==expanded);
 cout<<"PASS"<<endl;
}
