// Independent six-candidate check. Delete each ballot by subtraction
// from aggregate rank sums and pairwise counts. No triple lookup tables.
#include <array>
#include <algorithm>
#include <iostream>
using namespace std;
using R=array<int,6>;
struct Vote{R rank; int beats[6][6];} V[720];
int main(){
 R r{0,1,2,3,4,5};int k=0;
 do{
  Vote &v=V[k++]; v.rank=r;
  for(int a=0;a<6;a++)for(int b=0;b<6;b++)v.beats[a][b]=r[a]<r[b];
 }while(next_permutation(r.begin(),r.end()));
 long long totals[7]={},cw=0,fail=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:totals[:7],cw,fail)
 for(int i=719;i>=0;i--)for(int j=0;j<=i;j++)for(int l=0;l<=j;l++){
  int ids[]={0,i,j,l}, support[6][6]={}, sum[6]={};
  for(int id:ids)for(int a=0;a<6;a++){
   sum[a]+=V[id].rank[a];
   for(int b=0;b<6;b++)support[a][b]+=V[id].beats[a][b];
  }
  int forced=-1;
  for(int a=0;a<6;a++){
   int wins=0;for(int b=0;b<6;b++)wins+=support[a][b]>=3;
   if(wins==5)forced=a;
  }
  cw+=forced>=0;
  bool allowed[6]={true,true,true,true,true,true};
  for(int id:ids){
   auto &v=V[id]; int cut=6,best=99;
   for(int a=0;a<6;a++){
    int wins=0;for(int b=0;b<6;b++)wins+=support[a][b]-v.beats[a][b]>=2;
    if(wins==5){cut=v.rank[a];break;}
    int cost=sum[a]-v.rank[a];
    if(cost<best){best=cost;cut=6;}
    if(cost==best)cut=min(cut,v.rank[a]);
   }
   for(int a=0;a<6;a++)if(v.rank[a]>cut)allowed[a]=false;
  }
  totals[count(allowed,allowed+6,true)]++;
  if(forced>=0&&!allowed[forced])fail++;
 }
 long long n=0;
 for(int i=0;i<7;i++){cout<<i<<" acceptable: "<<totals[i]<<'\n';n+=totals[i];}
 cout<<"total "<<n<<" strict winners "<<cw<<" unacceptable strict winners "<<fail<<endl;
 return n!=62467440||totals[0]||fail;
}
