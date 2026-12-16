// Independent count by Mobius inversion over b, summing residue classes of a.
#include <iostream>
#include <vector>
#include <map>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <numeric>
using namespace std;
using U=__uint128_t;
using L=long long;
constexpr int M=30030;
map<int, int> mult[3];
int main(){
 int r,j,k,p,d;
 while(cin>>r>>j>>k>>p>>d){
  assert((p!=7||d==1) && r>j && r%2 && (p==5||p==7));
  mult[p==7?2:d==3?1:0][r]++;
 }
 const int B=21137967;
 vector<int> mu(B+1);
 mu[1]=1;
 for(int i=1;i<=B;i++)if(mu[i])for(int t=i+i;t<=B;t+=i)mu[t]-=mu[i];
 vector<int> roots[M];
 for(int a=0;a<M;a++)roots[a*a%M].push_back(a);
 L total=0;
 for(int l=0;l<3;l++){
  vector<int> allowed[M];
  for(int c=1;c<M;c+=2){
   for(int sq=0;sq<M;sq++)if(!roots[sq].empty()){
    auto it=mult[l].find(c*sq%M);
    if(it!=mult[l].end())for(int a:roots[sq])for(int t=0;t<it->second;t++)allowed[c].push_back(a);
   }
   sort(allowed[c].begin(),allowed[c].end());
  }
  U N=l==2?U(1)<<73:l==1?U(3)<<69:U(1)<<69;
  L subtotal=0;
  for(int b=1;b<=B;b+=2)if(mu[b]!=0 && b%3){
   for(int h:{1,3}){
    U c=U(b)*b*b*h;
    auto &v=allowed[c%M];
    if(v.empty()||c>N)continue;
    L a=sqrtl((long double)(N/c));
    while(U(a)*a*c>N)--a;
    while(U(a+1)*(a+1)*c<=N)++a;
    subtotal+=(a/M)*v.size()+(upper_bound(v.begin(),v.end(),a%M)-v.begin());
   }
  }
  cout<<l<<" "<<subtotal<<endl;
  total+=subtotal;
 }
 cout<<"Independent count "<<total<<endl;
 assert(total==358720559);
}
