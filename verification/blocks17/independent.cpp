// Check all exceptions using a different loop order. For each cube residue
// and square class count x values via period 30030. Test n directly mod p^2.
#include <iostream>
#include <vector>
#include <array>
#include <numeric>
#include <cmath>
#include <algorithm>
#include <cassert>
using namespace std;
using U=__uint128_t;
using L=long long;
constexpr int M=30030;
vector<int> roots[M],pr;
struct Row{int z,j,k,p,d;};
vector<Row> rows;
int main(){
 int z,j,k,p,d;
 while(cin>>z>>j>>k>>p>>d)rows.push_back({z,j,k,p,d});
 assert(rows.size()==720);
 for(int i=1;i<M;i+=2)roots[i*i%M].push_back(i);
 for(int t=17;t<50000;t++){
  int u=2;
  while(u*u<=t&&t%u)++u;
  if(u*u>t)pr.push_back(t);
 }
 constexpr int B=21137967;
 vector<bool> ok(B+1,true);
 for(int i=2;i*i<=B;i++)for(int s=i*i;s<=B;s+=i*i)ok[s]=false;
 L tested=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:tested)
 for(int c=1;c<M;c+=2){
  if(c%3==0)continue;
  for(int h:{1,3}){
   int f=L(c)*c*c*h%M;
   vector<pair<Row,int>> classes;
   for(int sq=0;sq<M;sq++)if(!roots[sq].empty()){
    int r=sq*f%M;
    // Avoid a scan of all records for each square.
    auto it=lower_bound(rows.begin(),rows.end(),r,[](Row t,int v){return t.z<v;});
    for(;it!=rows.end()&&it->z==r;it++)
      for(int i:roots[sq])classes.emplace_back(*it,i);
   }
   if(classes.empty())continue;
   for(int b=c;b<=B;b+=M)if(ok[b]){
    U base=U(b)*b*b*h;
    for(auto [w,a0]:classes){
     U bound=U(w.d)<<(w.p==5?69:73);
     for(L a=a0;U(a)*a*base<=bound;a+=M){
      U x=U(a)*a*base;
      assert(x%M==unsigned(w.z) && x>unsigned(w.j));
      ++tested;
      U n=x-w.j;
      bool found=false;
      for(int t:pr){
       L r=n%(L(t)*t);
       L offset=(t-r%t)%t;
       if(offset<w.k && r+offset>0 && r+offset<L(t)*t){
        found=true;
        if(t>10000){
          #pragma omp critical
          cout<<h<<" "<<b<<" "<<a<<" "<<w.j<<" "<<w.k<<" "<<offset<<" "<<t<<"\n";
        }
        break;
       }
      }
      if(!found)abort();
     }
    }
   }
  }
 }
 cerr<<"Independent exceptional tests "<<tested<<endl;
 return tested!=358720559;
}
