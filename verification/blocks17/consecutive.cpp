// Independent enumeration. Generate S in consecutive numerical bands.
// Factorisation and neighbour testing are both avoided.
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cmath>
#include <cstdint>
using U=uint64_t;
U root(U t){
 U r=sqrtl(t);
 while(r*r>t)--r;
 while((r+1)*(r+1)<=t)++r;
 return r;
}
int main(){
 const U N=(1ULL<<55)+1;
 // S comprises a^2 times a squarefree kernel K, with a multiple
 // of every prime dividing K except 2 and 3.
 const U limit=6*331000;
 std::vector<bool> bad(limit+1);
 std::vector<U> bases;
 for(U t=2;t*t<=limit;t++)
   for(U i=t*t;i<=limit;i+=t*t)bad[i]=true;
 for(U k=1;k<=limit;k++)if(!bad[k]){
   U b=k/std::gcd(k,U(6));
   if(k*b*b<=N)bases.push_back(k*b*b);
 }
 U prev=0,run=0,total=0;
 std::vector<U> hits,band;
 for(U part=1;part<=96;part++){
  U lo=__uint128_t(N)*(part-1)*(part-1)/9216,hi=__uint128_t(N)*part*part/9216;
  band.clear();
  for(U c:bases){
   U top=root(hi/c);
   for(U i=root(lo/c)+1;i<=top;i++)band.push_back(c*i*i);
  }
  std::sort(band.begin(),band.end());
  for(U x:band){
   if(x<=prev)return 1;
   run=(x==prev+1)?run+1:1;
   prev=x;
   if(run>=3)hits.push_back(x-1);
   if(2<=x && x<N)++total;
  }
 }
 std::cout<<total<<" centres, hits";
 for(U x:hits)std::cout<<" "<<x;
 std::cout<<std::endl;
 return !(total==687444098 && hits==std::vector<U>{2,3,49});
}
