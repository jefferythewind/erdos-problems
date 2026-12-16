// Exact sliding windows over the sorted powerful integers to 10^17.
// Use 128-bit band boundaries. Keep the last two values across bands.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
U root(U x){
 U y=sqrtl(x);
 while(y*y>x)--y;
 while((y+1)*(y+1)<=x)++y;
 return y;
}
int main(){
 const U N=100000000000000000ULL, bands=96;
 vector<U> cubes,v;
 for(U b=1;b*b*b<=N;b++){
  bool good=true;
  for(U t=2;t*t<=b;t++)if(b%(t*t)==0){good=false;break;}
  if(good)cubes.push_back(b*b*b);
 }
 U x=0,y=0,count=0,hits=0;
 cout<<"index,first,middle,last,gap,squares\n";
 for(U part=1;part<=bands;part++){
  U lo=__uint128_t(N)*(part-1)*(part-1)/(bands*bands);
  U hi=__uint128_t(N)*part*part/(bands*bands);
  v.clear();
  for(U c:cubes){
   if(c>hi)break;
   U top=root(hi/c);
   for(U i=root(lo/c)+1;i<=top;++i)v.push_back(c*i*i);
  }
  sort(v.begin(),v.end());
  for(U z:v){
   if(z<=y)return 1;
   if(x&&z-y==y-x){
    int sq=0;
    for(U a:{x,y,z})sq+=root(a)*root(a)==a;
    cout<<count-1<<","<<x<<","<<y<<","<<z<<","<<y-x<<","<<sq<<endl;
    ++hits;
   }
   ++count;x=y;y=z;
  }
 }
 cerr<<count<<" powerful integers, "<<hits<<" consecutive progressions\n";
}
