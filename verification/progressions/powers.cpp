// g++ -O3 -std=c++17 powers.cpp -o powers
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using U=uint64_t;
// In both reduced cases endpoints are odd. For powers of 3 they are also units at 3.
int main(){
 for(U p:{2,3}){
  U M=U(1)<<(p==2?52:57);
  vector<U> xs;
  xs.reserve(p==2?77000000:390000000);
  for(U b=1;b*b*b<=2*M;b+=2){
   if(p==3&&b%3==0)continue;
   bool ok=true;
   for(U i=3;i*i<=b;i+=2)if(b%(i*i)==0){ok=false;break;}
   if(!ok)continue;
   U k=b*b*b;
   for(U a=1;a*a*k<=2*M;a+=2)
    if(p==2||a%3)xs.push_back(a*a*k);
  }
  sort(xs.begin(),xs.end());
  if(adjacent_find(xs.begin(),xs.end())!=xs.end())return 2;
  cout<<"prime "<<p<<" endpoints "<<xs.size()<<endl;
  U pairs=0,hits=0,gaps=0;
  for(U d=p;d<M;d*=p){
   ++gaps;
   auto r=xs.begin();
   for(U x:xs){
    U m=x+d;
    if(m>M)break;
    while(r!=xs.end()&&*r<m+d)++r;
    if(r==xs.end())break;
    if(*r!=m+d)continue;
    ++pairs;
    if(m%4==2 || (p==3&&m%3==0))continue;
    U odd=m;
    while(!(odd&1))odd>>=1;
    if(binary_search(xs.begin(),xs.end(),odd)){
     cout<<x<<" "<<m<<" "<<m+d<<" gap "<<d<<endl;
     hits++;
    }
   }
  }
  cout<<"gaps "<<gaps<<" endpoint pairs "<<pairs<<" hits "<<hits<<endl;
  if(hits)return 1;
 }
}
