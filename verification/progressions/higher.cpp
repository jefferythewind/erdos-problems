// Primitive odd prime power gaps, with exponent at least 2. All terms <= 10^11.
// If the centre is odd, one even endpoint has valuation 1, so the centre is a multiple of 4.
#include <cstdint>
#include <vector>
#include <algorithm>
#include <iostream>
using namespace std;
using U=uint64_t;
int main(){
 const U N=100000000000ULL;
 vector<U> left,mid;
 for(U b=1;b*b*b<=N;++b){
  bool good=true;
  for(U i=2;i*i<=b;++i)if(b%(i*i)==0){good=false;break;}
  if(!good)continue;
  for(U a=1;a*a*b*b*b<=N;++a){
   U x=a*a*b*b*b;
   (x%2?left:mid).push_back(x);
  }
 }
 sort(left.begin(),left.end());sort(mid.begin(),mid.end());
 cout<<"odd "<<left.size()<<" even "<<mid.size()<<endl;
 U gaps=0,tests=0,found=0;
 for(U p=3;2*p*p<N;p+=2){
  bool prime=true;
  for(U t=3;t*t<=p;t+=2)if(p%t==0){prime=false;break;}
  if(!prime)continue;
  U d=p*p;
  for(U e=2;2*d<N;++e,d*=p){
   ++gaps;
   size_t i=0;
   for(U x:left){
    U m=x+d;
    if(m+d>N)break;
    if(m%4)continue;
    ++tests;
    while(i<mid.size()&&mid[i]<m)++i;
    if(i==mid.size())break;
    if(mid[i]==m&&m%p&&binary_search(left.begin(),left.end(),m+d)){
     ++found;cout<<x<<" "<<m<<" "<<m+d<<" "<<p<<" "<<e<<endl;
    }
   }
  }
 }
 cout<<"gaps "<<gaps<<" tests "<<tests<<" primitive hits "<<found<<endl;
}
