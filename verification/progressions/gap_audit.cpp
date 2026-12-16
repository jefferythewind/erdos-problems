// Reconstruct endpoints by squarefree kernel. Check surviving middle terms
// by integer division, and verify the pair counts for both cutoffs.
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cmath>
using namespace std;
using U=uint64_t;
bool powerful(U x){
 for(U p=2;p*p*p<=x;++p)if(x%p==0){
  if(x%(p*p))return false;
  do{x/=p;}while(x%p==0);
 }
 U r=sqrtl(x);
 while(r*r>x)--r;
 while((r+1)*(r+1)<=x)++r;
 return r*r==x;
}
int main(){
 for(U p:{2,3}){
  U M=U(1)<<(p==2?52:57);
  U B=1;
  while((B+1)*(B+1)*(B+1)<=2*M)++B;
  vector<bool> sf(B+1,true);
  for(U i=2;i*i<=B;++i)for(U j=i*i;j<=B;j+=i*i)sf[j]=false;
  vector<U> v;
  v.reserve(p==2?77000000:242000000);
  for(U b=1;b<=B;b+=2)if(sf[b]&&b%p){
   // x=b*t^2 with b dividing t
   for(U t=b;b*t*t<=2*M;t+=2*b)if(t%p)v.push_back(b*t*t);
  }
  sort(v.begin(),v.end());
  U pairs=0;
  for(U d=p;d<M;d*=p){
   size_t i=0,j=0;
   while(j<v.size() && v[j]<=M+d){
    if(v[j]<v[i]+2*d){++j;continue;}
    if(v[j]>v[i]+2*d){++i;continue;}
    U m=v[j]-d;
    ++pairs;
    cout<<p<<" "<<d<<" "<<m<<'\n';
    if(powerful(m))return 1;
    ++i;++j;
   }
  }
  if(pairs!=(p==2?106:61))return 2;
  cerr<<"Verified "<<pairs<<" pairs for "<<p<<endl;
 }
}
