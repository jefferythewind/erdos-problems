// Classify every consecutive powerful triple proportional to this reduced AP.
// c = centre, d = gap. int128 required for the largest scaled products.
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
const U c=71039123397841ULL,d=20641;
U root(W n){
 U r=sqrtl((long double)n);
 while(W(r)*r>n)--r;
 while(W(r+1)*(r+1)<=n)++r;
 return r;
}
bool powerful(U n){
 for(U p=2;p*p<=n;p++)if(n%p==0){
  if(n%(p*p))return false;
  while(n%p==0)n/=p;
 }
 return n==1;
}
int main(){
 const U bound=4*c/(d*d);
 U B=1;
 while(W(B+1)*(B+1)*(B+1)<=W(bound)*(c+d))++B;
 vector<bool> sf(B+1,true);
 for(U i=2;i*i<=B;i++)for(U j=i*i;j<=B;j+=i*i)sf[j]=false;
 vector<W> cubes;
 for(U i=1;i<=B;i++)if(sf[i])cubes.push_back(W(i)*i*i);
 U tested=0,hits=0,zero=0;
 cout<<"multiplier,squares\n";
 for(U g=4;g<=bound;g+=4){
  if(!powerful(g))continue;
  W a=W(g)*(c-d),m=W(g)*c,z=W(g)*(c+d);
  ++tested;
  bool ok=true;
  for(W b:cubes){
   if(b>=z)break;
   U t=root(a/b)+1;
   W v=W(t)*t*b;
   if(v==m){++t;v=W(t)*t*b;}
   if(v<z){ok=false;break;}
  }
  if(ok){
   int squares=0;
   for(W x:{a,m,z})squares+=W(root(x))*root(x)==x;
   cout<<g<<","<<squares<<"\n";
   hits++;zero+=squares==0;
  }
 }
 cerr<<"g bound "<<bound<<" admissible "<<tested<<" consecutive "<<hits<<" zero-square "<<zero<<endl;
}
