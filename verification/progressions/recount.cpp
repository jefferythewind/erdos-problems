// Cross-check every scale. Permit non-squarefree b and count both open gaps
// separately. Duplicate representations never affect an emptiness test.
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
U root(W x) {
 U a=sqrtl((long double)x);
 while(W(a+1)*(a+1)<=x)++a;
 while(W(a)*a>x)--a;
 return a;
}
int main(){
 constexpr U M=71039123397841,D=20641;
 U bound=4*M/(D*D);
 vector<bool> eligible(bound+1);
 for(U b=1;b*b*b<=bound;b++)
  for(U a=1;a*a*b*b*b<=bound;++a)eligible[a*a*b*b*b]=true;
 cout<<"multiplier,squares\n";
 for(U g=1;g<=bound;g++)if(eligible[g]&&g%2==0){
  W l=W(g)*(M-D),m=W(g)*M,r=W(g)*(M+D);
  bool ok=true;
  for(U b=1;W(b)*b*b<r;b++){
   W cube=W(b)*b*b;
   if(root((m-1)/cube)!=root(l/cube)||root((r-1)/cube)!=root(m/cube)){
    ok=false;
    break;
   }
  }
  if(ok){
   int q=0;
   for(W x:{l,m,r})q+=(root(x)>root(x-1));
   cout<<g<<","<<q<<"\n";
  }
 }
}
