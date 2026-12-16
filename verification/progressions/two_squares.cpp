// Certify both open gaps without forming products beyond the input size.
#include <cmath>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
W sq(U a){return W(a)*a;}
W cube(U a){return W(a)*a*a;}
U root(W x){
 U r=sqrtl((long double)x);
 while(sq(r)>x)--r;
 while(sq(r+1)<=x)++r;
 return r;
}
U third(W x){
 U r=cbrtl((long double)x);
 while(cube(r)>x)--r;
 while(cube(r+1)<=x)++r;
 return r;
}
bool clear_gap(W l,W r){
 const U B=48000000;
 U A=root((r-1)/cube(B+1));
 for(U b=1;b<=B;b++){
  U a=root(l/cube(b))+1;
  if(sq(a)<=(r-1)/cube(b)){cout<<"block "<<a<<" "<<b<<endl;return false;}
 }
 for(U a=1;a<=A;a++){
  U b=max(B+1,third(l/sq(a))+1);
  if(cube(b)<=(r-1)/sq(a)){cout<<"block "<<a<<" "<<b<<endl;return false;}
 }
 cout<<"empty "<<B<<" "<<A<<endl;
 return true;
}
int main(){
 constexpr U x=15191131279719638885ULL,y=137720427724123513ULL;
 W z=sq(x)-2;
 if(z%cube(23)!=0 || z/cube(23)!=sq(y))return 2;
 return !(clear_gap(sq(x-2),sq(x-1)) && clear_gap(sq(x-1),z));
}
