// Exact open-interval search for a^2 b^3. Repeated representations are harmless.
// Inputs: left and right endpoint (positive, <=10^37). Requires GCC/Clang.
#include <iostream>
#include <cstdint>
#include <cmath>
#include <string>
#include <algorithm>
using namespace std;
using W=__uint128_t;
using U=uint64_t;
W readnum(string s){
 W n=0,cap=1;
 for(int i=0;i<37;i++)cap*=10;
 for(char c:s){
  if(c<'0'||c>'9'||n>cap/10)abort();
  n=10*n+(c-'0');
  if(n>cap)abort();
 }
 return n;
}
W sq(U a){return W(a)*a;}
W cube(U a){return W(a)*a*a;}
U root(W x){
 U t=sqrtl((long double)x);
 while(sq(t)>x)--t;
 while(sq(t+1)<=x)++t;
 return t;
}
U third(W x){
 U t=cbrtl((long double)x);
 while(cube(t)>x)--t;
 while(cube(t+1)<=x)++t;
 return t;
}
int main(){
 string x,z;
 while(cin>>x>>z){
  W L=readnum(x),H=readnum(z)-1;
  if(L<1||L>H||H>readnum("10000000000000000000000000000000000000"))return 2;
  U B=powl((long double)H,0.2L);
  U A=root(H/cube(B+1));
  bool clear=true;
  for(U b=1;b<=B;b++){
   U a=root(L/cube(b))+1;
   if(sq(a)*cube(b)<=H){cout<<"blocked "<<a<<" "<<b<<endl;clear=false;break;}
  }
  if(!clear)continue;
  for(U a=1;a<=A;a++){
   U b=max(B+1,third(L/sq(a))+1);
   if(sq(a)*cube(b)<=H){cout<<"blocked "<<a<<" "<<b<<endl;clear=false;break;}
  }
  if(clear)cout<<"empty "<<B<<" "<<A<<endl;
 }
}
