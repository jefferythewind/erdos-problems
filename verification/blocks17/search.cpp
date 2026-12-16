// g++ -std=c++17 -O3 -fopenmp search.cpp -o search && ./search
// Exhaustive search for centres m, 2 <= m <= 2^55, with all three
// terms powerful away from 2 and 3. Positive integers, 64-bit only.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U = uint64_t;
constexpr U N=U(1)<<55;
struct Prime { U p, inv, lim, cube; };
std::vector<Prime> primes;

void prepare() {
  for(U p=5;p*p*p<=N+1;p+=2){
    if(p%3==0) continue;
    bool ok=true;
    for(auto r:primes){
      if(r.p*r.p>p) break;
      if(p%r.p==0){ok=false;break;}
    }
    if(!ok) continue;
    U inv=1;
    for(int i=0;i<6;++i) inv*=2-p*inv;
    if(inv*p!=1) std::abort();
    primes.push_back({p,inv,UINT64_MAX/p,p*p*p});
  }
}
bool square(U n){
  U r=std::sqrt(double(n));
  return r*r==n || (r+1)*(r+1)==n || (r-1)*(r-1)==n;
}
U strip(U n){
  while(!(n&1)) n>>=1;
  while(n%3==0)n/=3;
  return n;
}
// For odd p and 0<x<2^64, x*inv mod 2^64 <= floor((2^64-1)/p)
// iff p divides x. In that case the product is the quotient.
bool reduce(U &x,const Prime& r){
  U q=x*r.inv;
  if(q>r.lim)return true;
  q*=r.inv;
  if(q>r.lim)return false;
  x=q;
  while((q=x*r.inv)<=r.lim)x=q;
  return true;
}
bool check(U m){
  U x=strip(m-1), y=strip(m+1);
  for(auto &r:primes){
    if(r.cube>x && r.cube>y)break;
    if(!reduce(x,r) || !reduce(y,r))return false;
  }
  return square(x)&&square(y);
}
int main(){
  prepare();
  U tested=0;
  std::vector<U> hits;
  std::cout<<"Primes "<<primes.size()<<std::endl;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:tested)
  for(U b=1;b<=330281;++b){
    if(std::gcd(b,U(6))!=1||b*b*b>N) continue;
    bool sf=true;
    for(U i=5;i*i<=b;i+=2) if(b%(i*i)==0){sf=false;break;}
    if(!sf)continue;
    // m=d*a^2*b^3, b squarefree coprime to 6, d in {1,2,3,6}.
    for(U d:{1,2,3,6}){
      U k=d*b*b*b, bound=N/k;
      for(U a=1;a*a<=bound;++a){
        U m=k*a*a;
        if(m==1)continue;
        ++tested;
        if(check(m)){
          #pragma omp critical
          hits.push_back(m);
        }
      }
    }
  }
  std::sort(hits.begin(),hits.end());
  std::cout<<"Centres tested "<<tested<<" hits "<<hits.size()<<"\n";
  for(auto m:hits) std::cout<<m<<"\n";
}
