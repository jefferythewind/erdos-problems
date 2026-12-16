// Read patterns.txt on stdin. Unsigned 128-bit products throughout.
#include <algorithm>
#include <iostream>
#include <vector>
#include <numeric>
#include <cassert>
#include <cstdint>
using namespace std;
using U=__uint128_t;
constexpr int M=30030;
struct Case {int j,k; U bound;};
vector<Case> rows[M];
vector<int> primes;
bool excluded(U n,int k){
 for(int p:primes){
  int r=n%p;
  int i=r?p-r:0;
  if(i<k && (n+i)%(p*p)!=0)return true;
 }
 return false;
}
int main(){
 int r,j,k,p,d;
 U maxN=0;
 int lines=0;
 while(cin>>r>>j>>k>>p>>d){
  U N=U(d)<<(p==5?69:73);
  rows[r].push_back({j,k,N});
  maxN=max(maxN,N);
  ++lines;
 }
 assert(lines==720);
 for(int t=17;t<=10000;t+=2){
  bool ok=true;
  for(int i=3;i*i<=t;i+=2)if(t%i==0){ok=false;break;}
  if(ok)primes.push_back(t);
 }
 // For x = h b^3 a^2, precompute all admissible a residues per coefficient.
 vector<vector<pair<int,int>>> table(M);
 for(int c=1;c<M;c+=2){
  for(int a=1;a<M;a+=2){
   int z=(int64_t(c)*a*a)%M;
   if(!rows[z].empty())table[c].emplace_back(a,z);
  }
 }
 int B=1;while(U(B+1)*(B+1)*(B+1)<=maxN)++B;
 vector<char> sf(B+1,1);
 for(int i=2;i*i<=B;i++)for(int t=i*i;t<=B;t+=i*i)sf[t]=0;
 uint64_t tested=0, left=0;
 #pragma omp parallel for schedule(dynamic,8) reduction(+:tested,left)
 for(int b=1;b<=B;b+=2){
  if(!sf[b]||b%3==0)continue;
  for(int h:{1,3}){
   U c=U(h)*b*b*b;
   for(auto [a0,z]:table[c%M]){
    for(uint64_t a=a0; ;a+=M){
     U x=c*a*a;
     if(x>maxN)break;
     for(auto row:rows[z]){
      if(x<=unsigned(row.j)||x>row.bound)continue;
      ++tested;
      if(!excluded(x-row.j,row.k)){
       ++left;
       #pragma omp critical
       cout<<"survivor "<<h<<" "<<b<<" "<<a<<" "<<row.j<<" "<<row.k<<endl;
      }
     }
    }
   }
  }
 }
 cout<<"Patterns "<<lines<<" b limit "<<B<<" block tests "<<tested<<" survivors "<<left<<endl;
 return left==22 && tested==358720559 ? 0 : 1;
}
