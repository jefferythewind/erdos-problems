// Alternative exact count for the largest example, using GMP integer roots.
// Count all (a,b) with a^2 b^3 <= N, allowing arbitrary positive b.
// This is a representation count, not an index into the powerful numbers.
#include <gmpxx.h>
#include <iostream>
using namespace std;
using U=unsigned long;
static_assert(sizeof(U)>=8);
mpz_class rankAll(const mpz_class &N){
 const U B=55000000;
 mpz_class C=B+1,C3=C*C*C;
 mpz_class A=N/C3;
 mpz_sqrt(A.get_mpz_t(),A.get_mpz_t());
 mpz_class total=-A*B,den,root;
 for(U b=1;b<=B;b++){
  mpz_ui_pow_ui(den.get_mpz_t(),b,3);
  mpz_fdiv_q(root.get_mpz_t(),N.get_mpz_t(),den.get_mpz_t());
  mpz_sqrt(root.get_mpz_t(),root.get_mpz_t());
  total+=root;
 }
 for(U a=1;a<=A.get_ui();a++){
  mpz_fdiv_q_ui(root.get_mpz_t(),N.get_mpz_t(),a*a);
  mpz_root(root.get_mpz_t(),root.get_mpz_t(),3);
  total+=root;
 }
 return total;
}
int main(){
 mpz_class x("15191131279719638885"),y("137720427724123513");
 mpz_class l=(x-2)*(x-2),m=(x-1)*(x-1),r=23*23*23*y*y;
 if(l>=m || l+r!=2*m || x*x-2!=r)return 2;
 cout<<l<<" "<<m<<" "<<r<<" gap "<<m-l<<endl;
 mpz_class a=rankAll(l),b=rankAll(m-1),c=rankAll(m),d=rankAll(r-1);
 cout<<a<<" "<<b<<" "<<c<<" "<<d<<endl;
 return (a!=b || c!=d || c<=b);
}
