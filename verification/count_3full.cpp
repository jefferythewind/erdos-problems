// Independent count only. No test of whether the neighbours are powerful.
// g++ -std=c++17 -O3 -fopenmp count_3full.cpp -o count && ./count
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using I = unsigned __int128;
using U = uint64_t;
I cube(U x){return I(x)*x*x;}
I fourth(U x){return cube(x)*x;}
U root(I n){
    U a=std::cbrt((double)n);
    while(cube(a)>n) --a;
    while(cube(a+1)<=n) ++a;
    return a;
}
int main(){
    I N=1;
    for(int i=0;i<31;i++) N*=10;
    U B=56234132, C=1584893;
    if(fourth(B)>N || fourth(B+1)<=N || fourth(C)*C>N || fourth(C+1)*(C+1)<=N) return 2;
    std::vector<unsigned char> sf(B+1,1);
    for(U j=2;j*j<=B;j++) for(U b=j*j;b<=B;b+=j*j) sf[b]=0;
    U total=0;
    // Each 3-full m has a unique representation a^3 b^4 c^5
    // with b,c squarefree and coprime. There is no restriction on a.
    #pragma omp parallel for reduction(+:total) schedule(dynamic,1)
    for(U c=1;c<=C;c++){
        if(!sf[c])continue;
        I Q=N/(fourth(c)*c);
        U part=0;
        for(U b=1;fourth(b)<=Q;b++)
            if(sf[b] && (c==1 || std::gcd(b,c)==1))part+=root(Q/fourth(b));
        total+=part;
    }
    std::cout<<total<<std::endl;
    return total==100053270534ULL ? 0:1;
}
