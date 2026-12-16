from math import isqrt,gcd
from sympy import factorint
N=10**7
A=sorted({b**3*a*a for b in range(1,216) for a in range(1,isqrt(N//b**3)+1)})
S=set(A)
for m in A:
 for x in A:
  if x>=m or 2*m-x>N:continue
  if 2*m-x in S and len(f:=factorint(m-x))==1:
   p,e=next(iter(f.items()))
   print(x,m,2*m-x,p,e,gcd(m,x))
