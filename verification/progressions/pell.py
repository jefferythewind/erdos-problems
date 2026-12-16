"""Positive obstructions only for van Doorn's Pell sequence, not a completeness test."""
from math import isqrt
x,y=11427,617
for k in range(16):
    assert x*x-343*y*y==2
    a,m,z=(x-2)**2,(x-1)**2,x*x-2
    assert a+z==2*m
    for b in range(2,10001):
        i=isqrt(a//(b**3))+1
        v=i*i*b**3
        if a<v<z and v!=m:
            print(k,'blocked',b,'coefficient',i)
            break
    else:print(k,'no obstruction with b <= 10000')
    x,y=130576328*x+2418307437*y,7050459*x+130576328*y
