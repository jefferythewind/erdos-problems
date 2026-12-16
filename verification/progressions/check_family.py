"""Check records and compare the two overlapping enumerations."""
from math import isqrt,gcd
from itertools import combinations
from collections import Counter
from pathlib import Path
def data(f):
    return [tuple(map(int,line.split(','))) for line in Path(f).read_text().splitlines()[1:]]
def square(n):return isqrt(n)**2==n
def member(x,m,z):
    return square(m) and ((square(2*x) and square(3*z)) or (square(3*x) and square(2*z)))
assert __debug__
full=[row[1:4] for row in data('consecutive.csv')]
family=data('generated.csv')
assert len(family)==len(set(row[:3] for row in family))==221
assert [r[:3] for r in family if r[2]<=10**17]==[r for r in full if member(*r)]
for x,m,z,A,B,u,v,h in family:
    assert 0<x<m<z<=10**37 and x+z==2*m and member(x,m,z)
    assert A*B==6 and gcd(A*u*u,B*v*v)==1 and h%2==0 and h*u*v%3==0
    assert m==(h*(A*u*u+B*v*v))**2
    assert {x,z}=={48*(h*u*v)**2,2*(h*(B*v*v-A*u*u))**2}
for (x,m,z),(y,n,w) in combinations(full+[r[:3] for r in family],2):
    if x*n!=y*m and all(map(square,(x*y,m*n,z*w))):
        assert max(n,m)>4*min(n,m)
print('Successful parameters',Counter(row[3:7] for row in family))
print('20 matches through 10^17. All recorded spacing tests passed.')
