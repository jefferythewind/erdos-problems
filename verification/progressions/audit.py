"""Recount each reported #938 triple by differences of integer square roots."""
from math import isqrt,gcd
from csv import DictReader
from collections import Counter
from functools import lru_cache
assert __debug__
rows=[tuple(map(int,row.values())) for row in DictReader(open('consecutive.csv'))]
N=10**17
B=464158
assert B**3<=N<(B+1)**3
sf=bytearray([1])*(B+1)
for i in range(2,isqrt(B)+1):sf[i*i::i*i]=bytes(B//(i*i))
cub=[i**3 for i in range(1,B+1) if sf[i]]
@lru_cache(None)
def rank(x):
    return sum(isqrt(x//c) for c in cub if c<=x)
assert rank(N)==686552743
assert len(rows)==len(set(rows))==62
assert sum(z<=10**14 for _,_,_,z,_,_ in rows)==18
for i,x,y,z,d,sq in rows:
    assert x+d==y and y+d==z and z<=N
    assert sum(isqrt(t)**2==t for t in (x,y,z))==sq
    for j,v in enumerate((x,y,z)):
        assert rank(v)==i+j and rank(v-1)==i+j-1
print('Verified all positions by direct counts',Counter(row[-1] for row in rows))
shapes=Counter((y//gcd(y,d),d//gcd(y,d)) for i,x,y,z,d,sq in rows)
print('Reduced centres and gaps',shapes)
c=8428471**2
d=20641
assert c-d==2**4*3**3*(5*11*73*101)**2 and c+d==2*(23*259123)**2
assert gcd(c,d)==1
assert 4*c//d**2==666954
scales=[tuple(map(int,row.values())) for row in DictReader(open('scales.csv'))]
assert len(scales)==361 and sum(q==0 for g,q in scales)==27
assert [(g,q) for g,q in scales if g*(c+d)<=N]==[(gcd(y,t),q) for _,x,y,z,t,q in rows if t//gcd(y,t)==d]
print('All scales within scan range agree.')
