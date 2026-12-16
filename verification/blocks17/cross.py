"""Verify residue coverage via gcd with the rest of the block and replay witnesses."""
from math import gcd,prod,isqrt
from pathlib import Path
from collections import Counter
if not __debug__:raise RuntimeError("Enable assertions")
def read(path):
    return [tuple(map(int,l.split())) for l in Path(path).read_text().splitlines()]
M=30030
table=read('patterns.txt')
assert table==sorted(set(table)) and len(table)==720
lookup={((x-j)%M,k):(x,j,p,d) for x,j,k,p,d in table}
assert len(lookup)==720
counts=Counter()
for r in range(M):
    start=r+M
    z=prod(range(start,start+17))
    for k in range(17,2,-1):
        shared=[]
        for x in range(start,start+k):
            g=gcd(x,z//x)
            while g%2==0:g//=2
            while g%3==0:g//=3
            shared.append(g)
        z//=start+k-1
        if (r,k) not in lookup:
            assert any((start+j)%d==0 and shared[j-d]==shared[j]==shared[j+d]==1
                       for d in range(1,2 if k<=12 else 4) for j in range(d,k-d))
        else:
            x,j,p,d=lookup[r,k]
            assert k>=13 and p in (5,7) and d in (1,3) and (p==5 or d==1)
            assert d<=j<k-d and (start+j)%d==0 and (start+j)%2
            assert x==(start+j)%M and shared[j]==1
            a,b=sorted([shared[j-d],shared[j+d]])
            assert a==1 and b%p==0
            while b%p==0:b//=p
            assert b==1
            counts[k,p]+=1
print('Verified',M*15,'length and start combinations, including',sum(counts.values()),'exceptions')
cert=[]
for h,b,a,j,k,i,p in read('independent.log'):
    n=h*b**3*a*a-j
    assert 0<=i<k<=p and all(p%t for t in range(2,isqrt(p)+1))
    assert prod(range(n,n+k))%(p*p) in range(p,p*p,p)
    cert.append((n,k,i,p))
expected=[tuple(map(int,l.split())) for l in Path('finish.log').read_text().splitlines()[:-1]]
assert len(set(cert))==22 and sorted(cert)==sorted(expected)
print('All 22 prime witnesses match and divide the full products exactly once.')
