"""Finite residue coverage and small-start checks for the three-term lemma."""
from itertools import product
from math import prod, isqrt, gcd
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")

def small_prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def uncovered(k):
    primes = [p for p in (5,7,11) if p < k]
    assert primes == [p for p in range(5,k) if small_prime(p)]
    bad=[]
    for residues in product(*(range(p) for p in primes)):
        repeated=set()
        for p,r in zip(primes,residues):
            idx=list(range(r,k,p)) # first index divisible by p is -start mod p
            if len(idx)>1: repeated.update(idx)
        if not any(not repeated.intersection(range(j,j+3)) for j in range(k-2)):
            bad.append(residues)
    return prod(primes),bad

def first_singleton(n):
    p=2
    while p*p<=n:
        if n%p==0:
            if n%(p*p): return p
            while n%p==0: n//=p
        p+=1
    return n if n>1 else None

N=2**55
B=330280
assert B**3<=N<(B+1)**3
sf=bytearray([1])*(B+1)
for i in range(2,isqrt(B)+1): sf[i*i::i*i]=bytes(B//(i*i))
count=sum(isqrt(N//(d*b**3)) for b in range(1,B+1) if sf[b] and gcd(b,6)==1
          for d in (1,2,3,6))-1
print('Independent centre count',count)
for k in range(3,14):
    total,bad=uncovered(k)
    print('length',k,'patterns',total,'uncovered',len(bad),'first',bad[:1])
    assert (len(bad)==0)==(k<=12)
lines=Path('hits.txt').read_text().splitlines()
assert int(lines[1].split()[2])==count
hits=list(map(int,lines[2:]))
assert int(lines[1].split()[4])==len(hits)
assert hits==[2,3,49]
for m in hits:
    for x in (m-1,m,m+1):
        while x%2==0:x//=2
        while x%3==0:x//=3
        assert first_singleton(x) is None
for k in range(3,13):
    for start in range(1,max(hits)):
        N=prod(range(start,start+k))
        p=first_singleton(N)
        assert p and small_prime(p) and N%p==0 and N%(p*p)
print('PASS: all 480 small-start products have a singleton prime')

# For length 13 use steps 1, 2 and 3 dividing the first term.
remaining=[]
for n in range(1,2311):
    clear={i for i in range(13) if not any((n+i)%p==0 and (i>=p or i+p<13)
                                            for p in (5,7,11))}
    if not any((n+i)%d==0 and {i+d,i+2*d}<=clear for i in clear for d in (1,2,3)):
        remaining.append(n)
assert remaining==[21,791,1507,2277]
for n in range(1,145):
    number=prod(range(n,n+13))
    p=first_singleton(number)
    assert p and small_prime(p) and number%p==0 and number%(p*p)
print('Length 13: all 144 small starts excluded. Remaining classes modulo 2310:',remaining)
