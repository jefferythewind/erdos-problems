"""Fast reproduction via SymPy factorization and primality testing below 2^64."""
from pathlib import Path
from math import prod
from sympy import factorint, isprime
if not __debug__:raise RuntimeError("Enable assertions")
def factors(x):
    f=factorint(x)
    assert prod(p**a for p,a in f.items())==x and all(isprime(p) for p in f)
    return f
rows=[tuple(map(int,l.split())) for l in Path('pairs.txt').read_text().splitlines()]
assert len(rows)==len(set(rows))==167 and sum(p==2 for p,d,m in rows)==106
for p,d,m in rows:
    assert p in (2,3) and 1<d<m<=2**(52 if p==2 else 57) and m%p
    assert set(factors(d))=={p}
    assert all(1 not in factors(x).values() for x in (m-d,m+d))
    t=min(r for r,e in factors(m).items() if e==1)
    assert m%t==0 and m%(t*t)
    print(p,d,m,t)
