"""Independent small-budget enumeration, including failures outside H >= d."""
from itertools import product
from math import factorial
from construct import construct, floor_root

if not __debug__:
    raise RuntimeError("Enable assertions")
count = misses = 0
for k in range(2, 9):
    for m in range(1, 201):
        for s in (-1, 0, 1):
            assert floor_root(m**k+s,k) == m-(s<0)
for H in range(1,5):
    for n in range(2,2*H+2):
        for d in range(1,5):
            digits = range(-H,H+1)
            R = {sum(a*n**i for i,a in enumerate(v)) for v in product(digits,repeat=d)}
            S = H*(n**d-1)//(n-1)
            assert R == set(range(-S,S+1))
            for b in range(1,H+1):
                Z = factorial(n)+b*n**d
                for k in range(2,6):
                    t = 0
                    while t**k < Z:
                        t += 1
                    possible = any(m**k-Z in R for m in (t-1,t))
                    result = construct(n,d,H,k,b)
                    assert (result is not None)==possible
                    count += 1
                    misses += not possible
                    if result:
                        m, f = result
                        assert len(f)==d+1 and f[-1]==b and all(a in digits for a in f)
                        acc = 0
                        for a in reversed(f):
                            acc = acc*n+a
                        assert factorial(n)+acc==m**k
print(count, 'cases,', misses, 'infeasible at the tested index')
