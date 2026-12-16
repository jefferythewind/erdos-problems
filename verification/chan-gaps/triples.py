"""Test Section 9 on the union of the four datasets using exact arithmetic."""
from csv import DictReader
from math import gcd, prod
from pathlib import Path
from sympy import factorint, isprime

root = Path(__file__).resolve().parents[1] / 'progressions'

def radical(n):
    factors = factorint(n)
    assert prod(p**e for p,e in factors.items()) == n
    assert all(isprime(p) for p in factors)
    return prod(factors)

def records():
    for name in ('consecutive', 'generated'):
        with (root / (name + '.csv')).open() as f:
            for row in DictReader(f):
                yield tuple(int(row[c]) for c in ('first','middle','last'))
    with (root / 'scales.csv').open() as f:
        for row in DictReader(f):
            yield tuple(int(row['multiplier'])*(71039123397841+i*20641) for i in (-1,0,1))
    yield tuple(map(int,(root / 'pell_rank.txt').read_text().split()[:3]))

def check(a,m,b):
    d = m-a
    assert b-m == d > 0 and d*d < 4*m
    g = gcd(d,m)
    M,D = m//g,d//g
    P = (M-D)*M*(M+D)
    R = radical(P)
    S = radical(D)
    assert gcd(D,P)==1 and (M-D)*(M+D)+D*D==M*M
    assert g*P**2 % R**4 == 0
    # Fourth powers of g^(1/4) D / rad(D) < 2 M^2 / rad(DP).
    assert g*D**4*(R*S)**4 < 16*M**8*S**4

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rows = set(records())
    for t in sorted(rows):
        check(*t)
    print('Verified exact inequalities on',len(rows),'distinct triples')
