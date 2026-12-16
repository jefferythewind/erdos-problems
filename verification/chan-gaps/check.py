"""Exact checks for ChanGaps.tex. Run with python3 check.py."""
from math import gcd, prod

def pell(j, modulus=None):
    u, v = 1, 0
    for bit in bin(j)[2:]:
        u, v = u*u+8*v*v, 2*u*v
        if bit == '1':
            u, v = 3*u+8*v, u+3*v
        if modulus:
            u, v = u % modulus, v % modulus
    return u, v

def check_pair(j, t):
    u, v = pell(j)
    x = 8*v*v
    assert x+1 == u*u and (x+2) % 5**t == 0
    for k in range(4, 13):
        T = prod(x+i for i in range(2,k)) // 5**t
        d, N = T*T, x*T*T
        assert N == 8*(v*T)**2 and N+d == (u*T)**2
        for i in range(2,k):
            a = 5**t if i == 2 else 1
            w = (x+i)//a
            assert t != 1 and N+i*d == a*w**3*(T//w)**2

def radical(n):
    a = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            a *= p
            while n % p == 0:
                n //= p
        p += 1
    return a*n

def check():
    for j in range(1,21):
        check_pair(j,0)
    j = 1
    for t in range(1,51):
        h = 6*5**(t-1)
        assert 1 <= j <= h
        q = 5**(t+1)
        assert pell(h,q) == (1,5**t)
        assert (pell(j,q)[0]**2+1) % (q//5) == 0
        if 2 <= t <= 4:
            check_pair(j,t)
        j, = [s for s in range(j,j+5*h,h) if (pell(s,q)[0]**2+1)%q==0]
    print('Checked 50 lift steps and 207 progressions of lengths 4 through 12')
    count = 0
    for x in range(1,201):
        for d in range(1,x+1):
            if gcd(x,d)>1:
                continue
            A,B = (x+d)**3*(x+3*d),x*(x+2*d)**3
            assert A-B == d**3*(2*x+3*d) and 3 % gcd(A,B)==0
            P = x*(x+d)*(x+2*d)*(x+3*d)
            r = radical(P)
            # Least scale repairing all primes occurring once in any term.
            g = 1
            for i in range(4):
                a = x+i*d
                b = radical(a)
                s = b//gcd(b,a//b)
                g *= s*s//gcd(g,s*s)
            assert all(g*(x+i*d) % radical(g*(x+i*d))**2 == 0 for i in range(4))
            assert (g*P**2) % r**4 == 0
            count += 1
    print('Checked',count,'coprime input pairs and their minimal scales')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
