"""Self-contained Python checks of one A0 and one A1 triple."""
from math import isqrt
assert __debug__

def empty(l,r):
    # For each b the first a above the lower bound suffices.
    b=1
    while b**3<r:
        a=isqrt(l//(b**3))+1
        if a*a*b**3<r:return False
        b+=1
    return True

def check(triple,count):
    l,m,r=triple
    assert 0<l<m<r and m-l==r-m
    assert sum(isqrt(x)**2==x for x in triple)==count
    for x in triple:
        b=1
        while b**3<=x and isqrt(x//(b**3))**2*b**3!=x:b+=1
        assert b**3<=x
    assert empty(l,m) and empty(m,r)
    print('Verified',count,'squares:',triple)

check((15344450649475200,15344450653933656,15344450658392112),0)
check((1728,1764,1800),1)
