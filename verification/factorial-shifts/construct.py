"""Construct degree-d height-H polynomial shifts. No primality or abc assumptions."""
from math import factorial, isqrt
from decimal import Decimal, localcontext

def floor_root(z,k):
    if k<2 or z<0: raise ValueError("Expected k >= 2 and z >= 0")
    if z==0:return 0
    if k==2:return isqrt(z)
    r=1<<((z.bit_length()+k-1)//k)
    while True:
        s=((k-1)*r+z//r**(k-1))//k
        if s>=r: return r
        r=s

def sample_index(d,H,k):
    # For selecting examples only. The certificates below use integer arithmetic.
    with localcontext() as c:
        c.prec=60
        h=Decimal(H).ln()
        D=d+h/(d+2+h).ln()
        return min(2*H+1,int(k*D/(k-1)))

def construct(n,d,H,k=2,lead=None):
    assert __debug__ and d>=1 and H>=1 and 2<=n<=2*H+1 and k>=2
    f=factorial(n)
    if lead is None:lead=H
    assert 1<=lead<=H
    z=f+lead*n**d
    t=floor_root(z,k)
    m=min((t,t+1),key=lambda v:abs(v**k-z))
    rem=m**k-z
    if abs(rem)>H*(n**d-1)//(n-1):return None
    # Each remaining quotient must lie in its own coefficient interval.
    digits=[]
    for j in range(d):
        digit=min(H,max(-H,rem))
        digit-=(digit-rem)%n
        if rem<0:
            digit=max(-H,min(H,rem))
            digit+=(rem-digit)%n
        assert -H<=digit<=H and (rem-digit)%n==0
        digits.append(digit)
        rem=(rem-digit)//n
    assert rem==0
    digits.append(lead)
    assert max(map(abs,digits))<=H and len(digits)==d+1
    assert f+sum(a*n**i for i,a in enumerate(digits))==m**k
    return m,digits

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    for d,H,k in [(6,6,2),(10,10,2),(30,30,2),(2,10**20,2),(100,10**100,2),(90,90,3)]:
        n=sample_index(d,H,k)
        m,f=construct(n,d,H,k)
        print('n',n,'d',d,'H',H,'k',k,'m',m,'coefficients low to high',f)
    for k in (2,3,4,5):
        for d in range(10,201):
            for H in (d,d**2,10**d):
                assert construct(sample_index(d,H,k),d,H,k)
    print("Verified",4*191*3,"grid cases")
    for d in range(1,101):
        for lead in range(1,d+1):
            result=construct(2*d+1,d,d,lead=lead)
            assert result and result[1][-1]==lead
            if lead==1 and d<=6:print("monic",d, result)
    print("All 5050 prescribed leading coefficients verified for degrees 1 to 100")
