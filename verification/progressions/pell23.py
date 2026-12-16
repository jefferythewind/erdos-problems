"""Generate the norm-two orbit. A finite screen can reject but cannot certify an unblocked row."""
from math import isqrt
assert __debug__
X,Y=5,1
print("j,digits_x,blocking_b")
for i in range(12+23*50):
    if i%23==11:
        k=i//23
        assert X**2-23*Y**2==2 and Y%23==0
        if k==0:assert (X,Y//23)==(15191131279719638885,137720427724123513)
        lo,mid,hi=(X-2)**2,(X-1)**2,X*X-2
        assert hi==23**3*(Y//23)**2 and hi+lo==2*mid
        for b in range(2,1001):
            a=isqrt(lo//(b**3))+1
            t=a*a*b**3
            if lo<t<hi and t!=mid:
                print(k,len(str(X)),b,sep=',')
                break
        else:print(k,len(str(X)),'',sep=',')
    X,Y=24*X+115*Y,5*X+24*Y
