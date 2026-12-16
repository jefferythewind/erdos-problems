"""Exact continued-fraction search for consecutive triples of squarefree parts 3,1,2.
Both endpoint orders allowed. Arithmetic is integer throughout.
Run with the compiled interval checker path as the sole argument.
"""
from math import gcd,isqrt
from subprocess import run
import sys
assert __debug__
N=10**37
Q=isqrt(isqrt(N))
def compare(v,u,A,B):
    # sign of v-u*sqrt(A/B)*(1+sqrt(2)), for integer v,u
    if u<0:return -compare(-v,-u,A,B)
    if u==0:return (v>0)-(v<0)
    if v<=0:return -1
    w=B*v*v-3*A*u*u
    return 1 if w>0 and w*w>8*A*A*u**4 else -1
def rationals(A,B):
    # p/q and r/s are the previous two convergents.
    p,q,r,s=1,0,0,1
    seen=set()
    while True:
        def side(j):return compare(j*p+r,j*q+s,A,B)
        hi=1
        while side(hi)==side(0):hi*=2
        lo=0
        while hi-lo>1:
            mid=(lo+hi)//2
            if side(mid)==side(0):lo=mid
            else:hi=mid
        if q:
            top=lo*q+s
            for j in range(0,min(lo+3,Q//q+3)):
                for sign in (-1,0,1):
                    v,u=j*p+sign*r,j*q+sign*s
                    if q<=u<top and u<=Q and v>0 and (v,u) not in seen:
                        seen.add((v,u))
                        yield v,u
            if top>Q:return
        p,q,r,s=lo*p+r,lo*q+s,p,q
def candidates():
    for A in (1,2,3,6):
        B=6//A
        for v,u in rationals(A,B):
            U,V=A*u*u,B*v*v
            if V<=U or gcd(U,V)!=1:continue
            Y,Z=U+V,V-U
            d=abs(Y*Y-2*Z*Z)
            limit=min((2*Y-1)//d,isqrt(N//(Y*Y+d)))
            for h in range(2,limit+1,2):
                if h*u*v%3:continue
                x,m,z=48*(h*u*v)**2,(h*Y)**2,2*(h*Z)**2
                assert x+z==2*m and x!=z and max(x,z)<=N
                yield min(x,z),m,max(x,z),A,B,u,v,h
rows=sorted(candidates())
assert len(set(row[1] for row in rows))==len(rows)
pairs=[(l,r) for x,m,z,*_ in rows for l,r in [(x,m),(m,z)]]
s=''.join(f'{l} {r}\n' for l,r in pairs)
out=run([sys.argv[1]],input=s,text=True,capture_output=True,check=True).stdout.splitlines()
assert len(out)==len(pairs)
for (l,r),line in zip(pairs,out):
    label,a,b=line.split()
    a,b=int(a),int(b)
    if label=='blocked':assert l<a*a*b**3<r
    else:assert label=='empty' and (a+1)**3*(b+1)**2>=r
print('first,middle,last,A,B,u,v,h')
for i,row in enumerate(rows):
    if all(line.startswith('empty ') for line in out[2*i:2*i+2]):print(*row,sep=',')
print(len(rows),'candidates',file=sys.stderr)
