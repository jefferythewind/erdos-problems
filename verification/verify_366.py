"""Rational checks of the proposed two-frequency cutoff for Erdos 366.
Plain Python 3, no third-party libraries. Formal identities and experimental
data are separate inputs. Run without -O. All decisions use fractions.
"""
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Enable assertions")
def check(x,y):
    assert x < y,(x,y)

# Bound log(r) for rational r>0 by atanh expansion after binary scaling.
def series(r):
    assert 1<=r<=2
    z=(r-1)/(r+1)
    lo=2*sum(z**i/i for i in range(1,42,2))
    return lo,lo+2*z**43/(43*(1-z*z))
def logbounds(r):
    r=Q(r)
    assert r>0
    n=0
    while r>2:r/=2;n+=1
    while r<1:r*=2;n-=1
    a,b=series(r)
    c,d=series(Q(2))
    return a+min(n*c,n*d), b+max(n*c,n*d)
# Linear combinations of logs are kept symbolically until comparisons.
class Lin:
    def __init__(self,c=0,terms=None):
        self.c=Q(c)
        self.t=terms or {}
    def __add__(self,v):
        if not isinstance(v,Lin):v=Lin(v)
        t=self.t.copy()
        for r,c in v.t.items():t[r]=t.get(r,0)+c
        return Lin(self.c+v.c,t)
    __radd__=__add__
    def __mul__(self,x):return Lin(self.c*x,{r:c*x for r,c in self.t.items()})
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return x+(-self)
    def __truediv__(self,x):return self*Q(1,x)
    def bounds(self):
        a=b=self.c
        for r,c in self.t.items():
            l,h=logbounds(r)
            a+=min(l*c,h*c);b+=max(l*c,h*c)
        return a,b
def log(x):return Lin(0,{Q(x):Q(1)})
def F(x):return x*log(x) if x else Lin()
def show(label,x):
    print(label,float(x)) # displays only
L,a,b=Q('4.64'),Q('1.38'),Q('3.35')
R=1-1/L+1/a-1/b
lam=(1/a-1/b)/R
assert lam==Q(228520,649213)
s=Q('1.17183')
def gain(w,j):
    S=log(2)/2+Q(2*j-1,4)*log(3)
    total=-w*S
    d=Q(2,3)
    for l,h,k in [(Q(1),a,1),(a,b,2),(b,L,1)]:
        clip=lambda t:max(l,min(h,t))
        if k==1:
            x=clip(1/w)
            total+=w/2*(log(x/l)-log(h/x))+1/x-1/h
        else:
            x,y=clip(d/w),clip((2-d)/w)
            total+=w*(log(x/l)-log(h/y))+d*(1/x-1/y)+2*(1/y-1/h)
    return (total/R).bounds()
g0,g1=gain(Q('.423'),0),gain(Q('.278'),1)
check(s,3*(g0[0]+g1[0]))
check(g0[1],Q('.274'));check(g1[1],Q('.118'))
# Gamma >= H_2000 - log 2000 - 1/2000 + log(2*pi).
gamma=sum(Q(1,i) for i in range(1,2001))-Q(1,2000)+log(Q('6.283')/2000)
check(Q('2.414'),gamma.bounds()[0])
I=[(1/L,1/b,1),(1/b,1/a,2),(1/a,Q(1),1)]
phi=Lin()
for l,h,u in I:
    phi+=Q(u*u,2)*(F(h)-F(l)-F(h-l)-(h-l)*Q('2.414'))
    for t,z,v in I:
        if h<=t:
            phi-=Q(u*v,2)*(F(z-l)-F(t-l)-F(z-h)+F(t-h))
        phi+=Q(u*v,4)*(F(h+z)-F(h+t)-F(l+z)+F(l+t))
        for pp,p in [(2,2),(3,3),(4,2)]:
            phi+=u*v*log(p)*max(0,min(h,z/pp)-max(l,t/pp))
phi_upper=(phi/(2*R)).bounds()[1]
check(phi_upper,Q('-.3289'))
show('s lower',3*(g0[0]+g1[0]));show('Phi upper',phi_upper)
# Pair adjacent slots u,pu with 1<=u<p, using du/(p*u^2).
def pairs(p):
    return {(i,j):sum(max(0,min(h,z/p)-max(l,t/p,Q(1,p*p)))
        for l,h,jj in I for t,z,ii in I if (ii,jj)==(i,j))
        for i in (1,2) for j in (1,2)}
p2,p3=pairs(2),pairs(3)
assert p2[1,1]==p3[2,2]==0
B=24*sum(p2.values())/R
E=24*p2[2,2]/R
J=24*(sum(p3.values())-p3[1,1]/2)/R
assert B==6/R and E==24*(1/(2*a)-1/b)/R
assert J==24*(Q(1,3)-1/L-(1/b-1/(3*a))/2)/R

# Version 2. Independently integrate the Section 4 table on the base
# frequency axis. Include all slots in the isolated cost and pair only 0,1.
def pair_gain(p, i, j, c, D):
    if (i, j) == (1, 1):
        return min(1, c)
    if (i, j) == (1, 2):
        return min(1, c + D)
    if (i, j) == (2, 1):
        return min(1, c + p*D)
    assert (i, j) == (2, 2) and p == 2 and 0 <= D <= 1
    return min(1, c + 2*D) + D


def order(z):
    return 0 if z >= L else 1 + int(a <= z < b)


def direct_cost(p, count, c, D):
    c, D = Q(c), Q(D)
    assert p**3 >= L and c >= 0 and D >= 0
    cuts = {Q(1), Q(p)}
    for k in range(3):
        cuts.update(z/p**k for z in (a, b, L) if 1 < z/p**k < p)
    cuts = sorted(cuts)
    isolated = saving = Q(0)
    for lo, hi in zip(cuts, cuts[1:]):
        orders = [order(lo*p**k) for k in range(3)]
        mass = (1/lo - 1/hi)/R
        isolated += mass*D*sum(Q(1, p**k) for k, o in enumerate(orders) if o == 2)
        i, j = orders[:2]
        if j:
            saving += mass*pair_gain(p, i, j, c, D)/p
    assert isolated == D*lam
    return count*(isolated - saving)


# The weighted 3-adic shortfall decreases for m >= 3, so evaluate at 3.
offsets = (Q(3, 2), Q(1, 2))
shortfall = 3*lam*sum(max(0, 1-(3-u)/3) for u in offsets)
assert shortfall == 2*lam
weighted = 3*(offsets[0]*Q('.274') + offsets[1]*Q('.118')) + shortfall - Q(3, 2)
d2 = [24*lam-B-E, 3*s+12*lam-B-E/2, 6*s-B, 4*s-3*B/4]
d3 = [24*lam-J, 24*lam-J, 21*lam+weighted-3*J/4]
assert d2 == [
    direct_cost(2, 24, '3/4', 1),
    3*s + direct_cost(2, 24, 1, '1/2'),
    6*s + direct_cost(2, 24, 1, 0),
    4*s + direct_cost(2, 18, 1, 0),
]
assert d3 == [
    direct_cost(3, 24, '1/2', 1),
    direct_cost(3, 6, '1/2', '1/2') + direct_cost(3, 18, '1/2', '7/6'),
    weighted + direct_cost(3, 18, '1/2', '7/6'),
]
for row, bound in zip(d2+d3, ['2.227', '2.151', '2.075', '.971', '6.677', '6.677', '6.678']):
    check(row, Q(bound))
for label, value in zip(('m=0', 'm=3', '4<=m<=6', 'm>=7'), d2):
    show('p=2, ' + label, value)
for label, value in zip(('X=1 mod 3', 'X=-1 mod 3', 'm>=3'), d3):
    show('p=3, ' + label, value)
b2, b3 = Q('2.23'), Q('6.678')
check(max(d2), b2)
check(max(d3), b3)

# Section 2.2, including the interval below the original 2^100 threshold.
start, cutoff = 98, Q('98.65')
assert 2000*1250**9 < 64*2**start
check(Q(12, 1250) + Q(2000, 64*2**start), Q('.010'))
rhs = log(64) + Q('.010') + 24*(log(3)/4-Q('.3289')) + b2*log(2) + b3*log(3)
upper = rhs.bounds()[1]/((s-1)*logbounds(2)[0])
check(upper, cutoff)
assert start < cutoff < 99 and 2**99 < 10**31
show('Upper bound on log2(X) in the analytic range', upper)
print('PASS: numerical implications only')
