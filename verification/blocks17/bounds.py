"""Rational checks of the proposed exceptional-prime triple bound for Erdos 137.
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
L,a,b=Q('4.52'),Q('1.50'),Q('3.90')
R=1-1/L+1/a-1/b
lam=(1/a-1/b)/R
assert 3 < b < 2*2 and b/3<a<L/3 and a<b/2<2
s=Q('1.248')
def gain(w,j):
    S=log(2)/2+Q(2*j-1,4)*log(3)
    total=-w*S
    d=Q(3,4)
    for l,h,k in [(Q(1),a,1),(a,b,2),(b,L,1)]:
        clip=lambda t:max(l,min(h,t))
        if k==1:
            x=clip(1/w)
            total+=w/2*(log(x/l)-log(h/x))+1/x-1/h
        else:
            x,y=clip(d/w),clip((2-d)/w)
            total+=w*(log(x/l)-log(h/y))+d*(1/x-1/y)+2*(1/y-1/h)
    return (total/R).bounds()
g0,g1=gain(Q('.413'),0),gain(Q('.307'),1)
check(s,3*(g0[0]+g1[0]))
check(g0[1],Q('.292'));check(g1[1],Q('.125'))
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
check(phi_upper,Q('-.3155'))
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


# r=v_p(m^2) is even. When r>=8 at 2 and >=4 at 3,
# scale the simple contacts. The remaining loss decreases with r.
off = [Q(3,2),Q(1,2)]
gcharge = 3*(off[0]*Q('.292')+off[1]*Q('.125'))
short = 3*lam*sum(max(0,1-(4-u)/4) for u in off)
assert short == 3*lam/2
d2 = [24*lam-B-E, 2*s+24*lam-B-E, 6*s-B, 4*s-3*B/4]
d3 = [24*lam-J, 36*lam-J, 2*s+30*lam-3*J/4,
      21*lam+gcharge+short-Q(3,2)-3*J/4]
assert d2 == [
  direct_cost(2,24,'3/4',1),
  2*s+direct_cost(2,24,1,1),
  6*s+direct_cost(2,24,1,0),
  4*s+direct_cost(2,18,1,0)]
assert d3 == [
  direct_cost(3,24,'1/2',1),
  direct_cost(3,6,'1/2','4/3')+direct_cost(3,18,'1/2','14/9'),
  2*s+3*lam+direct_cost(3,18,'1/2','3/2'),
  gcharge+short-Q(3,2)+direct_cost(3,18,'1/2','7/6')]
for p,rows in [(2,d2),(3,d3)]:
    for i,v in enumerate(rows):show(f'p={p}, row {i+1}',v)
b2,b3=Q('4.18'),Q('11.41')
check(max(d2),b2);check(max(d3),b3)
# m >= 2^55 implies y=m^2 >= 2^110.
assert 2000*1250**9<64*2**110
check(Q(12,1250)+Q(2000,64*2**110),Q('.010'))
rhs=log(64)+Q('.010')+24*(log(3)/4-Q('.3155'))+b2*log(2)+b3*log(3)
upper=rhs.bounds()[1]/(2*(s-1)*logbounds(2)[0])
show('Upper bound on log2(m) in large range',upper)
check(upper,Q('54.163'))
check(upper,Q(55))
print('PASS: contradiction in large range assuming the analytic estimates.')
assert d2[0]<Q('1.683')
for p,cut in [(5,'68.511'),(7,'72.564')]:
    adjusted=rhs+(Q('1.683')-b2)*log(2)+12*lam*log(p)
    top=adjusted.bounds()[1]/(2*(s-1)*logbounds(2)[0])
    check(top,Q(cut))
    show('log2(m) upper, exceptional endpoint prime '+str(p),top)
