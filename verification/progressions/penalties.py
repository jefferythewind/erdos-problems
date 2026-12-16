"""Rational checks for the conditional weighted inequality. See problems/938/height.md."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / "blocks17"))
from bounds import *
assert d2[2]<Q('2.442') and d2[3]<Q('2.442')
assert max(d3[0],d3[3])<Q('6.364')
K=log(2064)+12*log(2)+24*(log(3)/4-Q('.3155'))+Q('2.442')*log(2)+Q('6.364')*log(3)
def cost(e):return max(0,6-2*e)+max(0,18-2*e)
for a in (6,7,8,9):
    ratio=Q(cost(a),a)
    assert all(cost(e)<=ratio*e for e in range(a,10))
    slope=2*(s-1)-lam*ratio
    assert slope>0
    up=K.bounds()[1]/(slope*logbounds(2)[0])
    print('multiplicity',a,'log2(m) upper',float(up))
    assert up < {6:227,7:115,8:84,9:69}[a]
assert 5**30>2**69
print("Consecutive AP, arbitrary gcd")
Kall=log(2064)+12*log(2)+24*(log(3)/4-Q('.3155'))+Q('9.516')*log(2)+Q('13.265')*log(3)
A=2*(s-1)
C=Kall.bounds()[1]/(A*logbounds(2)[0])
B0=20*lam/A-1
print("log2(m/d) constant",float(C),"slope",float(B0))
print("log2(m) constant",float(2+2*C),"slope",float(2*B0))
print("13-full gap log2(d)", float((C+2)/(1-B0/13)))
print("13-full gap log2(m)",float(2*(C+2)/(1-B0/13)-2))
assert 0<A and 0<lam
assert Q('105.115')<C<Q('105.116')
assert 12*lam/A < B0 < Q('12.913')
assert 2+2*C<Q('212.232') and 2*B0<Q('25.826')
assert 2*(C+2)/(1-B0/13)-2<31947
assert 48*lam-B-2<Q('9.516')
assert 44*lam-J<Q('13.265')
